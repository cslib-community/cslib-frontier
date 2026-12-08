/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.PushProperties

/-!
# Concrete-Security Pull-to-Push Transfer for UC Execution

Lifts `CslibFrontier.Crypto.Protocols.UC.PushProperties` to explicit resource-indexed
`Game.IndistinguishableWithin` security (`#11047`, `#8377`, `#4088`). Whenever a concrete query
budget `bZ` bounds the environment and concrete per-activation call budgets `tA`, `tS` bound the
adversary and simulator, every fuel schedule `fuel κ ≥ 2 * bZ * (max tA tS + 1) + 1` transfers
pull-mode UC indistinguishability to single-token `Push.pushExec` with `0` extra error, for every
auxiliary input `z`.

## Model and scope

These statements are original library infrastructure for the legacy untyped bridge
`Push.ucPushSystem`: a closed-world, call-bounded, fixed 3-node push embedding of `UC.exec` with a
non-PPT scheduler step (see `CslibFrontier.Crypto.Protocols.UC.PushProperties`). The statically
typed replacement bridge is `CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge`, whose
`TypedPush.typedPush_of_emulatesWithin` plays the role of
`pushExec_indistinguishableWithin_of_emulatesDummyWithin` for `TypedPush.ucTypedPushSystem`; the
general typed-port push follow-up is tracked in `#8377`.

Environment budgets are stated with `ProbOracleComp.IsQueryBounded`, which charges only external
queries; private samples of the environment are free, matching `eval_pushExec_ucPushSystem`.
`pushExec_indistinguishableWithin_of_emulatesDummyWithin` consumes `EmulatesDummyWithin`, whose
environment budgets (`Environment.PolyBounded`) also charge private samples, so its resource
predicate uses the coarser `OracleComp.IsQueryBounded`.

## Main results

* `Cslib.Crypto.Protocols.UC.Push.pushExec_advantage_eq`: exact equality between fuel-bounded
  `pushExec (ucPushSystem ...)` distinguishing advantage and pull-mode `UC.advantage`.
* `Cslib.Crypto.Protocols.UC.Push.pushExec_indistinguishableWithin_of_pull`: generic resource
  transfer lifting arbitrary `Game.IndistinguishableWithin` pull-mode UC security to `pushExec`
  with `0` extra error whenever `fuel κ` dominates the environment query budget.
* `Cslib.Crypto.Protocols.UC.Push.pushExec_indistinguishableWithin_queries`: specialization to
  explicit `q ≤ qCap κ` query-bounded environments at fuel `2 * qCap κ * (max tA tS + 1) + 1`.
* `Cslib.Crypto.Protocols.UC.Push.pushExec_indistinguishableWithin_of_emulatesDummyWithin`:
  lifts any concrete `EmulatesDummyWithin π φ pD ε` to `pushExec` indistinguishability for the
  black-box simulator `compSim S_D A`, uniformly in the corruption set and auxiliary input.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Push

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Exact concrete advantage equality & resource-indexed transfer -/

/-- When environment `Z κ z` makes at most `bZ` external queries, adversary `A κ C` makes at most
`tA` calls per activation, simulator `S κ C` makes at most `tS` calls per activation, and
`2 * bZ * (max tA tS + 1) + 1 ≤ fuel`, the 3-node single-token `pushExec` distinguishing advantage
equals the pull-mode `UC.advantage` exactly (`0` error loss). -/
theorem pushExec_advantage_eq {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA tS fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsBounded tA) (hS : (S κ C).IsBounded tS)
    (hfuel : 2 * bZ * (max tA tS + 1) + 1 ≤ fuel) :
    Game.advantage (pushExec (ucPushSystem π A C Z) κ z fuel).eval
      (pushExec (ucPushSystem φ S C Z) κ z fuel).eval =
      UC.advantage π φ A S C Z κ z := by
  have hfuelA : 2 * bZ * (tA + 1) + 1 ≤ fuel := by
    have hm : tA + 1 ≤ max tA tS + 1 := Nat.add_le_add_right (le_max_left _ _) 1
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * bZ) hm) 1).trans hfuel
  have hfuelS : 2 * bZ * (tS + 1) + 1 ≤ fuel := by
    have hm : tS + 1 ≤ max tA tS + 1 := Nat.add_le_add_right (le_max_right _ _) 1
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * bZ) hm) 1).trans hfuel
  rw [eval_pushExec_ucPushSystem π A C Z κ z hZ hA hfuelA,
    eval_pushExec_ucPushSystem φ S C Z κ z hZ hS hfuelS, UC.advantage]

/-- Generic resource-indexed transfer: any pull-mode `Game.IndistinguishableWithin` UC bound on
auxiliary input `z` against `Within` carries over with `0` extra error to
`pushExec (ucPushSystem ...)` at any fuel schedule `fuel : ℕ → ℕ` sufficient for the query budget
of admitted environments. -/
theorem pushExec_indistinguishableWithin_of_pull {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    {Within : ℕ → Resource → Environment n In Out AdvQ AdvR → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hpull : Game.IndistinguishableWithin
      (fun (Z : Environment n In Out AdvQ AdvR) κ => (exec π A C Z κ z).eval)
      (fun Z κ => (exec φ S C Z κ z).eval) Within ε)
    {tA tS fuel : ℕ → ℕ}
    (hA : ∀ κ, (A κ C).IsBounded (tA κ)) (hS : ∀ κ, (S κ C).IsBounded (tS κ))
    (hfuel : ∀ κ r Z, Within κ r Z →
      ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ z) bZ ∧
        2 * bZ * (max (tA κ) (tS κ) + 1) + 1 ≤ fuel κ) :
    Game.IndistinguishableWithin
      (fun (Z : Environment n In Out AdvQ AdvR) κ =>
        (pushExec (ucPushSystem π A C Z) κ z (fuel κ)).eval)
      (fun Z κ => (pushExec (ucPushSystem φ S C Z) κ z (fuel κ)).eval)
      Within ε := by
  intro κ r Z hZ
  obtain ⟨bZ, hbZ, hfk⟩ := hfuel κ r Z hZ
  rw [pushExec_advantage_eq π φ A S C Z κ z hbZ (hA κ) (hS κ) hfk]
  exact hpull κ r Z hZ

/-- Query-bounded pull-to-push transfer: lifts pull-mode `Game.IndistinguishableWithin` on
auxiliary input `z` over `ProbOracleComp.IsQueryBounded (Z κ z) q` to `pushExec` for all budgets
`q ≤ qCap κ` at explicit fuel `2 * qCap κ * (max (tA κ) (tS κ) + 1) + 1`, with `0` extra error. -/
theorem pushExec_indistinguishableWithin_queries {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool) {ε : ℕ → ℕ → ℝ≥0}
    (hpull : Game.IndistinguishableWithin
      (fun (Z : Environment n In Out AdvQ AdvR) κ => (exec π A C Z κ z).eval)
      (fun Z κ => (exec φ S C Z κ z).eval)
      (fun κ q Z => ProbOracleComp.IsQueryBounded (Z κ z) q) ε)
    (qCap tA tS : ℕ → ℕ)
    (hA : ∀ κ, (A κ C).IsBounded (tA κ)) (hS : ∀ κ, (S κ C).IsBounded (tS κ)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment n In Out AdvQ AdvR) κ =>
        (pushExec (ucPushSystem π A C Z) κ z (2 * qCap κ * (max (tA κ) (tS κ) + 1) + 1)).eval)
      (fun Z κ =>
        (pushExec (ucPushSystem φ S C Z) κ z (2 * qCap κ * (max (tA κ) (tS κ) + 1) + 1)).eval)
      (fun κ q Z => q ≤ qCap κ ∧ ProbOracleComp.IsQueryBounded (Z κ z) q) ε :=
  pushExec_indistinguishableWithin_of_pull π φ A S C z
    (hpull.of_within (fun _ q => q) fun _ _ _ h => h.2) hA hS fun _ q _ ⟨hq, hZ⟩ =>
      ⟨q, hZ, Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq)) 1⟩

/-- Lift `EmulatesDummyWithin π φ pD ε` to fuel-bounded `pushExec` concrete security: for every
adversary `A` with polynomial call budget `pA`, the black-box simulator `compSim S_D A` (with call
budget `pA * (pD + 1) + pD`, independent of the corruption set and the auxiliary input) satisfies,
for every corruption set `C` and auxiliary input `z`, `Game.IndistinguishableWithin` against
environments making at most `q ≤ qCap κ` calls, at fuel
`2 * qCap κ * ((pA * (pD + 1) + pD).eval κ + 1) + 1`. -/
theorem pushExec_indistinguishableWithin_of_emulatesDummyWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : EmulatesDummyWithin π φ pD ε)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) (qCap : ℕ → ℕ) :
    ∃ S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
      S.PolyBounded (pA * (pD + 1) + pD) ∧
      ∀ (C : Finset (Fin n)) (z : List Bool), Game.IndistinguishableWithin
        (fun (Z : Environment n In Out AdvQ AdvR) κ =>
          (pushExec (ucPushSystem π A C Z) κ z
            (2 * qCap κ * ((pA * (pD + 1) + pD).eval κ + 1) + 1)).eval)
        (fun Z κ =>
          (pushExec (ucPushSystem φ S C Z) κ z
            (2 * qCap κ * ((pA * (pD + 1) + pD).eval κ + 1) + 1)).eval)
        (fun κ q Z => q ≤ qCap κ ∧ OracleComp.IsQueryBounded (Z κ z) q)
        (fun κ q => ε (absorbPoly (Polynomial.C q) pA) κ) := by
  obtain ⟨S_D, hSD_poly, hSD_adv⟩ := h
  have hS := compSim_polyBounded hSD_poly hA
  refine ⟨compSim S_D A, hS, fun C z => ?_⟩
  have hpull : Game.IndistinguishableWithin
      (fun (Z : Environment n In Out AdvQ AdvR) κ => (exec π A C Z κ z).eval)
      (fun Z κ => (exec φ (compSim S_D A) C Z κ z).eval)
      (fun κ q Z => q ≤ qCap κ ∧ OracleComp.IsQueryBounded (Z κ z) q)
      (fun κ q => ε (absorbPoly (Polynomial.C q) pA) κ) := by
    rintro κ q Z ⟨-, hZ⟩
    change UC.advantage π φ A (compSim S_D A) C Z κ z ≤ _
    rw [advantage_compSim]
    let Z' : Environment n In Out AdvQ AdvR := fun _ _ => Z κ z
    have hZpoly : Environment.PolyBounded Z' (Polynomial.C q) :=
      fun _ _ => by simpa [Z', Polynomial.eval_C] using hZ
    exact hSD_adv C (absorbAdversary C A Z') (absorbPoly (Polynomial.C q) pA)
      (absorbAdversary_polyBounded C hA hZpoly) κ z
  have hmax : ∀ κ, max (pA.eval κ) ((pA * (pD + 1) + pD).eval κ) =
      (pA * (pD + 1) + pD).eval κ := fun κ => max_eq_right (by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
    exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  refine pushExec_indistinguishableWithin_of_pull π φ A (compSim S_D A) C z hpull
    (tA := fun κ => pA.eval κ) (tS := fun κ => (pA * (pD + 1) + pD).eval κ)
    (fun κ => hA κ C) (fun κ => hS κ C) fun κ q _ ⟨hq, hZ⟩ =>
      ⟨q, hZ.of_le fun x => by cases x <;> simp, ?_⟩
  rw [hmax]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq)) 1

end Cslib.Crypto.Protocols.UC.Push
