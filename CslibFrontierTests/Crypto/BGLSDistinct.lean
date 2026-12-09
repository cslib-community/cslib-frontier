/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for distinct-message BGLS aggregate signatures (typed ROM)

Ordinary `module` client checks for `CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct`
over the shared `primePairing` / `d7` fixture (with identity homomorphism `ψ = LinearMap.id`):
1. Rejecting the probability-one `unrestrictedGame` rogue-key attack `rogueKeyForger` in
   `distinctGame` (`distinctGame = 0`, because `ms = [[], []]` violates `ms.Nodup`).
2. Rejecting a `(1, 1)`-query replaying `Forger` (`asigFresh = false` on signed `[false]`).
3. Rejecting an oversized aggregate (`pks.length = 2 > N = 1`).
4. A concrete `(1, 2)`-query `pk`-reading winning `Forger` (`distinctGame = 1` at `N = 3`, with an
   uncertified co-signer and no KOSK), instantiating `succProbability_distinctGame_le_coCdh` with
   positive LHS `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BGLSDistinct

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

private instance : Fact d7.val.Prime := ⟨d7.property⟩

/-- Distinct-message `distinctGame` rejects the zero-query `rogueKeyForger` (which wins
`unrestrictedGame` with probability `1`) because `ms = [[], []]` is not `Nodup`. -/
example :
    Game.succProbability (unrestrictedGame primePairing d7 (rogueKeyForger primePairing d7)) = 1 ∧
      distinctGame primePairing d7 3 (rogueKeyForger primePairing d7) true = 0 := by
  refine ⟨succProbability_unrestrictedGame_rogueKeyForger_eq_one primePairing d7, ?_⟩
  by_contra hne
  have hmem : true ∈ (distinctGame primePairing d7 3 (rogueKeyForger primePairing d7)).support :=
    (PMF.mem_support_iff _ _).mpr hne
  rw [distinctGame_eq] at hmem
  simp only [rogueKeyForger, interp_norm] at hmem
  simp [StateT.run, Bind.bind, Pure.pure, pmf_norm] at hmem

/-- Concrete `(1, 1)`-query `Forger` with distinct messages `[[false], [true]]` that replays the
already-signed message `[false]` under `pk` alongside uncertified co-signer `pk + 1 ≠ pk` on
`[true]`. -/
private noncomputable def replayDistinctForger : Forger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let pk' : primePairing.G₁.Carrier d7 := (pk : ZMod 7) + 1
    return ⟨[pk, pk'], [[false], [true]], s + (pk' : ZMod 7) • h₁⟩

/-- Concrete `(1, 2)`-query `pk`-reading winning `Forger` on `primePairing` at `d7`: signs
`[false]`, hashes `[true]` and `[false, true]`, and outputs a 2-signer distinct-message aggregate
`([pk, 4], [[true], [false, true]], pk • h₁ + 4 • h₂)` with no KOSK certificate. -/
private noncomputable def winDistinctForger : Forger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let h₂ ← OracleComp.query (.inr [false, true])
    return ⟨[pk, (4 : ZMod 7)], [[true], [false, true]],
      (pk : ZMod 7) • h₁ + (4 : ZMod 7) • h₂⟩

private theorem winDistinctForger_callBounded : winDistinctForger.CallBounded 1 2 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

/-- Boundary rejections: `replayDistinctForger` loses `distinctGame` (replayed `[false]` fails
`asigFresh`), and `winDistinctForger` loses when `N = 1 < 2 = pks.length`. -/
example :
    distinctGame primePairing d7 3 replayDistinctForger true = 0 ∧
      distinctGame primePairing d7 1 winDistinctForger true = 0 := by
  constructor
  · by_contra hne
    have hmem : true ∈ (distinctGame primePairing d7 3 replayDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    rw [distinctGame_eq] at hmem
    simp only [replayDistinctForger, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm] at hmem
    supp_cases hmem with ⟨α, _, _, _, hfin⟩
    have hα : (α : ZMod 7) + 1 ≠ α := fun h => by
      have : (1 : ZMod 7) = 0 := by linear_combination h
      exact absurd this (by decide)
    simp [AggregateSignature.asigFresh, hα] at hfin
  · by_contra hne
    have hmem : true ∈ (distinctGame primePairing d7 1 winDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    rw [distinctGame_eq] at hmem
    simp only [winDistinctForger, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm] at hmem

private theorem distinctGame_winDistinctForger_true :
    distinctGame primePairing d7 3 winDistinctForger true = 1 := by
  have hfalse : distinctGame primePairing d7 3 winDistinctForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (distinctGame primePairing d7 3 winDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hpair : ∀ (x y : ZMod 7), primePairing.pair d7 x y = x * y := fun x y => by
      simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    have hne01 : ([true] : List Bool) ≠ [false] := by decide
    have hne02 : ([false, true] : List Bool) ≠ [false] := by decide
    have hne12 : ([false, true] : List Bool) ≠ [true] := by decide
    have ho₀ : oracle (ZMod 7) [false] [] =
        (PMF.uniformOfFintype (ZMod 7)).map fun h₀ => (h₀, [([false], h₀)]) := by
      change (oracle (ZMod 7) [false]).run [] = _
      rw [run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 7,
        oracle (ZMod 7) [true] [([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₁ =>
            (h₁, [([true], h₁), ([false], h₀)]) := fun h₀ => by
      change (oracle (ZMod 7) [true]).run [([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    have ho₂ : ∀ h₀ h₁ : ZMod 7,
        oracle (ZMod 7) [false, true] [([true], h₁), ([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₂ =>
            (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) := fun h₀ h₁ => by
      change (oracle (ZMod 7) [false, true]).run [([true], h₁), ([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne02, hne12])]
      rfl
    rw [distinctGame_eq] at hmem
    simp only [winDistinctForger, hashAll, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁, ho₂] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, h₂, hfin⟩
    have hr₁ : oracle (ZMod 7) [true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne12.symm])
    have hr₂ : oracle (ZMod 7) [false, true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hver : verify (primePairing.pair d7) (1 : ZMod 7) [α, 4] [h₁, h₂]
        (α * h₁ + 4 * h₂) := by
      refine ⟨rfl, ?_⟩
      change primePairing.pair d7 _ (1 : ZMod 7) =
        primePairing.pair d7 h₁ α + (primePairing.pair d7 h₂ 4 + 0)
      simp only [hpair]
      ring
    simp only [List.mapM_cons, List.mapM_nil, interp_norm] at hfin
    simp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, hr₁, hr₂, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, AggregateSignature.asigFresh, hne01, hne12.symm, hver,
      List.nodup_cons, List.nodup_nil, List.mem_singleton, List.not_mem_nil,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.any_cons, List.any_nil, not_false_eq_true, and_true, decide_true,
      Bool.and_true, Bool.true_or] at hfin
    exact absurd hfin (by decide)
  have hsum := (distinctGame primePairing d7 3 winDistinctForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete winning witness on `primePairing` at `d7` with `ψ = LinearMap.id`: `winDistinctForger`
wins `distinctGame` with probability `1` (using distinct messages and an uncertified co-signer, no
KOSK), giving positive LHS `1` in `succProbability_distinctGame_le_coCdh`. -/
example :
    let ψ : primePairing.G₁.Carrier d7 →ₗ[ZMod (primePairing.G₀.order d7)]
      primePairing.G₀.Carrier d7 := LinearMap.id
    winDistinctForger.CallBounded 1 2 ∧
      distinctGame primePairing d7 3 winDistinctForger true = 1 ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + (3 : ℕ) : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← bankedReduction primePairing d7 ψ 3 winDistinctForger (1 + 2 + 3)
          ((PMF.uniformOfFintype (Fin (1 + 3))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  intro ψ
  have h1 := distinctGame_winDistinctForger_true
  have hsucc : Game.succProbability (distinctGame primePairing d7 3 winDistinctForger) = 1 := by
    simp [Game.succProbability, h1]
  have hcdh := succProbability_distinctGame_le_coCdh primePairing d7 ψ rfl (N := 3)
    winDistinctForger winDistinctForger_callBounded
  rw [hsucc] at hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winDistinctForger_callBounded, h1, by simpa only [hdec, NNReal.coe_one] using hcdh⟩

end CslibFrontierTests.Crypto.BGLSDistinct
