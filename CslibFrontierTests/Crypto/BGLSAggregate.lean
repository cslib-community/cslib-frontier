/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Pairing.BGLS
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for BGLS aggregate signatures

Ordinary `module` client checks for `CslibFrontier.Crypto.Computational.Pairing.BGLS` over
`ZMod 11` and the shared `primePairing` / `d7` fixture: honest aggregation, incremental append,
permutation invariance and mismatched-length rejection, algebraic and probability-one typed-ROM
rogue-key attacks, strictness of `koskAdmissible` over single-occurrence KOSK (repeating `pk*` on
an already-signed message), rejection of uncertified co-signers and two fresh occurrences of `pk*`,
a `(1, 1)`-query replaying `KoskForger` (`koskGame = 0`), and a `(1, 2)`-query winning `KoskForger`
(`koskGame = 1`) instantiating `succProbability_koskGame_le_single` and
`succProbability_koskGame_le_coCdh` with positive LHS.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BGLSAggregate

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

/-- Self-pairing `e(x, y) = x * y` on `ZMod 11`. -/
private abbrev e11 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.mul (ZMod 11) (ZMod 11)

private instance : Fact d7.val.Prime := ⟨d7.property⟩

/-- Honest 3-signer aggregation, incremental append, permutation invariance, and tampered-signature
and unequal-length rejection over `ZMod 11`. -/
example :
    let sks : List (ZMod 11) := [2, 3, 7]
    let pks := sks.map (· • (1 : ZMod 11))
    let hs : List (ZMod 11) := [4, 5, 6]
    let σ := (List.zipWith (· • ·) sks hs).sum
    verify e11 1 pks hs σ ∧
      verify e11 1 (pks ++ [5]) (hs ++ [8]) (σ + (5 : ZMod 11) • 8) ∧
      verify e11 1 [7, 2, 3] [6, 4, 5] σ ∧
      ¬ verify e11 1 pks hs (σ + 1) ∧
      ¬ verify e11 1 pks [4, 5] σ := by
  intro sks pks hs σ
  have hhon : verify e11 1 pks hs σ := verify_sum_honest e11 1 rfl
  have hsingle : verify e11 1 [5] [8] ((5 : ZMod 11) • 8) := by decide
  have hperm : (pks.zip hs).Perm ([7, 2, 3].zip [6, 4, 5]) := by decide
  refine ⟨hhon, verify_append hhon hsingle,
    (verify_perm e11 1 (pks₁ := pks) (hs₁ := hs) (pks₂ := [7, 2, 3]) (hs₂ := [6, 4, 5]) σ
      rfl rfl hperm).mp hhon, by decide, by decide⟩

/-- Non-degenerate algebraic rogue-key forgery (`pk₁ = 3`, `β = 5`, `pk₂ = 2 ≠ 0`, `pk₂ ≠ 3`,
`h = 4`, `σ = 9 ≠ 0`) and `β = 0` cancellation (`pk₂ = -3`, `σ = 0`), plus the probability-one
zero-query typed-ROM rogue-key attack on `primePairing` at `d7`. -/
example :
    let pk₂ : ZMod 11 := (5 : ZMod 11) • 1 - 3
    pk₂ ≠ 0 ∧ pk₂ ≠ 3 ∧ verify e11 1 [3, pk₂] [4, 4] ((5 : ZMod 11) • 4) ∧
      verify e11 1 [3, -3] [4, 4] 0 ∧
      (rogueKeyForger primePairing d7).CallBounded 0 0 ∧
      Game.succProbability (unrestrictedGame primePairing d7 (rogueKeyForger primePairing d7)) =
        1 := by
  exact ⟨by decide, by decide, rogueKey_attack e11 1 3 4 5,
    by simpa using rogueKey_attack e11 1 3 4 0,
    callBounded_rogueKeyForger primePairing d7,
    succProbability_unrestrictedGame_rogueKeyForger_eq_one primePairing d7⟩

/-- Boundary witnesses for `koskAdmissible` on `primePairing` at `d7`:
1. Strictness over single-occurrence KOSK: `pk = 3` repeats on signed `[false]` and fresh `[true]`,
   so `pks.count pk = 2 ≠ 1` yet `koskAdmissible = true` (and `asigFresh = true`).
2. Rejects an uncertified non-challenge key (`sk = none` for `pk' = 4 ≠ 3`).
3. Rejects two fresh occurrences of `pk = 3` (`countP = 2 ≠ 1`).
4. Accepts a single-occurrence certified fresh forgery via `koskAdmissible_of_count_one`. -/
example :
    let pk : primePairing.G₁.Carrier d7 := (3 : ZMod 7)
    let pks : List (primePairing.G₁.Carrier d7) := [(3 : ZMod 7), 3, 4]
    let ms : List (List Bool) := [[false], [true], [false, true]]
    let sks : List (Option (ZMod (primePairing.G₀.order d7))) := [none, none, some 4]
    let signed : List (List Bool) := [[false]]
    koskAdmissible primePairing d7 pk pks ms sks signed = true ∧
      pks.count pk = 2 ∧
      AggregateSignature.asigFresh pk pks ms signed = true ∧
      koskAdmissible primePairing d7 pk pks ms [none, none, none] signed = false ∧
      koskAdmissible primePairing d7 pk pks ms sks [] = false ∧
      koskAdmissible primePairing d7 pk [(3 : ZMod 7), 4] [[true], [false]] [none, some 4]
        signed = true := by
  intro pk pks ms sks signed
  have hadm : koskAdmissible primePairing d7 pk pks ms sks signed = true := by
    simp only [koskAdmissible, pk, pks, ms, sks, signed]
    decide
  have hfr : AggregateSignature.asigFresh pk pks ms signed = true := by
    convert asigFresh_of_koskAdmissible primePairing d7 hadm
  refine ⟨hadm, by decide, hfr, ?_, ?_, ?_⟩
  · simp only [koskAdmissible, pk, pks, ms, signed]
    decide
  · simp only [koskAdmissible, pk, pks, ms, sks]
    decide
  · exact koskAdmissible_of_count_one primePairing d7 rfl (by decide)
      (by simp only [pk]; decide) (by decide)

/-- Concrete `(1, 1)`-query `KoskForger` that signs `[false]`, hashes `[true]`, and replays the
already-signed message `[false]` on both entries alongside a certified co-signer `sk = 2` (so
`countP = 0` for every challenge key `pk`). -/
private noncomputable def replayKoskForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let _ ← OracleComp.query (.inr [true])
    return ⟨[pk, (2 : ZMod (P.G₀.order d)) • P.G₁.generator d], [[false], [false]],
      [none, some 2], s + (2 : ZMod (P.G₀.order d)) • s⟩

private theorem replayKoskForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    let A := replayKoskForger P d
    A.CallBounded 1 1 ∧
      (koskToSingleForger P d 3 A).CallBounded 1 (1 + 3) ∧
      koskGame P d 3 A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 1 := fun _ _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
     ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩
  have hzero : koskGame P d 3 A true = 0 := by
    by_contra hne
    have hmem : true ∈ (koskGame P d 3 A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [koskGame_eq] at hmem
    simp only [A, replayKoskForger, interp_norm, handler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, koskAdmissible] at hmem
  exact ⟨hcb, callBounded_koskToSingleForger P d 3 hcb, hzero⟩

/-- Exercising signing-query logging (`koskGame = 0` on a replayed message) and `koskToSingleForger`
query overhead `(1, 1) → (1, 1 + 3)` on `primePairing` at `d7` with `N = 3`. -/
example :
    let A := replayKoskForger primePairing d7
    A.CallBounded 1 1 ∧
      (koskToSingleForger primePairing d7 3 A).CallBounded 1 (1 + 3) ∧
      koskGame primePairing d7 3 A true = 0 := by
  have ⟨hcb, hto, hzero⟩ := replayKoskForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, hto, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 2)`-query winning `KoskForger` on `primePairing` at `d7`: since `pk = α • 1 = α`
in `ZMod 7`, it signs `[false]`, hashes `[true]` and `[false, true]`, and outputs a 3-signer
aggregate repeating `pk` on the already-signed `[false]`, adding a fresh `(pk, [true])`, and
certifying co-signer `pk + 1`. -/
private noncomputable def winKoskForger : KoskForger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let h₂ ← OracleComp.query (.inr [false, true])
    let pk' : primePairing.G₁.Carrier d7 := (pk : ZMod 7) + 1
    let sk' : ZMod (primePairing.G₀.order d7) := pk'
    return ⟨[pk, pk, pk'], [[false], [true], [false, true]], [none, none, some sk'],
      s + (pk : ZMod 7) • h₁ + sk' • h₂⟩

private theorem winKoskForger_callBounded : winKoskForger.CallBounded 1 2 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

private theorem koskGame_winKoskForger_true :
    koskGame primePairing d7 3 winKoskForger true = 1 := by
  have hfalse : koskGame primePairing d7 3 winKoskForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (koskGame primePairing d7 3 winKoskForger).support :=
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
    rw [koskGame_eq] at hmem
    simp only [winKoskForger, hashAll, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁, ho₂] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, h₂, hfin⟩
    have hr₀ : oracle (ZMod 7) [false]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₀, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne02.symm, hne01.symm])
    have hr₁ : oracle (ZMod 7) [true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne12.symm])
    have hr₂ : oracle (ZMod 7) [false, true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hα : (α : ZMod 7) + 1 ≠ α := fun h => by
      have : (1 : ZMod 7) = 0 := by linear_combination h
      exact absurd this (by decide)
    have hver : verify (primePairing.pair d7) (1 : ZMod 7) [α, α, α + 1] [h₀, h₁, h₂]
        (α * h₀ + α * h₁ + (α + 1) * h₂) := by
      refine ⟨rfl, ?_⟩
      change primePairing.pair d7 _ (1 : ZMod 7) =
        primePairing.pair d7 h₀ α +
          (primePairing.pair d7 h₁ α + (primePairing.pair d7 h₂ (α + 1) + 0))
      simp only [hpair]
      ring
    simp only [List.mapM_cons, List.mapM_nil, interp_norm] at hfin
    simp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, hr₀, hr₁, hr₂, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, koskAdmissible, koskCertified, hα, hne01, hver,
      decide_true, decide_false, Bool.and_true, Bool.true_or, Bool.false_or, Option.any_some,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right, List.countP_cons,
      List.countP_nil, List.all_cons, List.all_nil, List.mem_singleton, not_true_eq_false,
      not_false_eq_true, false_and, and_false, and_true, Nat.le_refl, ↓reduceIte,
      Bool.false_eq_true, zero_add, add_zero] at hfin
  have hsum := (koskGame primePairing d7 3 winKoskForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete winning witness on `primePairing` at `d7`: `winKoskForger` wins `koskGame` with
probability `1` (exercising repeated-`pk` signed entries, certified co-signers, and a fresh
`(pk, [true])`), giving positive LHS `1` in both `succProbability_koskGame_le_single` and
`succProbability_koskGame_le_coCdh`. -/
example :
    winKoskForger.CallBounded 1 2 ∧
      koskGame primePairing d7 3 winKoskForger true = 1 ∧
      (1 : NNReal) ≤ Game.succProbability
        (eufCmaGame (primePairing.blsTypedROMScheme d7)
          (koskToSingleForger primePairing d7 3 winKoskForger)) ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← primePairing.blsBankedReduction d7
          (koskToSingleForger primePairing d7 3 winKoskForger) (1 + (2 + 3) + 1)
          ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  have h1 := koskGame_winKoskForger_true
  have hsucc : Game.succProbability (koskGame primePairing d7 3 winKoskForger) = 1 := by
    simp [Game.succProbability, h1]
  have hsingle := succProbability_koskGame_le_single primePairing d7 3 winKoskForger
  have hcdh := succProbability_koskGame_le_coCdh primePairing d7 3 winKoskForger
    winKoskForger_callBounded
  rw [hsucc] at hsingle hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winKoskForger_callBounded, h1, hsingle, by simpa only [hdec, NNReal.coe_one] using hcdh⟩

end CslibFrontierTests.Crypto.BGLSAggregate
