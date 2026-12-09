/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Pairing.BDN.Forking
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for plain public-key BDN multi-signature forking bound

Ordinary `module` client checks for `CslibFrontier.Crypto.Computational.Pairing.BDN.Forking` over
the shared `primePairing` fixture (`d7` and `d19`): `Wins` boundary acceptance and rejection
(duplicate key list, missing challenge key, replayed signed message), a concrete `(1, 1, 1)`-query
replaying `Forger` (`eufCmaGame = 0`), and a concrete `(1, 1, 1)`-query `pk`-reading winning
`Forger` (`eufCmaGame = 1`) at `d19` (`q = 19`), where the additive error terms in
`succProbability_eufCmaGame_le_coCdh` sum to `15.88 / 19 < 1` and force strictly positive co-CDH
success probability.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BDNForking

open Cslib Cslib.Crypto Cslib.Crypto.BDN Cslib.Crypto.Protocols Cslib.Probability
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

private abbrev d19 : PrimeDesc := ⟨19, by decide⟩

private instance : Fact d7.val.Prime := ⟨d7.property⟩
private instance : Fact d19.val.Prime := ⟨d19.property⟩

/-- `Wins` boundary witnesses on `primePairing` at `d7`:
1. Rejects a duplicate key list `[3, 3]` (`¬ Nodup`).
2. Rejects a duplicate-free list `[2, 4]` missing `pk = 3`.
3. Rejects an already-signed message `[true] ∈ [[true]]`.
4. Accepts a duplicate-free list `[3, 4]` containing `pk = 3`, fresh message `[false]`, and valid
   weighted multi-signature. -/
example :
    let w : primePairing.G₁.Carrier d7 → ZMod (primePairing.G₀.order d7) := fun pk => pk + 1
    let h : primePairing.G₀.Carrier d7 := (5 : ZMod 7)
    let σDup : primePairing.G₀.Carrier d7 := (w 3 * 3 + w 3 * 3) • h
    let σMiss : primePairing.G₀.Carrier d7 := (w 2 * 2 + w 4 * 4) • h
    let σGood : primePairing.G₀.Carrier d7 := (w 3 * 3 + w 4 * 4) • h
    ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 3], [false], σDup⟩, h, w⟩ [[true]] ∧
      ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(2 : ZMod 7), 4], [false], σMiss⟩, h, w⟩ [[true]] ∧
      ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 4], [true], σGood⟩, h, w⟩ [[true]] ∧
      Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 4], [false], σGood⟩, h, w⟩ [[true]] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨hnd, _, _, _⟩
    exact (by decide : ¬ ([(3 : ZMod 7), 3]).Nodup) hnd
  · intro ⟨_, hmem, _, _⟩
    exact (by decide : (3 : ZMod 7) ∉ [(2 : ZMod 7), 4]) hmem
  · intro ⟨_, _, hfresh, _⟩
    exact hfresh List.mem_cons_self
  · refine ⟨by decide, by decide, by decide, ?_⟩
    change primePairing.pair d7 _ (1 : ZMod 7) = primePairing.pair d7 _ _
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply,
      keyAgg]
    decide

/-- Concrete `(1, 1, 1)`-query plain-public-key `Forger` exercising all three oracle channels
(`Sign`, `H₀`, and `H₁`) and outputting a replayed signed message `[true]`. -/
private noncomputable def replayBdnForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Forger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (spec := Spec P d) (.inl [true])
    let _ ← OracleComp.query (spec := Spec P d) (.inr (.inl [false]))
    let w ← OracleComp.query (spec := Spec P d) (.inr (.inr [pk]))
    return ⟨[pk], [true], w pk • s⟩

private theorem replayBdnForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] :
    let A := replayBdnForger P d
    A.CallBounded 1 1 1 ∧ eufCmaGame P d A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 1 1 := fun pk _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [signCost]),
     ((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₀Cost]),
     ((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₁Cost])⟩
  have hzero : eufCmaGame P d A true = 0 := by
    by_contra hne
    have hmem : true ∈ (eufCmaGame P d A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [eufCmaGame_eq] at hmem
    simp only [A, replayBdnForger, bdnRun, interp_norm, gameHandler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, Wins] at hmem
  exact ⟨hcb, hzero⟩

/-- Exercising all three oracle channels (`CallBounded 1 1 1`) and signing-query logging
(`eufCmaGame = 0` on a replayed message) on `primePairing` at `d7`. -/
example :
    let A := replayBdnForger primePairing d7
    A.CallBounded 1 1 1 ∧ eufCmaGame primePairing d7 A true = 0 := by
  have ⟨hcb, hzero⟩ := replayBdnForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 1, 1)`-query `pk`-reading winning `Forger` on `primePairing` at `d19`: signs
`[true]`, hashes `H₀([false])`, queries `H₁([pk, pk + 1])`, and outputs a valid 2-signer BDN
multi-signature on the fresh message `[false]` with duplicate-free key list `[pk, pk + 1]`. -/
private noncomputable def winBdnForger : Forger primePairing d19 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (spec := Spec primePairing d19) (.inl [true])
    let h₁ ← OracleComp.query (spec := Spec primePairing d19) (.inr (.inl [false]))
    let pk' : primePairing.G₁.Carrier d19 := (pk : ZMod 19) + 1
    let w ← OracleComp.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))
    return ⟨[pk, pk'], [false], (w pk * (pk : ZMod 19) + w pk' * (pk' : ZMod 19)) • h₁⟩

private theorem winBdnForger_callBounded : winBdnForger.CallBounded 1 1 1 := fun pk _ =>
  let pk' : primePairing.G₁.Carrier d19 := (pk : ZMod 19) + 1
  ⟨((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [signCost]),
   ((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₀Cost]),
   ((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₁Cost])⟩

private theorem eufCmaGame_winBdnForger_true :
    eufCmaGame primePairing d19 winBdnForger true = 1 := by
  have hfalse : eufCmaGame primePairing d19 winBdnForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (eufCmaGame primePairing d19 winBdnForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hpair : ∀ (x y : ZMod 19), primePairing.pair d19 x y = x * y := fun x y => by
      simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    have hne01 : ([false] : List Bool) ≠ [true] := by decide
    have ho₀ : ROMSignature.oracle (ZMod 19) [true] [] =
        (PMF.uniformOfFintype (ZMod 19)).map fun h₀ => (h₀, [([true], h₀)]) := by
      change (ROMSignature.oracle (ZMod 19) [true]).run [] = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 19,
        ROMSignature.oracle (ZMod 19) [false] [([true], h₀)] =
          (PMF.uniformOfFintype (ZMod 19)).map fun h₁ =>
            (h₁, [([false], h₁), ([true], h₀)]) := fun h₀ => by
      change (ROMSignature.oracle (ZMod 19) [false]).run [([true], h₀)] = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    rw [eufCmaGame_eq] at hmem
    simp only [winBdnForger, bdnRun, interp_norm, gameHandler] at hmem
    simp only [StateT.run, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, w, hw, hfin⟩
    have hw_eq : w.2 = [([α • (1 : ZMod 19), α • 1 + 1], w.1)] := by
      simp only [ROMSignature.oracle, memoize, List.lookup_nil, pmf_norm] at hw
      supp_cases hw with ⟨w₀, hpair_w⟩
      rw [hpair_w]
    have hr₁ : ROMSignature.oracle (ZMod 19) [false] [([false], h₁), ([true], h₀)] =
        PMF.pure (h₁, [([false], h₁), ([true], h₀)]) :=
      ROMSignature.run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    rw [hw_eq] at hfin
    obtain ⟨_, h1eq, a₁, ha₁, hfin⟩ := hfin
    rw [hr₁, PMF.support_pure, Set.mem_singleton_iff] at h1eq
    subst h1eq
    simp only [ROMSignature.oracle, memoize, List.lookup, beq_self_eq_true,
      PMF.monad_pure_eq_pure, PMF.support_pure, Set.mem_singleton_iff] at ha₁
    subst ha₁
    have hα : (α : ZMod 19) ≠ α + 1 := fun h => by
      have : (1 : ZMod 19) = 0 := by linear_combination -h
      exact absurd this (by decide)
    have hwin : Wins (P := primePairing) (d := d19) (α • (1 : ZMod 19))
        ⟨⟨[α • (1 : ZMod 19), α • 1 + 1], [false],
          (w.1 (α • (1 : ZMod 19)) * (α • (1 : ZMod 19)) +
            w.1 (α • (1 : ZMod 19) + 1) * (α • (1 : ZMod 19) + 1)) • h₁⟩, h₁, w.1⟩ [[true]] := by
      refine ⟨by simp [List.nodup_cons, smul_eq_mul, mul_one, hα], List.mem_cons_self,
        by simp [hne01], ?_⟩
      change primePairing.pair d19 _ (1 : ZMod 19) = primePairing.pair d19 h₁ (keyAgg _ _)
      simp only [hpair, keyAgg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        smul_eq_mul, mul_one, add_zero]
      ring
    simp only [hwin, decide_true, Bool.false_eq_true] at hfin
  have hsum := (eufCmaGame primePairing d19 winBdnForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete `< 1` error-regime winning witness on `primePairing` at `d19` (`q = 19`):
`winBdnForger` wins `eufCmaGame` with probability `1` while the additive error terms in
`succProbability_eufCmaGame_le_coCdh` sum to `15.88 / 19 < 1`, forcing strictly positive co-CDH
success probability. -/
example :
    let coCdhGame := do
      let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d19))
      let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d19))
      let z ← forkCoCDHReduction winBdnForger (1 + 1 + 1 + 2) (1 + 1)
        ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
        (α • primePairing.G₀.generator d19) (α • primePairing.G₁.generator d19)
        (β • primePairing.G₀.generator d19)
      return decide (z = (α * β) • primePairing.G₀.generator d19)
    winBdnForger.CallBounded 1 1 1 ∧
      eufCmaGame primePairing d19 winBdnForger true = 1 ∧
      2.72 * ((1 : ℕ) + 1 : ℝ) * ((1 + 1 : ℝ) / primePairing.G₀.order d19) +
        ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) < 1 ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (((1 + 1 : ℝ) / primePairing.G₀.order d19) +
        Real.sqrt ((1 + 1 : ℝ) * Game.succProbability coCdhGame)) +
        ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) ∧
      (0 : ℝ) < Game.succProbability coCdhGame := by
  intro coCdhGame
  have h1 := eufCmaGame_winBdnForger_true
  have hsucc : Game.succProbability (eufCmaGame primePairing d19 winBdnForger) = 1 := by
    simp [Game.succProbability, h1]
  have hdec : ∀ (a b : ZMod d19.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d19 a b) =
        @decide (a = b) (ZMod.decidableEq d19.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  have hcdh : (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (((1 + 1 : ℝ) / primePairing.G₀.order d19) +
      Real.sqrt ((1 + 1 : ℝ) * Game.succProbability coCdhGame)) +
      ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) := by
    have h := succProbability_eufCmaGame_le_coCdh winBdnForger winBdnForger_callBounded
    rw [hsucc] at h
    simpa only [coCdhGame, hdec, NNReal.coe_one, Nat.cast_one] using h
  have herr : 2.72 * ((1 : ℕ) + 1 : ℝ) * ((1 + 1 : ℝ) / primePairing.G₀.order d19) +
      ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) < 1 := by
    have hq : (primePairing.G₀.order d19 : ℝ) = 19 := by norm_num [primePairing, d19]
    rw [hq]
    norm_num
  have hpos : (0 : ℝ) < Game.succProbability coCdhGame := by
    by_contra hle
    have hzero : (Game.succProbability coCdhGame : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (NNReal.coe_nonneg _)
    rw [hzero, mul_zero, Real.sqrt_zero, add_zero] at hcdh
    linarith
  exact ⟨winBdnForger_callBounded, h1, herr, hcdh, hpos⟩

end CslibFrontierTests.Crypto.BDNForking
