/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Pairing.BDN
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for BDN compact multi-signatures

Ordinary `module` client checks for `CslibFrontier.Crypto.Computational.Pairing.BDN`, covering:
honest and weighted aggregation, permutation invariance and negative verification, unweighted
rogue-key forgery (including `β = 0` key cancellation), uniform aggregate-key distribution (and
necessity of `pk₁ ≠ 0`), KOSK and forking extraction on `primePairing`, a `(1, 2)`-query replaying
`KoskForger` exercising signing-query logging and freshness/multiplicity-zero rejection
(`koskGame = 0`), and a `(1, 1)`-query `pk`-reading winning `KoskForger` (`koskGame = 1`)
instantiating `succProbability_koskGame_le_single` and `succProbability_koskGame_le_coCdh` with
positive LHS.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BDNMultiSig

open Cslib Cslib.Crypto Cslib.Crypto.BDN Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped ENNReal

/-- Self-pairing `e(x, y) = x * y` on `ZMod 11`. -/
private abbrev e11 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.mul (ZMod 11) (ZMod 11)

private instance : Fact d7.val.Prime := ⟨d7.property⟩

/-- Honest 3-signer share aggregation and weighted aggregation of plain BLS signatures both verify
over `ZMod 11`, yield a nonzero aggregate key, remain invariant under permutation, and reject a
tampered signature. -/
example :
    let a : ZMod 11 → List (ZMod 11) → ZMod 11 := fun pk _ => pk + 2
    let sks : List (ZMod 11) := [3, 5, 7]
    let L := sks.map (· • (1 : ZMod 11))
    let σ := (sks.map fun sk => sign a sk (sk • 1) L 4).sum
    multiVerify e11 1 a L 4 σ ∧
      multiVerify e11 1 a L 4 (aggregateWeighted a L (sks.map (· • (4 : ZMod 11)))) ∧
      multiVerify e11 1 a [7, 3, 5] 4 σ ∧
      ¬ multiVerify e11 1 a L 4 (σ + 1) ∧
      keyAgg a L ≠ 0 := by
  intro a sks L σ
  have hhon : multiVerify e11 1 a L 4 σ := multiVerify_honest e11 1 a sks 4
  have hperm : L.Perm [7, 3, 5] := by decide
  refine ⟨hhon, ?_, (multiVerify_perm e11 1 hperm (fun _ _ => rfl) 4 σ).mp hhon,
    by decide, by decide⟩
  exact multiVerify_weighted_of_verify e11 1 a L 4 _ (by decide) (by decide)

/-- Non-degenerate unweighted rogue-key forgery over `ZMod 11` (`pk₁ = 3`, `β = 5`, `pk₂ = 2 ≠ 3`,
`h = 4`, `σ = 9`) and `β = 0` key cancellation (`pk₂ = 8 = -3`, `keyAgg = 0`), contrasted with
exact uniformity on `ZMod 11` for both 2-key and 3-key duplicate-free lists under a uniform weight
for `pk₁ = 3`. -/
example :
    multiVerify e11 1 (fun _ _ => 1) [3, 2] 4 9 ∧
      keyAgg (fun _ _ => (1 : ZMod 11)) [(3 : ZMod 11), -3] = 0 ∧
      ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
        keyAgg (fun pk _ => Function.update (fun _ => (6 : ZMod 11)) (3 : ZMod 11) a₁ pk)
          [(3 : ZMod 11), 2]) = PMF.uniformOfFintype (ZMod 11) ∧
      ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
        keyAgg (fun pk _ => Function.update (fun pk : ZMod 11 => pk + 1) (3 : ZMod 11) a₁ pk)
          [(3 : ZMod 11), 2, 7]) = PMF.uniformOfFintype (ZMod 11) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact uniform_keyAgg (by simp) (by decide) (by decide) (by decide +revert) _
  · exact uniform_keyAgg (by simp) (by decide) (by decide) (by decide +revert) _

/-- Necessity of `pk₁ ≠ 0` in `uniform_keyAgg`: when `pk₁ = 0` and all other weights are `0`, the
aggregate key hits `0` with probability `1 ≠ 1 / 11`. -/
example :
    ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
      keyAgg (fun pk _ => Function.update (fun _ => (0 : ZMod 11)) (0 : ZMod 11) a₁ pk)
        [(0 : ZMod 11), 2]) 0 = 1 := by
  have h20 : (2 : ZMod 11) ≠ 0 := by decide
  have hconst : (fun a₁ : ZMod 11 =>
      keyAgg (fun pk _ => Function.update (fun _ => (0 : ZMod 11)) (0 : ZMod 11) a₁ pk)
        [(0 : ZMod 11), 2]) = fun _ => 0 :=
    funext fun a₁ => by simp [keyAgg, Function.update, h20]
  rw [hconst]
  simp only [PMF.map, Function.comp_def, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

/-- KOSK extraction with multiplicity `c = 2` and two co-signers (`sks = [4, 7]`) over `ZMod 11`,
recovering a valid plain BLS signature for `pk = 3`. -/
example :
    let pk : ZMod 11 := 3
    let sks : List (ZMod 11) := [4, 7]
    let h : ZMod 11 := 5
    let σ : ZMod 11 := (2 * 3 + 4 + 7) • h
    e11 ((2 : ZMod 11)⁻¹ • (σ - (sks.map (· • h)).sum)) 1 = e11 h pk := by
  intro pk sks h σ
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hperm : [4, 3, 7, 3].Perm (List.replicate 2 pk ++ sks.map (· • (1 : ZMod 11))) := by
    decide +revert
  exact koskExtract_verify e11 1 hperm (by decide +revert) (by decide +revert)

/-- `forkExtract_coCdh` on `primePairing` at `d7` (`p = 7`, `α = 3`, `β = 5`, co-signer `2`, weights
`2` vs `6` at `pk* = 3`). -/
example :
    let a₁ : primePairing.G₁.Carrier d7 → List (primePairing.G₁.Carrier d7) →
        ZMod (primePairing.G₀.order d7) := fun pk _ => if pk = (3 : ZMod 7) then 2 else 4
    let a₂ : primePairing.G₁.Carrier d7 → List (primePairing.G₁.Carrier d7) →
        ZMod (primePairing.G₀.order d7) := fun pk _ => if pk = (3 : ZMod 7) then 6 else 4
    let L : List (primePairing.G₁.Carrier d7) := [(3 : ZMod 7), (2 : ZMod 7)]
    let σ₁ : primePairing.G₀.Carrier d7 := (1 : ZMod 7) • (5 : ZMod 7) • keyAgg a₁ L
    let σ₂ : primePairing.G₀.Carrier d7 := (2 : ZMod 7) • (5 : ZMod 7) • keyAgg a₂ L
    (a₁ (3 : ZMod 7) L - a₂ (3 : ZMod 7) L)⁻¹ •
      ((1 : ZMod 7)⁻¹ • σ₁ - (2 : ZMod 7)⁻¹ • σ₂) =
        ((3 : ZMod 7) * (5 : ZMod 7)) • primePairing.G₀.generator d7 := by
  intro a₁ a₂ L σ₁ σ₂
  have hpair : ∀ (x y : ZMod 7), primePairing.pair d7 x y = x * y := fun x y => by
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
  have h3 : (3 : ZMod 7) • primePairing.G₁.generator d7 = (3 : ZMod 7) := mul_one _
  have hLnd : L.Nodup := by decide
  have hLmem : (3 : ZMod 7) • primePairing.G₁.generator d7 ∈ L := by rw [h3]; simp [L]
  have hdiff : a₁ ((3 : ZMod 7) • primePairing.G₁.generator d7) L ≠
      a₂ ((3 : ZMod 7) • primePairing.G₁.generator d7) L := by
    rw [h3]; simp only [a₁, a₂, ↓reduceIte]; decide
  refine forkExtract_coCdh primePairing d7 (α := 3) (β := 5) (r₁ := 1) (r₂ := 2)
    hLnd hLmem (fun x _ hx => by rw [h3] at hx; simp [a₁, a₂, hx]) hdiff
    (by decide) (by decide) ?_ ?_
  · change primePairing.pair d7 σ₁ (1 : ZMod 7) =
      primePairing.pair d7 ((1 : ZMod 7) * ((5 : ZMod 7) * 1)) (keyAgg a₁ L)
    rw [hpair, hpair]
    change (1 : ZMod 7) * (5 * keyAgg a₁ L) * 1 = 1 * (5 * 1) * keyAgg a₁ L
    ring
  · change primePairing.pair d7 σ₂ (1 : ZMod 7) =
      primePairing.pair d7 ((2 : ZMod 7) * ((5 : ZMod 7) * 1)) (keyAgg a₂ L)
    rw [hpair, hpair]
    change (2 : ZMod 7) * (5 * keyAgg a₂ L) * 1 = 2 * (5 * 1) * keyAgg a₂ L
    ring

/-- `KoskWins` boundary checks on `primePairing` at `d7`: rejects a replayed signed message and
multiplicity `7 ≡ 0 (mod 7)`, and accepts a fresh message with a valid unweighted multi-signature
for multiplicity `2` and one known co-signer `sk = 4`. -/
example :
    ¬ KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨2, [4], [true], (2 * 3 + 4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] ∧
      ¬ KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨7, [4], [false], (4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] ∧
      KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨2, [4], [false], (2 * 3 + 4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] := by
  refine ⟨by simp [KoskWins], ?_, ?_⟩
  · intro ⟨h7, _, _⟩
    exact h7 (by decide)
  · refine ⟨by decide, by decide, ?_⟩
    change primePairing.pair d7 ((2 * 3 + 4 : ZMod 7) * 5) (1 : ZMod 7) =
      primePairing.pair d7 5 ((1 : ZMod 7) * 3 + ((1 : ZMod 7) * 3 + ((1 : ZMod 7) * (4 * 1) + 0)))
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    ring

/-- Concrete `(1, 2)`-query `KoskForger` that hashes `[false]`, signs `[true]`, hashes `[true]`,
and replays the signed message `[true]` with multiplicity `2` and one known co-signer `sk = 4`. -/
private noncomputable def replayForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let _ ← OracleComp.query (.inr [false])
    let s ← OracleComp.query (.inl [true])
    let h ← OracleComp.query (.inr [true])
    return ⟨2, [4], [true],
      (2 : ZMod (P.G₀.order d)) • s + (4 : ZMod (P.G₀.order d)) • h⟩

private theorem replayForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    let A := replayForger P d
    A.CallBounded 1 2 ∧ (koskToBls A).CallBounded 1 3 ∧ koskGame P d A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 2 := fun _ _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [true])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
     ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [true])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩
  have hzero : koskGame P d A true = 0 := by
    by_contra hne
    have hmem : true ∈ (koskGame P d A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [koskGame_eq] at hmem
    simp only [A, replayForger, interp_norm, handler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, KoskWins] at hmem
  exact ⟨hcb, hcb.koskToBls, hzero⟩

/-- Exercising signing-query logging, hash querying, `koskToBls` query overhead, and `koskGame = 0`
on a replayed signature on `primePairing` at `d7`. -/
example :
    let A := replayForger primePairing d7
    A.CallBounded 1 2 ∧ (koskToBls A).CallBounded 1 3 ∧ koskGame primePairing d7 A true = 0 := by
  have ⟨hcb, hto, hzero⟩ := replayForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, hto, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 1)`-query `pk`-reading winning `KoskForger` on `primePairing` at `d7`: signs
`[false]`, hashes `[true]`, and outputs a valid unweighted multi-signature on `[true]` for
multiplicity `2` and known co-signer `sk = 4` using `pk = α • 1 = α` in `ZMod 7`. -/
private noncomputable def winKoskForger : KoskForger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (.inl [false])
    let h ← OracleComp.query (.inr [true])
    return ⟨2, [4], [true], (2 * (pk : ZMod 7) + 4) • h⟩

private theorem winKoskForger_callBounded : winKoskForger.CallBounded 1 1 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

private theorem koskGame_winKoskForger_true :
    koskGame primePairing d7 winKoskForger true = 1 := by
  have hfalse : koskGame primePairing d7 winKoskForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (koskGame primePairing d7 winKoskForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hne01 : ([true] : List Bool) ≠ [false] := by decide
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
    rw [koskGame_eq] at hmem
    simp only [winKoskForger, interp_norm, handler, PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, hfin⟩
    have hr₁ : oracle (ZMod 7) [true] [([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hwin : KoskWins (P := primePairing) (d := d7) α
        ⟨2, [4], [true], (2 * α + 4) * h₁⟩ h₁ [[false]] := by
      refine ⟨?_, ?_, ?_⟩
      · change (2 : ZMod 7) ≠ 0
        decide
      · change ([true] : List Bool) ∉ [[false]]
        decide
      · change primePairing.pair d7 ((2 * α + 4) * h₁) (1 : ZMod 7) =
          primePairing.pair d7 h₁ ((1 : ZMod 7) * α +
            ((1 : ZMod 7) * α + ((1 : ZMod 7) * (4 * 1) + 0)))
        simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
        ring
    simp only [hr₁, pmf_norm, PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, decide_eq_false_iff_not, Bool.false_eq] at hfin
    exact hfin hwin
  have hsum := (koskGame primePairing d7 winKoskForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete `pk`-reading winning witness on `primePairing` at `d7`: `winKoskForger` calls both
`Sign` and `H₀`, satisfies `KoskForger.CallBounded 1 1` (and `(koskToBls winKoskForger)` satisfies
`CallBounded 1 2`), wins `koskGame` with probability `1`, and gives positive LHS `1` in both
`succProbability_koskGame_le_single` and `succProbability_koskGame_le_coCdh`. -/
example :
    winKoskForger.CallBounded 1 1 ∧
      (koskToBls winKoskForger).CallBounded 1 2 ∧
      koskGame primePairing d7 winKoskForger true = 1 ∧
      (1 : NNReal) ≤ Game.succProbability
        (eufCmaGame (primePairing.blsTypedROMScheme d7) (koskToBls winKoskForger)) ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← primePairing.blsBankedReduction d7 (koskToBls winKoskForger) (1 + (1 + 1) + 1)
          ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  have h1 := koskGame_winKoskForger_true
  have hsucc : Game.succProbability (koskGame primePairing d7 winKoskForger) = 1 := by
    simp [Game.succProbability, h1]
  have hsingle := succProbability_koskGame_le_single winKoskForger
  have hcdh := succProbability_koskGame_le_coCdh winKoskForger winKoskForger_callBounded
  rw [hsucc] at hsingle hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winKoskForger_callBounded, winKoskForger_callBounded.koskToBls, h1, hsingle,
    by simpa only [hdec, NNReal.coe_one] using hcdh⟩

end CslibFrontierTests.Crypto.BDNMultiSig
