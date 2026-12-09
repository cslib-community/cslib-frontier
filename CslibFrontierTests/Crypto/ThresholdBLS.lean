/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Threshold.BLS
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Data.Fin.VecNotation

/-!
# Checked instances for threshold BLS signatures

Concrete non-vacuity, partial-signing oracle logging (`i ∈ I` vs. `i ∉ I`), co-CDH bound
instantiation (`succProbability_threshBLSEufCmaGame_le_coCdh`), and negative authorized-coalition
forgery witnesses for `CslibFrontier.Crypto.Protocols.Threshold.BLS` over
`CslibFrontierTests.Crypto.Pairing.primePairing` at `p = 11`, `Party = Fin 5`, threshold `t = 2`,
using plain module imports (no `import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.BLS
open CslibFrontierTests.Crypto.Pairing

private abbrev testDesc : primePairing.G₀.Desc := ⟨11, by decide⟩

local instance : Fact (primePairing.G₀.order testDesc).Prime :=
  ⟨primePairing.G₀.prime_order testDesc⟩

private abbrev testParams : Shamir.Params (ZMod (primePairing.G₀.order testDesc)) (Fin 5) :=
  { threshold := 2
    threshold_lt_card := by decide
    point := fun i => (i.val + 1 : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | cases hij
    point_nonzero := show ∀ i : Fin 5, (i.val + 1 : ZMod 11) ≠ 0 by decide }

private noncomputable def coCdhWith (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Party : Type} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (I : Finset Party)
    (hI : I.card ≤ params.threshold) (A : ThreshBLSForger P d params I) (Qs Qro : ℕ) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let z ← P.blsBankedReduction d (threshToSingleBLSForger P d params I hI A)
    (Qs + (Qs + Qro) + 1)
    ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
    (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
  return decide (z = (α * β) • P.G₀.generator d)

private theorem coCdhWith_bound (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {Party : Type} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (I : Finset Party)
    (hI : I.card ≤ params.threshold) (A : ThreshBLSForger P d params I) {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (threshBLSEufCmaGame P d params I A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (coCdhWith P d params I hI A Qs Qro) : ℝ) :=
  succProbability_threshBLSEufCmaGame_le_coCdh P d params I hI A hA

/-- Positive non-vacuity witness on `primePairing` over `ZMod 11` (`Party = Fin 5`, `t = 2`,
authorized coalitions `S₁ = {0, 1, 2}` and `S₂ = {2, 3, 4}`, corrupt coalition `I = {0, 1}`):
exercises `verifySig_honest`, `aggregateSig_eq_of_verifySig`, `aggregateSig_eq_of_verifySig_two`
(directly with `primePairing.pair_right_generator_injective`), `threshBLSEufCmaGame_eq_single`,
and `succProbability_threshBLSEufCmaGame_le_coCdh` on a concrete `CallBounded 2 0` adversary that
issues both a corrupt partial-signing query (`0 ∈ I`, unlogged) and an honest partial-signing query
(`2 ∉ I`, logged). -/
example :
    ∃ (d : primePairing.G₀.Desc),
      letI : Fact (primePairing.G₀.order d).Prime := ⟨primePairing.G₀.prime_order d⟩
      ∃ (params : Shamir.Params (ZMod (primePairing.G₀.order d)) (Fin 5))
        (r : Shamir.Randomness params)
        (s : ZMod (primePairing.G₀.order d))
        (h : primePairing.G₀.Carrier d)
        (S₁ S₂ I : Finset (Fin 5))
        (hI : I.card ≤ params.threshold)
        (A : ThreshBLSForger primePairing d params I),
      primePairing.G₀.order d = 11 ∧
      (∀ i : Fin 5,
        verifySig (primePairing.pair d) (primePairing.G₁.generator d)
          (Shamir.Feldman.evalCommit
            (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s) (params.point i))
          h (Shamir.share params r s i • h)) ∧
      aggregateSig params S₁ (fun i : S₁ => Shamir.share params r s i.val • h) = s • h ∧
      aggregateSig params S₂ (fun i : S₂ => Shamir.share params r s i.val • h) = s • h ∧
      A.CallBounded 2 0 ∧
      (∀ [Fintype (primePairing.G₀.Carrier d)],
        threshBLSEufCmaGame primePairing d params I A =
          ROMSignature.eufCmaGame (primePairing.blsTypedROMScheme d)
            (threshToSingleBLSForger primePairing d params I hI A)) ∧
      (∀ [Fintype (primePairing.G₀.Carrier d)],
        (Game.succProbability (threshBLSEufCmaGame primePairing d params I A) : ℝ) ≤
          2.72 * ((2 : ℕ) + 1 : ℝ) *
            (Game.succProbability (coCdhWith primePairing d params I hI A 2 0) : ℝ)) := by
  let d := testDesc
  let params := testParams
  let r : Shamir.Randomness params := ![(3 : ZMod 11), (5 : ZMod 11)]
  let s : ZMod (primePairing.G₀.order d) := (7 : ZMod 11)
  let h : primePairing.G₀.Carrier d := (4 : ZMod 11)
  let S₁ : Finset (Fin 5) := {0, 1, 2}
  let S₂ : Finset (Fin 5) := {2, 3, 4}
  let I : Finset (Fin 5) := {0, 1}
  have hS₁ : Shamir.authorized params S₁ := by
    change 2 + 1 ≤ ({0, 1, 2} : Finset (Fin 5)).card; decide
  have hS₂ : Shamir.authorized params S₂ := by
    change 2 + 1 ≤ ({2, 3, 4} : Finset (Fin 5)).card; decide
  have hI : I.card ≤ params.threshold := by
    change ({0, 1} : Finset (Fin 5)).card ≤ 2; decide
  have hhonest : ∀ i : Fin 5,
      verifySig (primePairing.pair d) (primePairing.G₁.generator d)
        (Shamir.Feldman.evalCommit
          (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s) (params.point i))
        h (Shamir.share params r s i • h) :=
    fun i => verifySig_honest (primePairing.pair d) (primePairing.G₁.generator d) params r s i h
  have h1 := aggregateSig_eq_of_verifySig (primePairing.pair_right_generator_injective d) params
    (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s)
    (Shamir.Feldman.commit_zero ..) hS₁ h _ (fun i => hhonest i.val)
  have h12 := aggregateSig_eq_of_verifySig_two (primePairing.pair_right_generator_injective d)
    params (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s)
    hS₁ hS₂ h _ _ (fun i => hhonest i.val) (fun i => hhonest i.val)
  let S := ROMSignature.ForgerSpec (Fin 5 × List Bool) (List Bool)
    (primePairing.G₀.Carrier d) (primePairing.G₀.Carrier d)
  let A : ThreshBLSForger primePairing d params I :=
    { Coins := Unit
      coins := PMF.pure ()
      forge := fun _ _ _ => do
        let σ₀ ← OracleComp.query (spec := S) (.inl ((0 : Fin 5), [false]))
        let σ₂ ← OracleComp.query (spec := S) (.inl ((2 : Fin 5), [true]))
        return ([false], σ₀ + σ₂) }
  have hbd : A.CallBounded 2 0 := fun _ _ _ =>
    ⟨((IsCostBounded.query (spec := S) (.inl (0, [false]))).bind fun _ =>
        (IsCostBounded.query (spec := S) (.inl (2, [true]))).bind fun _ =>
          IsCostBounded.pure _ 0).mono (by simp [ROMSignature.signingCost]),
     ((IsCostBounded.query (spec := S) (.inl (0, [false]))).bind fun _ =>
        (IsCostBounded.query (spec := S) (.inl (2, [true]))).bind fun _ =>
          IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost])⟩
  exact ⟨d, params, r, s, h, S₁, S₂, I, hI, A, rfl, hhonest, h1, h12.symm.trans h1, hbd,
    threshBLSEufCmaGame_eq_single primePairing d params I hI A,
    coCdhWith_bound primePairing d params I hI A hbd⟩

/-- Logging boundary check on `threshBLSHandler`: querying corrupt party `0 ∈ {0, 1}` on `[false]`
leaves the signed log unchanged, while querying honest party `2 ∉ {0, 1}` on `[true]` records
`[true]`. -/
example (α : ZMod (primePairing.G₀.order testDesc)) (r : Shamir.Randomness testParams)
    (cache : List (List Bool × primePairing.G₀.Carrier testDesc)) (signed : List (List Bool))
    [Fintype (primePairing.G₀.Carrier testDesc)] :
    ((threshBLSHandler primePairing testDesc testParams ({0, 1} : Finset (Fin 5)) α r
        (.inl (0, [false]))).run (cache, signed)).map (fun res => res.2.2) = PMF.pure signed ∧
      ((threshBLSHandler primePairing testDesc testParams ({0, 1} : Finset (Fin 5)) α r
        (.inl (2, [true]))).run (cache, signed)).map (fun res => res.2.2) =
          PMF.pure ([true] :: signed) := by
  have h0 : (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) := by decide
  have h2 : (2 : Fin 5) ∉ ({0, 1} : Finset (Fin 5)) := by decide
  constructor <;>
    simp [threshBLSHandler, StateT.run, h0, h2, Bind.bind, Pure.pure, pmf_norm]

/-- Negative boundary witness: when `|I| = t + 1` (authorized coalition `{0, 1, 2}` for `t = 2`),
the adversary aggregates its own secret shares on an unqueried message `[]` with `0` partial-
signing queries and achieves `threshBLSEufCmaGame ... = PMF.pure true` (exercising
`aggregateSig_honest`). -/
example :
    ∃ (I : Finset (Fin 5)) (A : ThreshBLSForger primePairing testDesc testParams I),
      I.card = testParams.threshold + 1 ∧
      A.CallBounded 0 1 ∧
      ∀ [Fintype (primePairing.G₀.Carrier testDesc)],
        threshBLSEufCmaGame primePairing testDesc testParams I A = PMF.pure true := by
  let d := testDesc
  let params := testParams
  let I : Finset (Fin 5) := {0, 1, 2}
  have hIcard : I.card = params.threshold + 1 := by
    change ({0, 1, 2} : Finset (Fin 5)).card = 2 + 1; decide
  have hIauth : Shamir.authorized params I := hIcard.ge
  let S := ROMSignature.ForgerSpec (Fin 5 × List Bool) (List Bool)
    (primePairing.G₀.Carrier d) (primePairing.G₀.Carrier d)
  let A : ThreshBLSForger primePairing d params I :=
    { Coins := Unit
      coins := PMF.pure ()
      forge := fun _ corruptShares _ => do
        let h ← OracleComp.query (spec := S) (.inr [])
        return ([], aggregateSig params I fun i : I => corruptShares i • h) }
  have hbd : A.CallBounded 0 1 := fun _ _ _ =>
    ⟨((IsCostBounded.query (spec := S) (.inr [])).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by simp [ROMSignature.signingCost]),
     ((IsCostBounded.query (spec := S) (.inr [])).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost])⟩
  refine ⟨I, A, hIcard, hbd, ?_⟩
  intro _
  unfold threshBLSEufCmaGame
  simp only [A, PairingGroupFamily.blsTypedROMScheme, interp_norm, threshBLSHandler]
  dsimp only [StateT.run]
  simp only [Bind.bind, Pure.pure, Functor.map, pmf_norm,
    List.contains_nil, Bool.not_false, Bool.and_true]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hval, cache'⟩ hres => ?_).trans
    (PMF.bind_const _ _)
  have hhit := ROMSignature.run_oracle_of_lookup_eq_some
    ((@RandomOracle.mem_support_memoize_lookup (List Bool) (primePairing.G₀.Carrier d)
      instBEqOfDecidableEq _ _ ([] : List Bool) _ _ _ hres).1)
  change ((ROMSignature.oracle (primePairing.G₀.Carrier d) ([] : List Bool)).run cache').bind _ = _
  rw [hhit, PMF.pure_bind]
  congr 1
  simp only [decide_eq_true_eq]
  rw [aggregateSig_honest params r α hIauth hval, Shamir.Feldman.commit_zero,
    LinearMap.map_smul₂, map_smul]
