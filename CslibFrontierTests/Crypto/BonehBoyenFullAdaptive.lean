/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullAdaptive
public import CslibFrontierTests.Crypto.Pairing
import CslibFrontier.Crypto.Game.Forgery
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests and concrete nonvacuity witnesses for adaptive Full Boneh–Boyen reductions

Concrete algebraic and probabilistic tests for
`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSim` and
`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullAdaptive` over `primePairing` on `ZMod 11`:

1. **Algebraic simulation and extraction (`ZMod 11`, `d = 2`):** verifies that `simG₀`,
   `fullType1SimSig_setup`, `fullType2SimSig_setup`, `isSDHSolution_fullType1Extract`, and
   `isSDHSolution_fullType2Extract` produce valid signatures and exact `IsSDHSolution` witnesses on
   a concrete unilateral `SDHInput.setup` instance at the tight bound `S.card = d = 2`, together
   with `fullScheme_correct`.
2. **Concrete winning adaptive forgers on `primePairing` (`ZMod 11`):**
   - `winZeroQueryForger11` (`qₛ = 0, d = 0`): wins `fullEufCmaGame` and `fullType2Game` with
     probability `1`, giving `1 ≤ succProb(sdhGame ... (fullType2ToSDH ...))`.
   - `winType1Forger11` (`qₛ = 1, d = 1`): makes one adaptive signing query and produces a valid
     fresh Type-1 exponent-collision forgery with probability `1`, giving
     `9 / 10 ≤ succProb(sdhGame ... (fullType1ToSDH ...))`.
   - `winType2Forger11` (`qₛ = 1, d = 1`): makes one adaptive signing query and produces a valid
     fresh Type-2 forgery with probability `1`, giving
     `9 / 11 ≤ succProb(sdhGame ... (fullType2ToSDH ...))` and
     `79 / 110 ≤ succProb(T1) + succProb(T2)` via `succProbability_fullEufCmaGame_le_sdh`.
3. **Negative boundary witness:** `replayForger11` replays its signing-oracle answer and wins
   both `fullSufCmaGame` and `fullEufCmaGame` with probability `0`.
-/

public section

namespace CslibFrontierTests.Crypto.BonehBoyenFullAdaptive

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-- Prime descriptor `q = 11` for `primePairing`. -/
abbrev d11 : PrimeDesc := ⟨11, by decide⟩

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem bind_eq_one_of_support {α : Type*} (μ : PMF α) (f : α → Game)
    (h : ∀ x ∈ μ.support, f x true = 1) : (μ.bind f) true = 1 := by
  refine le_antisymm (PMF.coe_le_one _ true) ?_
  rw [show (1 : ℝ≥0∞) = (μ.bind fun _ => PMF.pure true) true by simp [PMF.pure_apply]]
  exact PMF.bind_apply_mono_on_support μ true fun x hx => by simp [h x hx, PMF.pure_apply]

private theorem bind_eq_zero_of_support {α : Type*} (μ : PMF α) (f : α → Game)
    (h : ∀ x ∈ μ.support, f x true = 0) : (μ.bind f) true = 0 := by
  refine le_antisymm ?_ zero_le
  rw [show (0 : ℝ≥0∞) = (μ.bind fun _ => PMF.pure false) true by simp [PMF.pure_apply]]
  exact PMF.bind_apply_mono_on_support μ true fun x hx => by simp [h x hx, PMF.pure_apply]

private theorem eval_runLog_pure {Q R α : Type} (a : α) (O : Q → ProbComp R) :
    ProbComp.eval ((pure a : ProbOracleComp (fun _ : Q => R) α).runLog O) = PMF.pure (a, []) := by
  simp only [ProbOracleComp.runLog, ProbOracleComp.runState, StateT.run, interp_norm]
  exact ProbComp.eval_pure (a, [])

private theorem eval_runLog_query_pure {Q R α : Type} (q : Q) (f : R → α) (O : Q → ProbComp R) :
    ProbComp.eval (((ProbOracleComp.query (spec := fun _ : Q => R) q) >>=
        fun r => pure (f r)).runLog O) =
      (ProbComp.eval (O q)).bind fun r => PMF.pure (f r, [(q, r)]) := by
  simp only [ProbOracleComp.runLog, ProbOracleComp.query, ProbOracleComp.runState, StateT.run,
    interp_norm]
  change ProbComp.eval (((fun r => (r, [(q, r)])) <$> O q) >>= fun p => pure (f p.1, p.2)) = _
  simp only [pmf_norm]

private theorem isQueryBounded_query_pure {Q R α : Type} (q : Q) (f : R → α) :
    ProbOracleComp.IsQueryBounded
      ((ProbOracleComp.query (spec := fun _ : Q => R) q) >>= fun r => pure (f r)) 1 := by
  simpa using (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Q => R) q).bind
    fun r => OracleComp.IsCostBounded.pure (f r) 0

private theorem succProb_eq_one_of_mass {G : Game} (h : G true = 1) :
    Game.succProbability G = 1 := by
  rw [Game.succProbability, h]
  simp

private theorem smul_g1_zmod11 (z : ZMod 11) :
    z • primePairing.G₁.generator d11 = z := by
  change z * (1 : ZMod 11) = z
  exact mul_one z

/-! ### Algebraic simulation and extraction witnesses over `ZMod 11` -/

/-- Concrete `ZMod 11` (`d = 2`, `α = 3`, `S = {1, 5}`, `μ = 2`) check of unilateral Type-1 and
Type-2 simulation identities, exact `IsSDHSolution` extraction at `S.card = d = 2`, and
`fullScheme_correct`. -/
theorem concrete_sim_and_extraction_zmod11 :
    let inp := SDHInput.setup primePairing d11 2 (3 : ZMod 11)
    let S : Finset (ZMod 11) := {1, 5}
    let μ : ZMod 11 := 2
    let x : ZMod 11 := 2
    let y : ZMod 11 := 4
    let g₀' := simG₀ inp S μ
    let g₁ := primePairing.G₁.generator d11
    (fullScheme primePairing d11).Correct ∧
    fullVerify (primePairing.pair d11) g₀' g₁ (x • g₁) inp.g1Tau 1
      ⟨((x + 1) * (1 : ZMod 11)⁻¹)⁻¹ • simSig inp S μ 1, (x + 1) * (1 : ZMod 11)⁻¹⟩ ∧
    fullVerify (primePairing.pair d11) g₀' g₁ inp.g1Tau (y • g₁) 2
      ⟨simSig inp S μ 1, (1 - 2) * y⁻¹⟩ ∧
    IsSDHSolution primePairing d11 3 (fullType1Extract inp 1 3 4 2) ∧
    IsSDHSolution primePairing d11 3
      (fullType2Extract inp S μ y 0 (fullSignVal g₀' 3 y 0 1)) := by
  have hS : ({1, 5} : Finset (ZMod 11)).card ≤ 2 := by decide
  have hnoRoot : ∀ m ∈ ({1, 5} : Finset (ZMod 11)), (3 : ZMod 11) + m ≠ 0 := by decide
  have h1 : (1 : ZMod 11) ∈ ({1, 5} : Finset (ZMod 11)) := by decide
  refine ⟨fullScheme_correct primePairing d11, ?_, ?_, ?_, ?_⟩
  · have hsig := fullType1SimSig_setup (P := primePairing) (desc := d11) (d := 2)
      (3 : ZMod 11) (2 : ZMod 11) hS (2 : ZMod 11) (w := 1) (m := 1) h1 (by decide) (by decide)
    dsimp only at hsig ⊢
    rw [hsig]
    exact fullVerify_fullSignVal _ _ _ (by simp only [inv_one, mul_one]; decide)
  · have hsig := fullType2SimSig_setup (P := primePairing) (desc := d11) (d := 2)
      (3 : ZMod 11) (y := 4) (by decide) hS (2 : ZMod 11) (w := 1) (m := 2) h1 (by decide)
    dsimp only at hsig ⊢
    rw [hsig]
    exact fullVerify_fullSignVal _ _ _ (by
      rw [mul_left_comm, mul_inv_cancel₀ (by decide : (4 : ZMod 11) ≠ 0), mul_one]
      decide)
  · exact (isSDHSolution_fullType1Extract (P := primePairing) (desc := d11) (d := 2) (3 : ZMod 11)
      (mᵢ := 1) (rᵢ := 3) (mStar := 4) (rStar := 2) (by decide) (by decide)).2
  · refine isSDHSolution_fullType2Extract (P := primePairing) (desc := d11) (d := 2)
      (3 : ZMod 11) (4 : ZMod 11) hS hnoRoot (by decide) (by decide) ?_
    exact fullVerify_fullSignVal _ _ _ (by decide)

/-! ### Concrete winning adaptive forgers and negative boundary on `primePairing` (`ZMod 11`) -/

/-- Zero-query forger on `primePairing` / `d11`: reads `(x, y) = (pk.u, pk.v)` directly from `pk`
(since `g₁ = 1` in `ZMod 11`) and outputs a valid signature on `m* = 1 - x` with salt `0`. -/
noncomputable def winZeroQueryForger11 :
    Signature.Forger (FullPublicKey primePairing d11) (ZMod 11) (FullSig (ZMod 11) 11) :=
  fun pk =>
    let x : ZMod 11 := pk.u
    let y : ZMod 11 := pk.v
    pure (1 - x, fullSignVal pk.g₀' x y (1 - x) 0)

/-- One-query adaptive Type-1 forger on `primePairing` / `d11`: queries `m₁ = 1 - x`, receives
`s₁`, and outputs the fresh colliding pair `(m₁ + y, ⟨s₁.sig, s₁.salt - 1⟩)`. -/
noncomputable def winType1Forger11 :
    Signature.Forger (FullPublicKey primePairing d11) (ZMod 11) (FullSig (ZMod 11) 11) :=
  fun pk => do
    let x : ZMod 11 := pk.u
    let y : ZMod 11 := pk.v
    let s₁ ← ProbOracleComp.query (1 - x)
    pure (1 - x + y, ⟨s₁.sig, s₁.salt - 1⟩)

/-- One-query adaptive Type-2 forger on `primePairing` / `d11`: queries `m₁ = 1 - x`, picks a
nonzero shift `δ ∈ {1, 2}` avoiding `1 + δ + y * s₁.salt = 0`, and forges on `m₁ + δ`. -/
noncomputable def winType2Forger11 :
    Signature.Forger (FullPublicKey primePairing d11) (ZMod 11) (FullSig (ZMod 11) 11) :=
  fun pk => do
    let x : ZMod 11 := pk.u
    let y : ZMod 11 := pk.v
    let s₁ ← ProbOracleComp.query (1 - x)
    let δ : ZMod 11 := if 1 + (1 + y * s₁.salt) = 0 then 2 else 1
    pure (1 - x + δ, fullSignVal pk.g₀' x y (1 - x + δ) s₁.salt)

/-- Negative boundary witness: replays the single queried pair `(0, s₁)`. -/
noncomputable def replayForger11 :
    Signature.Forger (FullPublicKey primePairing d11) (ZMod 11) (FullSig (ZMod 11) 11) :=
  fun _ => do
    let s₁ ← ProbOracleComp.query (0 : ZMod 11)
    pure (0, s₁)

private theorem winZeroQuery_valid (γ : (ZMod 11)ˣ) (x : ZMod 11) (y : (ZMod 11)ˣ) :
    let g₀' := (γ : ZMod 11) • primePairing.G₀.generator d11
    let g₁ := primePairing.G₁.generator d11
    fullVerify (primePairing.pair d11) g₀' g₁ x (y : ZMod 11)
      (1 - x) (fullSignVal g₀' x (y : ZMod 11) (1 - x) 0) := by
  simpa [smul_g1_zmod11] using fullVerify_fullSignVal (primePairing.pair d11)
    ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11)
    (x := x) (y := (y : ZMod 11)) (m := 1 - x) (r := 0) (by simp)

/-- `winZeroQueryForger11` wins `fullType2Game` and `fullEufCmaGame` with exact probability `1`,
inducing an exact `1 ≤ succProb(sdhGame ... (fullType2ToSDH ...))` witness at `qₛ = 0, d = 0`. -/
theorem winZeroQueryForger11_sdh_lower_bound :
    Game.succProbability (fullEufCmaGame primePairing d11 winZeroQueryForger11) = 1 ∧
    (1 : ℝ≥0) ≤ Game.succProbability
      (sdhGame primePairing d11 0 (fullType2ToSDH primePairing d11 0 0 winZeroQueryForger11)) := by
  have ht2 : Game.succProbability (fullType2Game primePairing d11 winZeroQueryForger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    unfold fullType2Game winZeroQueryForger11
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), eval_runLog_pure, PMF.pure_bind]
    simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
    exact ite_eq_left_iff.mpr fun h =>
      (h (Or.inr ⟨winZeroQuery_valid γ x y, by simp⟩)).elim
  have heuf : Game.succProbability (fullEufCmaGame primePairing d11 winZeroQueryForger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    let _ : Inhabited (FullSig (ZMod 11) 11) := ⟨⟨0, 0⟩⟩
    unfold fullEufCmaGame
    dsimp only
    rw [eval_forgeExperiment_eq]
    simp only [fullScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map]
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only [winZeroQueryForger11]
    unfold Signer.ofSign
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), ProbOracleComp.runLogWith_some,
      eval_runLog_pure, PMF.pure_bind]
    simp only [Function.comp_apply, freshMessage, PMF.pure_apply, eq_comm (a := true),
      Bool.and_eq_true, decide_eq_true_eq, List.map_nil, List.not_mem_nil, not_false_eq_true,
      and_true]
    exact ite_eq_left_iff.mpr fun h => (h (winZeroQuery_valid γ x y)).elim
  have hsdh := succProbability_fullType2Game_le_sdh primePairing d11 (d := 0) (qₛ := 0) (by omega)
    (A := winZeroQueryForger11) fun _ => OracleComp.IsCostBounded.pure _ 0
  rw [ht2] at hsdh
  exact ⟨heuf, by simpa using hsdh⟩

/-- `winType1Forger11` wins `fullType1Game` with exact probability `1`, giving a strictly positive
concrete lower bound `9 / 10 ≤ succProb(sdhGame ... (fullType1ToSDH ...))` at `qₛ = 1, d = 1`. -/
theorem winType1Forger11_sdh_lower_bound :
    Game.succProbability (fullType1Game primePairing d11 winType1Forger11) = 1 ∧
    (9 / 10 : ℝ≥0) ≤ Game.succProbability
      (sdhGame primePairing d11 1 (fullType1ToSDH primePairing d11 1 1 winType1Forger11)) := by
  have ht1 : Game.succProbability (fullType1Game primePairing d11 winType1Forger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    unfold fullType1Game winType1Forger11
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), eval_runLog_query_pure, PMF.bind_bind]
    refine bind_eq_one_of_support _ _ fun s₁ hs₁ => ?_
    obtain ⟨hsalt, hsig⟩ := (mem_support_fullSignProb_iff _ y.ne_zero s₁).mp hs₁
    simp only [PMF.pure_bind, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
    have hden : x + (1 - x + (y : ZMod 11)) + (y : ZMod 11) * (s₁.salt - 1) =
        x + (1 - x) + (y : ZMod 11) * s₁.salt := by ring
    have hsEq : (⟨s₁.sig, s₁.salt - 1⟩ : FullSig (primePairing.G₀.Carrier d11) 11) =
        fullSignVal ((γ : ZMod 11) • primePairing.G₀.generator d11) x (y : ZMod 11)
          (1 - x + (y : ZMod 11)) (s₁.salt - 1) := by
      unfold fullSignVal
      congr 1
      rw [show s₁.sig = (fullSignVal ((γ : ZMod 11) • primePairing.G₀.generator d11) x
          (y : ZMod 11) (1 - x) s₁.salt).sig from congrArg FullSig.sig hsig]
      simp only [fullSignVal, hden]
    have hv : fullVerify (primePairing.pair d11)
        ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11)
        x (y : ZMod 11) (1 - x + (y : ZMod 11)) ⟨s₁.sig, s₁.salt - 1⟩ := by
      rw [hsEq]
      simpa [smul_g1_zmod11] using fullVerify_fullSignVal (primePairing.pair d11)
        ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11)
        (x := x) (y := (y : ZMod 11)) (m := 1 - x + (y : ZMod 11)) (r := s₁.salt - 1)
        (by rwa [hden])
    have hcond : (∀ p ∈ [(1 - x, s₁)], x + p.1 ≠ 0) ∧
        fullVerify (primePairing.pair d11)
          ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11)
          x (y : ZMod 11) (1 - x + (y : ZMod 11)) ⟨s₁.sig, s₁.salt - 1⟩ ∧
        (1 - x + (y : ZMod 11), ⟨s₁.sig, s₁.salt - 1⟩) ∉ [(1 - x, s₁)] ∧
        ∃ p ∈ [(1 - x, s₁)],
          1 - x + (y : ZMod 11) + (y : ZMod 11) * (s₁.salt - 1) =
            p.1 + (y : ZMod 11) * p.2.salt :=
      ⟨by simp, hv,
        fun hm => y.ne_zero (by simpa using congrArg Prod.fst (List.mem_singleton.mp hm)),
        ⟨(1 - x, s₁), List.mem_singleton_self _, by ring⟩⟩
    exact ite_eq_left_iff.mpr fun h => (h hcond).elim
  have hsdh := succProbability_fullType1Game_le_sdh primePairing d11 (d := 1) (qₛ := 1) (by omega)
    (A := winType1Forger11) fun _ => isQueryBounded_query_pure _ _
  rw [ht1] at hsdh
  refine ⟨ht1, ?_⟩
  have h10 : ((primePairing.G₀.order d11 - 1 : ℕ) : ℝ≥0) = 10 := by norm_num
  rw [h10, Nat.cast_one] at hsdh
  exact le_of_add_le_add_right (a := (1 : ℝ≥0) / 10)
    ((by norm_num : (9 / 10 : ℝ≥0) + 1 / 10 = 1).trans_le hsdh)

private theorem winType2_step (γ : (ZMod 11)ˣ) (x : ZMod 11) (y : (ZMod 11)ˣ)
    (s₁ : FullSig (primePairing.G₀.Carrier d11) 11) :
    let δ : ZMod 11 := if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then 2 else 1
    let g₀' := (γ : ZMod 11) • primePairing.G₀.generator d11
    let g₁ := primePairing.G₁.generator d11
    δ ≠ 0 ∧ fullVerify (primePairing.pair d11) g₀' g₁ x (y : ZMod 11)
      (1 - x + δ) (fullSignVal g₀' x (y : ZMod 11) (1 - x + δ) s₁.salt) := by
  dsimp only
  have hne : (if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then (2 : ZMod 11) else 1) ≠ 0 ∧
      x + (1 - x + if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then 2 else 1) +
        (y : ZMod 11) * s₁.salt ≠ 0 := by
    split_ifs with h0
    · refine ⟨by decide, ?_⟩
      have h1 : x + (1 - x + 2) + (y : ZMod 11) * s₁.salt =
          1 + (1 + (1 + (y : ZMod 11) * s₁.salt)) := by ring
      rw [h1, h0, add_zero]
      decide
    · refine ⟨by decide, ?_⟩
      have h1 : x + (1 - x + 1) + (y : ZMod 11) * s₁.salt =
          1 + (1 + (y : ZMod 11) * s₁.salt) := by ring
      rwa [h1]
  refine ⟨hne.1, ?_⟩
  simpa [smul_g1_zmod11] using fullVerify_fullSignVal (primePairing.pair d11)
    ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11) hne.2

/-- `winType2Forger11` wins `fullType2Game` and `fullEufCmaGame` with exact probability `1`, giving
concrete lower bounds `9 / 11 ≤ succProb(sdhGame ... (fullType2ToSDH ...))` and
`79 / 110 ≤ succProb(T1) + succProb(T2)` at `qₛ = 1, d = 1`. -/
theorem winType2Forger11_sdh_lower_bound :
    Game.succProbability (fullType2Game primePairing d11 winType2Forger11) = 1 ∧
    Game.succProbability (fullEufCmaGame primePairing d11 winType2Forger11) = 1 ∧
    (9 / 11 : ℝ≥0) ≤ Game.succProbability
      (sdhGame primePairing d11 1 (fullType2ToSDH primePairing d11 1 1 winType2Forger11)) ∧
    (79 / 110 : ℝ≥0) ≤
      Game.succProbability
        (sdhGame primePairing d11 1 (fullType1ToSDH primePairing d11 1 1 winType2Forger11)) +
      Game.succProbability
        (sdhGame primePairing d11 1 (fullType2ToSDH primePairing d11 1 1 winType2Forger11)) := by
  have ht2 : Game.succProbability (fullType2Game primePairing d11 winType2Forger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    unfold fullType2Game winType2Forger11
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), eval_runLog_query_pure, PMF.bind_bind]
    refine bind_eq_one_of_support _ _ fun s₁ _ => ?_
    obtain ⟨hδ0, hv⟩ := winType2_step γ x y s₁
    simp only [PMF.pure_bind, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
    have hfresh : ∀ p ∈ [(1 - x, s₁)],
        1 - x + (if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then 2 else 1) +
          (y : ZMod 11) * s₁.salt ≠ p.1 + (y : ZMod 11) * p.2.salt := by
      intro p hp heq
      obtain rfl := List.mem_singleton.mp hp
      exact hδ0 (by linear_combination heq)
    exact ite_eq_left_iff.mpr fun h => (h (Or.inr ⟨hv, hfresh⟩)).elim
  have heuf : Game.succProbability (fullEufCmaGame primePairing d11 winType2Forger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    let _ : Inhabited (FullSig (ZMod 11) 11) := ⟨⟨0, 0⟩⟩
    unfold fullEufCmaGame
    dsimp only
    rw [eval_forgeExperiment_eq]
    simp only [fullScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map]
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only [winType2Forger11]
    unfold Signer.ofSign
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), ProbOracleComp.runLogWith_some,
      eval_runLog_query_pure, PMF.bind_bind]
    refine bind_eq_one_of_support _ _ fun s₁ _ => ?_
    obtain ⟨hδ0, hv⟩ := winType2_step γ x y s₁
    simp only [PMF.pure_bind, Function.comp_apply, freshMessage, PMF.pure_apply,
      eq_comm (a := true), Bool.and_eq_true, decide_eq_true_eq]
    have hfresh : 1 - x +
        (if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then 2 else 1) ∉ [(1 - x, s₁)].map Prod.fst :=
      by simpa using hδ0
    exact ite_eq_left_iff.mpr fun h => (h ⟨hv, hfresh⟩).elim
  have hsdh2 := succProbability_fullType2Game_le_sdh primePairing d11 (d := 1) (qₛ := 1) (by omega)
    (A := winType2Forger11) fun _ => isQueryBounded_query_pure _ _
  have hsdhAll := succProbability_fullEufCmaGame_le_sdh primePairing d11 (d := 1) (qₛ := 1)
    (by omega) (A := winType2Forger11) fun _ => isQueryBounded_query_pure _ _
  rw [ht2] at hsdh2
  rw [heuf] at hsdhAll
  have h11 : (primePairing.G₀.order d11 : ℝ≥0) = 11 := by norm_num
  have h10 : ((primePairing.G₀.order d11 - 1 : ℕ) : ℝ≥0) = 10 := by norm_num
  rw [h11] at hsdh2 hsdhAll
  rw [h10] at hsdhAll
  refine ⟨ht2, heuf, ?_, ?_⟩
  · exact le_of_add_le_add_right (a := (2 : ℝ≥0) / 11)
      ((by norm_num : (9 / 11 : ℝ≥0) + 2 / 11 = 1).trans_le (by simpa using hsdh2))
  · exact le_of_add_le_add_right (a := (1 : ℝ≥0) / 10 + 2 / 11)
      ((by norm_num : (79 / 110 : ℝ≥0) + (1 / 10 + 2 / 11) = 1).trans_le
        (by simpa [add_assoc] using hsdhAll))

/-- Negative boundary: `replayForger11` is rejected with probability `1` by both `fullSufCmaGame`
and `fullEufCmaGame`. -/
theorem replayForger11_succProb_zero :
    Game.succProbability (fullSufCmaGame primePairing d11 replayForger11) = 0 ∧
    Game.succProbability (fullEufCmaGame primePairing d11 replayForger11) = 0 := by
  have hsuf : Game.succProbability (fullSufCmaGame primePairing d11 replayForger11) = 0 := by
    rw [Game.succProbability]
    suffices h : fullSufCmaGame primePairing d11 replayForger11 true = 0 by simp [h]
    let _ : Inhabited (FullSig (ZMod 11) 11) := ⟨⟨0, 0⟩⟩
    unfold fullSufCmaGame
    dsimp only
    rw [eval_forgeExperiment_eq]
    simp only [fullScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map]
    refine bind_eq_zero_of_support _ _ fun γ _ => bind_eq_zero_of_support _ _ fun x _ =>
      bind_eq_zero_of_support _ _ fun y _ => ?_
    dsimp only [replayForger11]
    unfold Signer.ofSign
    rw [ProbOracleComp.runLogWith_some, eval_runLog_query_pure, PMF.bind_bind]
    refine bind_eq_zero_of_support _ _ fun s₁ _ => ?_
    simp [freshPair, PMF.pure_apply]
  have heuf : ∀ (P : PairingGroupFamily) (desc : P.G₀.Desc)
      (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
        (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))),
      Game.succProbability (fullEufCmaGame P desc A) ≤
        Game.succProbability (fullSufCmaGame P desc A) := fun P desc A => by
    let _ : Inhabited (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) := ⟨⟨0, 0⟩⟩
    exact (fullScheme P desc).succProbability_eufCmaExperiment_le A
  exact ⟨hsuf, le_antisymm ((heuf primePairing d11 replayForger11).trans hsuf.le) zero_le⟩

end CslibFrontierTests.Crypto.BonehBoyenFullAdaptive
