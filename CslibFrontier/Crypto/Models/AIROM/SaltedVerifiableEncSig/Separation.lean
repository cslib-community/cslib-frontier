/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Defs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Bounds
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted vs. Salted Separation and Closed Witnesses for Salted VES

Provides:
* A zero-RO-query preprocessing forger breaking unsalted (`Salt = Unit`) BGLS VES with exact
  probability `1` whenever the entire `pkS -> H((), (pkS, m0))` table fits in `S` advice bits.
* A concrete `ZMod 11` separation witness (`= 1` unsalted vs `< 1 / 4` salted at `S = 39`, `T = 0`,
  `Salt = BitString 48`).
* Negative witnesses for `vesOpacityGame`, `vesUnforgeCDHGame`, and `vesOpacityBDHGame` on `ZMod 3`
  (complementing `succProbability_unsaltedVesForgeAdversary_eq_one` for `vesUnforgeGame`).
* Closed `T = 1` concrete `ZMod 17` non-vacuity witnesses for `vesUnforgeGame` and `vesOpacityGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEncSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Zero-RO-Query Preprocessing Forger -/

section UnsaltedAttack

/-- Zero-RO-query preprocessing forger for unsalted (`Salt = Unit`) VES: compresses the full map
`pkS -> H ((), (pkS, m0))` into `S` advice bits, recovers `skS` from `pkS` (unbounded online
algorithm), and outputs `((), skS * H ((), (pkS, m0)), 0)`. -/
public noncomputable def unsaltedVesForgeAdversary {F G₀ G₁ M : Type}
    [Field F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁] {S : ℕ}
    (g₁ : G₁) (m₀ : M)
    (hfit : Fintype.card (G₁ → G₀) ≤ Fintype.card (BitString S)) :
    VesUnforgeAdversary G₀ G₁ Unit M S where
  preprocess H :=
    let e := Fintype.equivFin (G₁ → G₀)
    let f := Fintype.equivFin (BitString S)
    f.symm ⟨(e fun pk => H ((), (pk, m₀))).val,
      lt_of_lt_of_le (e fun pk => H ((), (pk, m₀))).isLt hfit⟩
  online σ input :=
    let ⟨pkS, _, _⟩ := input
    let e := Fintype.equivFin (G₁ → G₀)
    let f := Fintype.equivFin (BitString S)
    let idx := f σ
    let tbl : G₁ → G₀ := if h : idx.val < Fintype.card (G₁ → G₀) then e.symm ⟨idx.val, h⟩
      else fun _ => 0
    let skS : F := open scoped Classical in
      if h : ∃ k : F, k • g₁ = pkS then Classical.choose h else 0
    pure (m₀, ⟨(), skS • tbl pkS, 0⟩)

/-- `unsaltedVesForgeAdversary` makes zero oracle queries. -/
public theorem isQueryBounded_unsaltedVesForgeAdversary {F G₀ G₁ M : Type}
    [Field F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁] {S : ℕ}
    (g₁ : G₁) (m₀ : M) (hfit : Fintype.card (G₁ → G₀) ≤ Fintype.card (BitString S)) :
    (unsaltedVesForgeAdversary (F := F) g₁ m₀ hfit).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedVesForgeAdversary` wins unsalted (`Salt = Unit`) `vesUnforgeGame` with exact
probability `1`. -/
public theorem succProbability_unsaltedVesForgeAdversary_eq_one {F G₀ G₁ Gₜ M : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hg₁ : Function.Injective fun k : F => k • g₁) (m₀ : M)
    (hfit : Fintype.card (G₁ → G₀) ≤ Fintype.card (BitString S)) :
    Game.succProbability (vesUnforgeGame pair g₀ g₁
      (unsaltedVesForgeAdversary (F := F) g₁ m₀ hfit)) = 1 := by
  apply NNReal.coe_injective
  rw [NNReal.coe_one, Game.coe_succProbability, vesUnforgeGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  have hrun (H : Unit × (G₁ × M) → G₀) :
      Pr[(vesUnforgeExp pair g₀ g₁
        ((unsaltedVesForgeAdversary (F := F) g₁ m₀ hfit).online
          ((unsaltedVesForgeAdversary (F := F) g₁ m₀ hfit).preprocess H))).run
            fun q => pure (H q)] = 1 := by
    have htbl : ∀ pk : G₁,
        (let e := Fintype.equivFin (G₁ → G₀)
         let f := Fintype.equivFin (BitString S)
         let σ := f.symm ⟨(e fun pk => H ((), (pk, m₀))).val,
           lt_of_lt_of_le (e fun pk => H ((), (pk, m₀))).isLt hfit⟩
         let idx := f σ
         if h : idx.val < Fintype.card (G₁ → G₀) then e.symm ⟨idx.val, h⟩ else fun _ => 0) pk =
          H ((), (pk, m₀)) := by
      intro pk
      dsimp only
      simp only [Equiv.apply_symm_apply, Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    have hsk (skS : Fˣ) :
        (open scoped Classical in
          if h : ∃ k : F, k • g₁ = (skS : F) • g₁ then Classical.choose h else 0) = (skS : F) := by
      have hex : ∃ k : F, k • g₁ = (skS : F) • g₁ := ⟨skS, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact hg₁ (Classical.choose_spec hex)
    have hver (skS skA : Fˣ) :
        vesVerify pair g₁ ((skS : F) • g₁) ((skA : F) • g₁) () (H ((), ((skS : F) • g₁, m₀)))
          ⟨(), (skS : F) • H ((), ((skS : F) • g₁, m₀)), 0⟩ := by
      refine ⟨rfl, ?_⟩
      simp [map_smul]
    simp only [vesUnforgeExp, unsaltedVesForgeAdversary, run_bind, run_sample, run_pure, run_query,
      pure_bind, htbl, hsk, decide_eq_true (hver _ _), ProbComp.probability_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_apply_self, ENNReal.toReal_one,
      mul_one, Probability.PMF.sum_toReal]
  simp_rw [hrun, mul_one, Probability.PMF.sum_toReal]

end UnsaltedAttack

/-! ### Concrete Separation and Witnesses -/

section Concrete

private theorem zmodMul_injective (q : ℕ) :
    Function.Injective fun σ : ZMod q => LinearMap.mul (ZMod q) (ZMod q) σ (1 : ZMod q) := by
  intro a b h
  simpa using h

/-- Concrete unsalted vs. salted `AI-ROM` separation on `ZMod 11`: with `S = 39` advice bits and
`T = 0` online RO queries, the unsalted scheme (`Salt = Unit`) is broken with exact probability
`1`, while the salted scheme (`Salt = BitString 48`) has unforgeability `< 1 / 4`. -/
public theorem salted_vs_unsalted_ves_separation :
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    (∃ A : VesUnforgeAdversary (ZMod 11) (ZMod 11) Unit Unit 39,
      A.IsQueryBounded 0 ∧
      Game.succProbability
        (vesUnforgeGame (LinearMap.mul (ZMod 11) (ZMod 11)) 1 1 A) = 1) ∧
    (∀ A : VesUnforgeAdversary (ZMod 11) (ZMod 11) (BitString 48) Unit 39,
      A.IsQueryBounded 0 →
      (Game.succProbability
        (vesUnforgeGame (LinearMap.mul (ZMod 11) (ZMod 11)) 1 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hfit : Fintype.card (ZMod 11 → ZMod 11) ≤ Fintype.card (BitString 39) := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card]
    norm_num
  refine ⟨⟨unsaltedVesForgeAdversary (F := ZMod 11) (1 : ZMod 11) () hfit,
      isQueryBounded_unsaltedVesForgeAdversary (F := ZMod 11) _ _ _,
      succProbability_unsaltedVesForgeAdversary_eq_one (LinearMap.mul (ZMod 11) (ZMod 11)) 1 1
        (fun a b h => by simpa using h) () hfit⟩,
    fun A hA => ?_⟩
  have h := airom_vesUnforge_zero_two_le (P := 44) (slack := 5)
    (LinearMap.mul (ZMod 11) (ZMod 11)) 1 1 (zmodMul_injective 11) A hA (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 48) = 2 ^ 48 := by simp [BitString]
  have hZ : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hpow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hZ, hpow] at h
  norm_num at h ⊢
  linarith

/-- Negative witness: `vesOpacityGame` on `ZMod 3` (`S = 0, T = 0`) is non-vacuously winnable by
the dummy zero-output adversary (wins whenever `H = 0`, giving strictly positive probability). -/
public theorem vesOpacityGame_negative_witness :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ A : VesOpacityAdversary (ZMod 3) (ZMod 3) Unit Unit 0,
      A.IsQueryBounded 0 ∧
      0 < (Game.succProbability
        (vesOpacityGame (LinearMap.mul (ZMod 3) (ZMod 3)) 1 1 A) : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let A : VesOpacityAdversary (ZMod 3) (ZMod 3) Unit Unit 0 :=
    { preprocess := fun _ => Fin.elim0
      online := fun _ _ => pure 0 }
  refine ⟨A, AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0, ?_⟩
  rw [Game.coe_succProbability, vesOpacityGame, airomGame, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ⟨fun _ => 0, Finset.mem_univ _, mul_pos ?_ ?_⟩
  · simp [uniformOracle]
  · simp only [vesOpacityExp, A, run_bind, run_sample, run_query, run_pure, pure_bind,
      vesVerifySig, map_zero, LinearMap.zero_apply, decide_true, ProbComp.probability_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_apply_self, ENNReal.toReal_one,
      mul_one, Probability.PMF.sum_toReal]
    norm_num

/-- Negative witness: `vesUnforgeCDHGame` on `ZMod 3` at `T = 1` is non-vacuously winnable by a
constant-output adversary (wins whenever `y = 0`, giving strictly positive probability). -/
public theorem vesUnforgeCDHGame_negative_witness :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (O : BitFixingOracle (Unit × (ZMod 3 × Unit)) (ZMod 3) 0)
      (B : VesUnforgeOnline (ZMod 3) (ZMod 3) Unit Unit),
      (∀ c, (B c).IsQueryBounded 1) ∧
      0 < (Game.succProbability (vesUnforgeCDHGame (F := ZMod 3) (1 : ZMod 3) 1 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let O : BitFixingOracle (Unit × (ZMod 3 × Unit)) (ZMod 3) 0 := ⟨∅, le_rfl, fun _ => 0⟩
  let B : VesUnforgeOnline (ZMod 3) (ZMod 3) Unit Unit := fun ⟨pkS, _, _⟩ =>
    ProbOracleComp.query ((), (pkS, ())) >>= fun _ => pure ((), ⟨(), 0, 0⟩)
  refine ⟨O, B, fun _ => (IsQueryBounded.query _).bind (m := 0) (fun _ => .pure _ 0), ?_⟩
  have hbind_eq : ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool),
      Pr[(PMF.uniformOfFintype α).bind f] = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, Pr[f x] :=
    fun f => by
      rw [Probability.PMF.bind_apply_toReal,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  rw [Game.coe_succProbability]
  unfold vesUnforgeCDHGame
  dsimp only [Bind.bind, Pure.pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  simp_rw [hbind_eq, Probability.PMF.bind_apply_toReal]
  refine mul_pos (by positivity) (Finset.sum_pos (fun skS _ =>
    mul_pos (by positivity) (Finset.sum_pos (fun skA _ =>
      mul_pos (by positivity) (Finset.sum_pos (fun () _ =>
        mul_pos (by positivity) (Finset.sum_pos' (fun _ _ => by positivity)
          ⟨0, Finset.mem_univ _, ?_⟩))
        Finset.univ_nonempty)) Finset.univ_nonempty)) Finset.univ_nonempty)
  refine mul_pos (by positivity) (Finset.sum_pos' (fun _ _ => by positivity)
    ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩)
  refine Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ⟨fun _ => 0, Finset.mem_univ _, mul_pos ?_ ?_⟩
  · simp [O, BitFixingOracle.toPMF_empty_eq_uniformOracle, uniformOracle]
  · simp only [B, runState_bind, runState_query, runState_pure, StateT.run_bind, StateT.run_pure,
      vesAdjudicate]
    dsimp only [vesPlantOracle, StateT.run]
    simp [ProbComp.eval_pure]

/-- Negative witness: `vesOpacityBDHGame` on `ZMod 3` is non-vacuously winnable by the dummy
zero-output adversary (wins whenever `y = 0`, giving strictly positive probability). -/
public theorem vesOpacityBDHGame_negative_witness :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (O : BitFixingOracle (Unit × (ZMod 3 × Unit)) (ZMod 3) 0)
      (B : VesOpacityOnline (ZMod 3) (ZMod 3) Unit Unit),
      (∀ c, (B c).IsQueryBounded 0) ∧
      0 < (Game.succProbability (vesOpacityBDHGame (F := ZMod 3) (1 : ZMod 3) 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let O : BitFixingOracle (Unit × (ZMod 3 × Unit)) (ZMod 3) 0 := ⟨∅, le_rfl, fun _ => 0⟩
  let B : VesOpacityOnline (ZMod 3) (ZMod 3) Unit Unit := fun _ => pure 0
  refine ⟨O, B, fun _ => .pure _ 0, ?_⟩
  have hbind_eq : ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool),
      Pr[(PMF.uniformOfFintype α).bind f] = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, Pr[f x] :=
    fun f => by
      rw [Probability.PMF.bind_apply_toReal,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  rw [Game.coe_succProbability]
  unfold vesOpacityBDHGame
  dsimp only [Bind.bind, Pure.pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  simp_rw [hbind_eq, Probability.PMF.bind_apply_toReal]
  simp only [B, run_pure, ProbComp.eval_pure]
  refine mul_pos (by positivity) (Finset.sum_pos (fun _ _ =>
    mul_pos (by positivity) (Finset.sum_pos (fun _ _ =>
      mul_pos (by positivity) (Finset.sum_pos (fun _ _ =>
        mul_pos (by positivity) (Finset.sum_pos (fun _ _ =>
          mul_pos (by positivity) (Finset.sum_pos (fun _ _ =>
            mul_pos (by positivity) (Finset.sum_pos' (fun _ _ => by positivity)
              ⟨0, Finset.mem_univ _, by
                have h0 : ∑ a : ZMod 3, ((PMF.pure (0 : ZMod 3)) a).toReal *
                    Pr[PMF.pure (decide (a = 0))] = 1 := by
                  rw [Finset.sum_eq_single (0 : ZMod 3)]
                  · simp
                  · intro b _ hb
                    simp [PMF.pure_apply, hb]
                  · intro h
                    exact absurd (Finset.mem_univ _) h
                simp only [smul_zero, h0, mul_one, Probability.PMF.sum_toReal]
                norm_num⟩))
            Finset.univ_nonempty))
          Finset.univ_nonempty)) Finset.univ_nonempty)) Finset.univ_nonempty))
    Finset.univ_nonempty)

/-- Closed `T = 1` concrete non-vacuity witness for `airom_vesUnforge_pure_le_of_cdh_le` and
`airom_vesOpacity_pure_le_of_bdh_le` on `ZMod 17` (`S = 0`). -/
public theorem ves_t1_concrete_witness :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    ∃ (AU : VesUnforgeAdversary (ZMod 17) (ZMod 17) (BitString 8) Unit 0)
      (AO : VesOpacityAdversary (ZMod 17) (ZMod 17) (BitString 8) Unit 0),
      AU.IsQueryBounded 1 ∧ AO.IsQueryBounded 1 ∧
      (Game.succProbability
        (vesUnforgeGame (LinearMap.mul (ZMod 17) (ZMod 17)) 1 1 AU) : ℝ) ≤ 1 / 17 + 1 ∧
      (Game.succProbability
        (vesOpacityGame (LinearMap.mul (ZMod 17) (ZMod 17)) 1 1 AO) : ℝ) ≤ 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let AU : VesUnforgeAdversary (ZMod 17) (ZMod 17) (BitString 8) Unit 0 :=
    { preprocess := fun _ => Fin.elim0
      online := fun _ ⟨pkS, _, a⟩ =>
        ProbOracleComp.query (a, (pkS, ())) >>= fun _ => pure ((), ⟨a, 0, 0⟩) }
  let AO : VesOpacityAdversary (ZMod 17) (ZMod 17) (BitString 8) Unit 0 :=
    { preprocess := fun _ => Fin.elim0
      online := fun _ ⟨pkS, _, a, _, _⟩ =>
        ProbOracleComp.query (a, (pkS, ())) >>= fun _ => pure 0 }
  have hAU : AU.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ ⟨pkS, _, a⟩ =>
      (IsQueryBounded.query (a, (pkS, ()))).bind (m := 0) (fun _ => .pure _ 0)
  have hAO : AO.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ ⟨pkS, _, a, _, _⟩ =>
      (IsQueryBounded.query (a, (pkS, ()))).bind (m := 0) (fun _ => .pure _ 0)
  refine ⟨AU, AO, hAU, hAO, ?_, ?_⟩
  · simpa only [ZMod.card, Nat.cast_ofNat, Nat.cast_one, one_mul] using
      airom_vesUnforge_pure_le_of_cdh_le (LinearMap.mul (ZMod 17) (ZMod 17)) 1 1
        (zmodMul_injective 17) AU hAU (eps_cdh := 1)
        (by exact_mod_cast Game.succProbability_le_one _)
  · exact airom_vesOpacity_pure_le_of_bdh_le (LinearMap.mul (ZMod 17) (ZMod 17)) 1 1
      (zmodMul_injective 17) AO (eps_bdh := 1)
      (by exact_mod_cast Game.succProbability_le_one _)

end Concrete

end Cslib.Crypto.AIROM.SaltedVerifiableEncSig
