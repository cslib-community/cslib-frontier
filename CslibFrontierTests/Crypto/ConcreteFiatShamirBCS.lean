/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete
import CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete
import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete security instantiations for Fiat–Shamir, general forking, and BCS ROM

Exercises the query-bounded `Game.IndistinguishableWithin`, universal `Game.Indistinguishable`,
parameter-selection, and parallel-repetition theorems in:
* `CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction.Concrete`
* `CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete`
* `CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete`

Includes concrete 128-bit parameter selections (`q_RO = 2 ^ 60`, `|C| = 2 ^ 256`, Merkle digest
`σ = 256`), `ZMod 17` Fiat–Shamir NIZK zero-knowledge and soundness instantiations with strictly
positive distinguishing advantage / cheating probability witnesses, and deduplicated 1-round BCS
IOP soundness & straight-line knowledge-soundness checks (`miniIOPFam`, `Chal = Fin (2 ^ n)`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFiatShamirBCS

open Cslib Cslib.Crypto Cslib.Crypto.Protocols SigmaProtocol ROMSignature BCS
open Probability OracleComp
open scoped NNReal ENNReal

private theorem succProbability_pos_of_mem_support {g : Game} (hmem : true ∈ g.support) :
    0 < Game.succProbability g := by
  rw [Game.succProbability, ENNReal.toNNReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr (ne_eq _ _ |>.mpr ?_), lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _)⟩
  rwa [PMF.apply_eq_zero_iff, not_not]

/-! ### 1. Concrete 128-bit parameter selection for Forking and BCS ROM -/

/-- With `q_RO = 2 ^ 60`, challenge space `2 ^ 256`, and underlying one-way bound `1 / 2 ^ 320`,
the Bellare–Neven concrete forking error is strictly within `1 / 2 ^ 128`. -/
private theorem forking_128bit_example :
    ForkingReduction.forkBound (2 ^ 60) (2 ^ 256) (1 / (2 ^ 320 : ℝ≥0)) ≤ 1 / (2 ^ 128 : ℝ≥0) := by
  refine ForkingReduction.forkBound_le_of_halves (by positivity : 0 < 2 ^ 256)
    (by push_cast; norm_num) ?_
  have hmul : (1 / (2 : ℝ) ^ 128) ^ 2 / 4 = ((2 : ℝ) ^ 129 * (2 : ℝ) ^ 129)⁻¹ := by norm_num
  have hq : ((2 ^ 60 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 61 := by norm_num
  have hden : (2 : ℝ) ^ 129 * (2 : ℝ) ^ 129 * ((2 ^ 60 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 320 := by
    calc (2 : ℝ) ^ 129 * (2 : ℝ) ^ 129 * ((2 ^ 60 + 1 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ 129 * (2 : ℝ) ^ 129 * (2 : ℝ) ^ 61 := by gcongr
      _ = (2 : ℝ) ^ (129 + 129 + 61) := by rw [pow_add, pow_add]
      _ ≤ (2 : ℝ) ^ 320 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  push_cast
  rw [div_mul_eq_div_div_swap, div_right_comm, hmul, one_div, div_eq_mul_inv, ← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hden

/-- Concrete 128-bit BCS ROM security instantiation (`r = 8`, `σ = 256`, `|Chal| = 2 ^ 200`,
`t_FS = 2 ^ 30`, `Q_MT = 2 ^ 30`, `ε_rbr = 1 / 2 ^ 180`): total BCS error is `≤ 1 / 2 ^ 128`. -/
private theorem bcs_128bit_example :
    bcsROMError 8 256 (2 ^ 200) (2 ^ 30) (2 ^ 30) (1 / (2 ^ 180 : ℝ≥0)) ≤ 1 / (2 ^ 128 : ℝ≥0) := by
  refine (bcsROMError_le_of_split (by positivity : 0 < 2 ^ 200)
    (δ₁ := 1 / (2 ^ 130 : ℝ≥0)) (δ₂ := 1 / (2 ^ 130 : ℝ≥0)) (δ₃ := 1 / (2 ^ 130 : ℝ≥0))
    ?_ ?_ ?_).trans ?_
  · rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  · rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  · rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  · rw [← NNReal.coe_le_coe]
    push_cast
    norm_num

/-! ### 2. Concrete Fiat–Shamir NIZK instantiations (`ZMod 17` Schnorr & parallel repetition) -/

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private abbrev z17Emb : ZMod 17 ↪ ZMod 17 := Function.Embedding.refl _

private noncomputable abbrev schnorr17 :
    SigmaProtocol (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) :=
  schnorr z17Emb (1 : ZMod 17)

private noncomputable abbrev schnorr17Sim : ZMod 17 → ZMod 17 → PMF (ZMod 17 × ZMod 17) :=
  linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 17) (ZMod 17) (1 : ZMod 17)) id z17Emb

private def schnorr17Valid (α u : ZMod 17) : Bool :=
  decide (α • (1 : ZMod 17) = u)

private abbrev ToyNIZKSpec (n : ℕ) :=
  NIZKDistinguisherSpec (ZMod 17) (ZMod 17) (Fin n → ZMod 17) (Fin n → ZMod 17) (Fin n → ZMod 17)

/-- Distinguisher querying `H(1, 0)` before and after a prove query on `(1, 1)`, detecting
when `nizkSimProve` overwrites `(1, 0)` upon sampling commitment `0` (`c0 ≠ c1`). -/
private def toyNIZKDistFam (n : ℕ) : OracleComp (ToyNIZKSpec n) Bool := do
  let c0 ← OracleComp.query (spec := ToyNIZKSpec n) (Sum.inr (1, fun _ => 0))
  let res ← OracleComp.query (spec := ToyNIZKSpec n) (Sum.inl (1, 1))
  let c1 ← OracleComp.query (spec := ToyNIZKSpec n) (Sum.inr (1, fun _ => 0))
  return match res with
    | some (t, _) => decide (t = 0) && decide (c0 ≠ c1)
    | none => false

private theorem toyNIZKDistFam_callBounded (n : ℕ) :
    NIZKCallBounded (toyNIZKDistFam n) 1 2 := by
  have hq1 : ∀ q, IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (OracleComp.query (spec := ToyNIZKSpec n) q)
      (Sum.elim (fun _ => 1) (fun _ => 0) q) := fun q => IsCostBounded.query q
  have hq2 : ∀ q, IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (OracleComp.query (spec := ToyNIZKSpec n) q)
      (Sum.elim (fun _ => 0) (fun _ => 1) q) := fun q => IsCostBounded.query q
  refine ⟨?_, ?_⟩
  · exact (hq1 (Sum.inr (1, fun _ => 0))).bind fun _ =>
      (hq1 (Sum.inl (1, 1))).bind fun _ =>
        (hq1 (Sum.inr (1, fun _ => 0))).bind fun _ => .pure _ 0
  · exact (hq2 (Sum.inr (1, fun _ => 0))).bind fun _ =>
      (hq2 (Sum.inl (1, 1))).bind fun _ =>
        (hq2 (Sum.inr (1, fun _ => 0))).bind fun _ => .pure _ 0

private theorem fiatShamirNIZKRealGame_toyNIZKDistFam (n : ℕ) :
    Game.succProbability
      (fiatShamirNIZKRealGame (schnorr17.parallelRepetition n) schnorr17Valid
        (toyNIZKDistFam n)) = 0 := by
  have hnot : true ∉
      (fiatShamirNIZKRealGame (schnorr17.parallelRepetition n) schnorr17Valid
        (toyNIZKDistFam n)).support := by
    intro hb
    simp only [fiatShamirNIZKRealGame, toyNIZKDistFam, interpret_bind, interpret_query,
      interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff] at hb
    rcases hb with ⟨⟨b, _⟩, hrun, heq⟩
    obtain rfl : b = true := by simpa using heq
    rcases hrun with ⟨⟨c0, cache1⟩, hc0, ⟨res, cache2⟩, hres, ⟨c1, cache3⟩, hc1, hmatch⟩
    have hl1 : cache1.lookup (1, fun _ => 0) = some c0 := by
      change (c0, cache1) ∈ ((ROMSignature.oracle _ (1, fun _ => 0)).run []).support at hc0
      dsimp only [ROMSignature.oracle, StateT.run] at hc0
      exact (RandomOracle.mem_support_memoize_lookup _ _ hc0).1
    have hl2 : cache2.lookup (1, fun _ => 0) = some c0 := by
      have hrl : (nizkRealHandler (schnorr17.parallelRepetition n) schnorr17Valid
          (Sum.inl (1, 1))).run cache1 =
          ((schnorr17.parallelRepetition n).commit 1 1).bind fun coins =>
            ((interpret (ROMSignature.oracle (Fin n → ZMod 17))
              ((schnorr17.parallelRepetition n).fiatShamirNIZKProve 1 1 coins)).run cache1).bind
              fun (prf, cache') => PMF.pure (some prf, cache') := by
        simp [nizkRealHandler, schnorr17Valid]
        rfl
      rw [hrl, PMF.mem_support_bind_iff] at hres
      rcases hres with ⟨coins, _, hsub⟩
      rw [PMF.mem_support_bind_iff] at hsub
      rcases hsub with ⟨⟨prf, cache2'⟩, hprove, hmk⟩
      rw [_root_.PMF.mem_support_pure_iff] at hmk
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmk
      simp only [fiatShamirNIZKProve, interpret_map, interpret_query, StateT.run_map,
        PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hprove
      rcases hprove with ⟨⟨c', cache2''⟩, hor, hmk'⟩
      cases hmk'
      dsimp only [ROMSignature.oracle, StateT.run] at hor
      exact (RandomOracle.mem_support_memoize_lookup _ _ hor).2.1 _ _ hl1
    have hc1eq : c1 = c0 := by
      change (c1, cache3) ∈ ((ROMSignature.oracle _ (1, fun _ => 0)).run cache2).support at hc1
      rw [ROMSignature.run_oracle_of_lookup_eq_some hl2, _root_.PMF.mem_support_pure_iff] at hc1
      exact (Prod.mk.inj hc1).1
    cases res with
    | none => simp at hmatch
    | some p => simp [hc1eq] at hmatch
  have hz : (fiatShamirNIZKRealGame (schnorr17.parallelRepetition n) schnorr17Valid
      (toyNIZKDistFam n)) true = 0 := (PMF.apply_eq_zero_iff _ _).2 hnot
  rw [Game.succProbability, hz, ENNReal.toNNReal_zero]

private theorem simGame_toyNIZKDistFam_pos {n : ℕ} (hn : 0 < n) :
    0 < Game.advantage
      (fiatShamirNIZKRealGame (schnorr17.parallelRepetition n) schnorr17Valid (toyNIZKDistFam n))
      (fiatShamirNIZKSimGame (parallelSimulate schnorr17Sim n) schnorr17Valid
        (toyNIZKDistFam n)) := by
  have hreal : Game.succProbability
      (fiatShamirNIZKRealGame (schnorr17.parallelRepetition n) schnorr17Valid (toyNIZKDistFam n)) =
      0 :=
    fiatShamirNIZKRealGame_toyNIZKDistFam n
  have hsim : true ∈
      (fiatShamirNIZKSimGame (parallelSimulate schnorr17Sim n) schnorr17Valid
        (toyNIZKDistFam n)).support := by
    let c0 : Fin n → ZMod 17 := fun _ => 0
    let c' : Fin n → ZMod 17 := fun _ => 1
    simp only [fiatShamirNIZKSimGame, toyNIZKDistFam, interpret_bind, interpret_query,
      interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff]
    have hc0 : (c0, [((1, fun _ => 0), c0)]) ∈
        (nizkSimHandler (parallelSimulate schnorr17Sim n) schnorr17Valid
          (.inr (1, fun _ => 0)) []).support := by
      change (c0, [((1, fun _ => 0), c0)]) ∈
        ((ROMSignature.oracle _ (1, fun _ => 0)).run []).support
      rw [ROMSignature.run_oracle_of_lookup_eq_none rfl]
      simp
    have hsim_supp : ((fun _ => 0 : Fin n → ZMod 17), c') ∈
        (parallelSimulate schnorr17Sim n 1 c').support := by
      simp only [parallelSimulate, PMF.mem_support_map_iff]
      refine ⟨fun _ => (0, 1), ?_, rfl⟩
      rw [PMF.mem_support_piFin_iff]
      intro _
      simp [c', schnorr17Sim, linearSimulate]
    have hprove_mem :
        (((fun _ => 0 : Fin n → ZMod 17), c'),
          ((1, fun _ => 0), c') :: [((1, fun _ => 0), c0)]) ∈
          (nizkSimProve (parallelSimulate schnorr17Sim n) 1 [((1, fun _ => 0), c0)]).support := by
      simp only [nizkSimProve, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff]
      exact ⟨c', by simp, (_, _), hsim_supp, rfl⟩
    have hsimProve :
        (some ((fun _ => 0 : Fin n → ZMod 17), c'),
          ((1, fun _ => 0), c') :: [((1, fun _ => 0), c0)]) ∈
          (nizkSimHandler (parallelSimulate schnorr17Sim n) schnorr17Valid
            (.inl (1, 1)) [((1, fun _ => 0), c0)]).support := by
      simp only [nizkSimHandler, schnorr17Valid, smul_eq_mul, mul_one, decide_true, ↓reduceIte,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
        _root_.PMF.mem_support_pure_iff]
      exact ⟨(_, _), hprove_mem, rfl⟩
    have hc1 : (c', ((1, fun _ => 0), c') :: [((1, fun _ => 0), c0)]) ∈
        (nizkSimHandler (parallelSimulate schnorr17Sim n) schnorr17Valid
          (.inr (1, fun _ => 0)) (((1, fun _ => 0), c') :: [((1, fun _ => 0), c0)])).support := by
      change (c', _) ∈ ((ROMSignature.oracle _ (1, fun _ => 0)).run
        (((1, fun _ => 0), c') :: [((1, fun _ => 0), c0)])).support
      rw [ROMSignature.run_oracle_of_lookup_eq_some List.lookup_cons_self,
        _root_.PMF.mem_support_pure_iff]
    have hne : c0 ≠ c' := by
      intro heq
      have h0 := congrFun heq ⟨0, hn⟩
      exact absurd h0 (by decide)
    exact ⟨(true, [((1, fun _ => 0), c'), ((1, fun _ => 0), c0)]),
      ⟨(c0, _), hc0,
      (some ((fun _ => 0), c'), [((1, fun _ => 0), c'), ((1, fun _ => 0), c0)]),
      hsimProve, (c', [((1, fun _ => 0), c'), ((1, fun _ => 0), c0)]), hc1,
      by simp [hne]; rfl⟩, rfl⟩
  have hpos := succProbability_pos_of_mem_support hsim
  simpa [Game.advantage, hreal] using hpos

/-- Concrete non-vacuous zero-knowledge check on `toyNIZKDistFam 4`: distinguishing advantage is
strictly positive (`> 0`) and bounded by `3 * (17⁻¹ ^ 4)` via
`fiatShamirNIZK_zk_parallelRepetition_within` and
`advantage_fiatShamirNIZKRealGame_simGame_closeTo_le`. -/
example :
    0 < Game.advantage
        (fiatShamirNIZKRealGame (schnorr17.parallelRepetition 4) schnorr17Valid (toyNIZKDistFam 4))
        (fiatShamirNIZKSimGame (parallelSimulate schnorr17Sim 4) schnorr17Valid
          (toyNIZKDistFam 4)) ∧
      Game.advantage
        (fiatShamirNIZKRealGame (schnorr17.parallelRepetition 4) schnorr17Valid (toyNIZKDistFam 4))
        (fiatShamirNIZKSimGame (parallelSimulate schnorr17Sim 4) schnorr17Valid
          (toyNIZKDistFam 4)) ≤
      3 * ((17 : ℝ≥0)⁻¹ ^ 4) := by
  have hwithin := fiatShamirNIZK_zk_parallelRepetition_within
    (fun _ => schnorr17) (fun _ α u => α • (1 : ZMod 17) = u) (fun _ => schnorr17Sim)
    (fun _ => schnorr17Valid) (fun _ => (17 : ℝ≥0)⁻¹) (fun _ => 4)
    (fun _ _ _ hv => of_decide_eq_true hv) (fun _ => schnorr_specialHVZK)
    (fun _ => schnorr_unpredictableCommitments (ι := z17Emb) (by decide : (1 : ZMod 17) ≠ 0))
  have hle := hwithin 0 (1, 2) (fun _ => toyNIZKDistFam 4) (toyNIZKDistFam_callBounded 4)
  have hclose := fiatShamirNIZK_zk_closeTo_within
    (fun _ => schnorr17.parallelRepetition 4) (fun _ α u => α • (1 : ZMod 17) = u)
    (fun _ => parallelSimulate schnorr17Sim 4) (fun _ => parallelSimulate schnorr17Sim 4)
    (fun _ => schnorr17Valid) (fun _ => (17 : ℝ≥0)⁻¹ ^ 4) (fun _ => 0)
    (fun _ _ _ hv => of_decide_eq_true hv)
    (fun _ => parallelRepetition_specialHVZK schnorr_specialHVZK)
    (fun _ => (schnorr_unpredictableCommitments (ι := z17Emb)
      (by decide : (1 : ZMod 17) ≠ 0)).parallelRepetition 4)
    (fun _ _ _ _ => CloseTo.refl _) 0 (1, 2) (fun _ => toyNIZKDistFam 4)
    (toyNIZKDistFam_callBounded 4)
  refine ⟨simGame_toyNIZKDistFam_pos (by decide), ?_⟩
  have _ :
      Game.advantage
        (fiatShamirNIZKRealGame (schnorr17.parallelRepetition 4) schnorr17Valid (toyNIZKDistFam 4))
        (fiatShamirNIZKSimGame (parallelSimulate schnorr17Sim 4) schnorr17Valid
          (toyNIZKDistFam 4)) ≤
      3 * ((17 : ℝ≥0)⁻¹ ^ 4) := by
    refine hclose.trans_eq ?_
    simp [nizkZKError]
  exact hle.trans_eq (by simp [nizkZKError])

private noncomputable abbrev schnorr17Prod :
    SigmaProtocol (ZMod 17) (ZMod 17 × ZMod 17) (ZMod 17 × ZMod 17) (ZMod 17) (ZMod 17) :=
  schnorr z17Emb ((1, 0) : ZMod 17 × ZMod 17)

private noncomputable abbrev schnorr17ProdSim :
    (ZMod 17 × ZMod 17) → ZMod 17 → PMF ((ZMod 17 × ZMod 17) × ZMod 17) :=
  linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 17) (ZMod 17 × ZMod 17)
    ((1, 0) : ZMod 17 × ZMod 17)) id z17Emb

private def schnorr17ProdValid (α : ZMod 17) (u : ZMod 17 × ZMod 17) : Bool :=
  decide (α • ((1, 0) : ZMod 17 × ZMod 17) = u)

/-- Non-vacuous adaptive false-statement NIZK soundness test on `schnorr17Prod.parallelRepetition 4`
via `fiatShamirNIZK_adaptiveSoundness_within` and `nizkAdaptiveSoundnessError_le_target`: the
`(0, 0)`-query prover on `(0, 1)` succeeds with probability `> 0` and `≤ 2 / 17 ^ 4`. -/
private noncomputable def zeroQueryAdaptiveProver :
    NIZKSimProver (ZMod 17) (ZMod 17 × ZMod 17) (Fin 4 → ZMod 17 × ZMod 17)
      (Fin 4 → ZMod 17) (Fin 4 → ZMod 17) where
  Coins := Unit
  coins := PMF.pure ()
  prove _ := pure ((0, 1), (fun _ => (0, 0), fun _ => 0))

private theorem zeroQueryAdaptiveProver_callBounded :
    zeroQueryAdaptiveProver.CallBounded 0 0 := fun _ =>
  ⟨.pure _ 0, .pure _ 0⟩

private theorem pokProver_pos :
    let A : NIZKProver (ZMod 17 × ZMod 17) (Fin 4 → ZMod 17 × ZMod 17)
        (Fin 4 → ZMod 17) (Fin 4 → ZMod 17) :=
      ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩
    0 < Game.succProbability
      (fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition 4) A (0, 1)) := by
  intro A
  refine succProbability_pos_of_mem_support ?_
  simp only [fiatShamirNIZKPokGame, fiatShamirNIZKVerify, A, ROMSignature.oracle, interp_norm,
    pmf_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map,
    PMF.pure_bind, PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff]
  refine ⟨((fun _ => 0 : Fin 4 → ZMod 17), [(((0, 1), fun _ => (0, 0)), fun _ => 0)]), ?_, ?_⟩
  · change ((fun _ : Fin 4 => (0 : ZMod 17)), _) ∈
      (memoize (fun _ => PMF.uniformOfFintype (Fin 4 → ZMod 17))
        ((0, 1), fun _ => (0, 0)) []).support
    rw [memoize_of_none _ _ _ rfl]
    simp
  · change schnorr17Prod.Accepts (0, 1) (0, 0) 0 0
    rw [schnorr_accepts_iff]
    simp [Prod.zero_eq_mk]

/-- Concrete plain and adaptive soundness checks via `FiatShamir/Concrete` theorems (including
`fiatShamirNIZK_pokSoundness_parallelRepetition_within`, `fiatShamirNIZK_adaptiveSoundness_within`,
and `nizkAdaptiveSoundnessError_le_target`), paired with `0 < succProbability` witnesses. -/
example :
    (let A : NIZKProver (ZMod 17 × ZMod 17) (Fin 4 → ZMod 17 × ZMod 17)
        (Fin 4 → ZMod 17) (Fin 4 → ZMod 17) :=
      ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩
    0 < Game.succProbability (fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition 4) A (0, 1)) ∧
      Game.succProbability (fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition 4) A (0, 1)) ≤
        1 / ((17 ^ 4 : ℕ) : ℝ≥0)) ∧
    Game.succProbability
        (fiatShamirNIZKRealExtGameOn (fun y : ZMod 17 × ZMod 17 => decide (y.2 ≠ 0))
          (schnorr17Prod.parallelRepetition 4) schnorr17ProdValid zeroQueryAdaptiveProver) ≤
      2 / ((17 ^ 4 : ℕ) : ℝ≥0) := by
  have hunpred : (schnorr17Prod.parallelRepetition 4).UnpredictableCommitments
      (fun α (u : ZMod 17 × ZMod 17) => α • (1, 0) = u) ((17 : ℝ≥0)⁻¹ ^ 4) :=
    (schnorr_unpredictableCommitments (ι := z17Emb)
      (by decide : ((1, 0) : ZMod 17 × ZMod 17) ≠ 0)).parallelRepetition 4
  have hfalse : ∀ y : ZMod 17 × ZMod 17, decide (y.2 ≠ 0) = true →
      ∀ α : ZMod 17, ¬ (α • ((1, 0) : ZMod 17 × ZMod 17) = y) := by
    intro y hy α h
    simp only [decide_eq_true_eq, ne_eq] at hy
    simp only [Prod.smul_mk, smul_zero] at h
    exact hy (congrArg Prod.snd h).symm
  have hpok := fiatShamirNIZK_pokSoundness_parallelRepetition_within
    (fun _ => schnorr17Prod) (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun _ => linearExtract z17Emb) (fun _ => 4)
    (fun _ => schnorr_specialSoundness (ι := z17Emb))
    (fun _ => ((0, 1) : ZMod 17 × ZMod 17)) (fun _ => hfalse _ (by decide))
  rw [Game.indistinguishableWithin_pure_false_iff] at hpok
  have hpok_le := hpok 0 0
    (fun _ => ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩)
    (fun _ => .pure _ 0)
  have hpok_le' :
      Game.succProbability (fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition 4)
        ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩ (0, 1)) ≤
      1 / ((17 ^ 4 : ℕ) : ℝ≥0) := by
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card, one_div] using hpok_le
  have hadp := fiatShamirNIZK_adaptiveSoundness_within
    (fun _ => schnorr17Prod.parallelRepetition 4)
    (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun _ => parallelSimulate schnorr17ProdSim 4)
    (fun _ => parallelExtract (linearExtract z17Emb) 4)
    (fun _ => schnorr17ProdValid) (fun _ => (17 : ℝ≥0)⁻¹ ^ 4)
    (fun _ _ _ hv => of_decide_eq_true hv)
    (fun _ => parallelRepetition_specialSoundness (k := 4) (schnorr_specialSoundness (ι := z17Emb)))
    (fun _ => parallelRepetition_specialHVZK schnorr_specialHVZK)
    (fun _ => hunpred)
    (fun _ => SimCoinSource.ofFintype (parallelSimulate schnorr17ProdSim 4))
    (fun _ y => decide (y.2 ≠ 0)) (fun _ => hfalse)
  rw [Game.indistinguishableWithin_pure_false_iff] at hadp
  have hadp_le := hadp 0 (0, 0) (fun _ => zeroQueryAdaptiveProver)
    (fun _ => zeroQueryAdaptiveProver_callBounded _)
  have htarget := nizkAdaptiveSoundnessError_le_target (Qp := 0) (Qro := 0)
    (cardC := Fintype.card (Fin 4 → ZMod 17)) (δ := (17 : ℝ≥0)⁻¹ ^ 4)
    (target := 2 / ((17 ^ 4 : ℕ) : ℝ≥0))
    Fintype.card_pos
    (by simp [nizkZKError])
    (by simp [Fintype.card_fin, ZMod.card]; norm_num)
  exact ⟨⟨pokProver_pos, hpok_le'⟩, hadp_le.trans htarget⟩

/-! ### 3. Deduplicated 1-round BCS IOP and positive soundness / knowledge-soundness checks -/

private def miniRel (x w : Bool) : Prop := x = true ∧ w = true

private def miniIOPFam (n : ℕ) : PublicCoinIOP 1 0 Bool Bool Bool (Fin (2 ^ n)) where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x chals ans := (x && (ans == [true])) || (chals ⟨0, by decide⟩ == 0)

private def miniGoodStepFam (n : ℕ) (x : Bool) (_pref : List (OracleTable 0 Bool × Fin (2 ^ n)))
    (π : OracleTable 0 Bool) (c : Fin (2 ^ n)) : Prop :=
  (x = false ∨ π 0 = false) → c ≠ 0

private def miniDoomedFam (n : ℕ) (x : Bool) (pref : List (OracleTable 0 Bool × Fin (2 ^ n))) :
    Prop :=
  ∀ p ∈ pref, (x = false ∨ p.1 0 = false) → p.2 ≠ 0

private theorem miniIOPFam_rbrKS (n : ℕ) :
    IOPRoundByRoundKnowledgeSoundness (miniIOPFam n) miniRel
      (fun _ oracles => oracles 0 0) (miniDoomedFam n) (miniGoodStepFam n) where
  init_doomed _ _ h := False.elim (List.not_mem_nil h)
  step_doomed _ pref π c hd hg p hp := by
    rcases List.mem_append.mp hp with hp | hp
    · exact hd p hp
    · rcases List.mem_singleton.mp hp with rfl
      exact hg
  extract_of_doomed x oracles chals hd hacc := by
    have h0 := hd (oracles 0, chals 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    simp only [iopVerify, miniIOPFam, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hacc
    rcases hacc with ⟨rfl, hans⟩ | hc
    · refine ⟨rfl, ?_⟩
      simpa [iopAnswers, miniIOPFam] using hans
    · cases hx : x
      · exact False.elim (h0 (Or.inl hx) hc)
      · cases hb : oracles 0 0
        · exact False.elim (h0 (Or.inr hb) hc)
        · exact ⟨rfl, rfl⟩

private theorem miniIOPFam_escape (n : ℕ) (x : Bool)
    (pref : List (OracleTable 0 Bool × Fin (2 ^ n))) (π : OracleTable 0 Bool)
    (_ : miniDoomedFam n x pref) :
    (PMF.uniformOfFintype (Fin (2 ^ n))).toOuterMeasure {c | ¬ miniGoodStepFam n x pref π c} ≤
      ((((2 ^ n : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  by_cases hcond : x = false ∨ π 0 = false
  · have hset : {c : Fin (2 ^ n) | ¬ miniGoodStepFam n x pref π c} = ({0} : Set (Fin (2 ^ n))) := by
      ext c
      simp [miniGoodStepFam, hcond]
    rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    simp [ENNReal.coe_inv]
  · have hset : {c : Fin (2 ^ n) | ¬ miniGoodStepFam n x pref π c} = ∅ := by
      ext c
      simp [miniGoodStepFam, hcond]
    simp [hset]

private def encBitSym (b : Bool) : List Bool := [b]

private def decBitSym (bs : List Bool) : Bool := bs.headD false

private theorem decBitSym_encBitSym : Function.LeftInverse decBitSym encBitSym := fun _ => rfl

private noncomputable def miniCheaterFam (n : ℕ) (x leaf : Bool) :
    OracleComp (BCSROMSpec Bool (Fin (2 ^ n))) (Bool × BCSProof 1 Bool) := do
  let rt ← OracleComp.liftLeft (spec₂ := BCSFSSpec Bool (Fin (2 ^ n)))
    (OracleComp.query (spec := MerkleHashSpec) (encBitSym leaf))
  return (x, { roots := fun _ => rt, openings := [⟨leaf, []⟩] })

private theorem miniCheaterFam_queries (n : ℕ) (x leaf : Bool) :
    WithinBCSProverQueries (fun m => miniIOPFam m) (fun _ => encBitSym) n ⟨0, 1, 1⟩
      (fun m => miniCheaterFam m x leaf) := by
  refine ⟨?_, ?_, fun x' prf hmem => ?_⟩
  · exact (IsCostBounded.query (spec := BCSROMSpec Bool (Fin (2 ^ n)))
      (Sum.inl (encBitSym leaf))).bind fun _ => .pure _ 0
  · exact (IsCostBounded.query (spec := BCSROMSpec Bool (Fin (2 ^ n)))
      (Sum.inl (encBitSym leaf))).bind fun _ => .pure _ 0
  · simp only [miniCheaterFam, OracleComp.liftLeft, mem_supportWith_bind_iff] at hmem
    rcases hmem with ⟨_, _, hr⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_supportWith_pure hr)
    exact isCostBounded_bcsMTCost_bcsVerifyROM (miniIOPFam n) encBitSym x' _

private theorem evalPure_mem_support_runWith_answer {ι : Type} {spec : ι → Type} {α : Type}
    [DecidableEq ι] (dist : (q : ι) → PMF (spec q)) (prog : OracleComp spec α)
    (h : (q : ι) → spec q) (hh : ∀ q, h q ∈ (dist q).support)
    (cache : RandomOracle.Cache spec) (hagree : ∀ q v, cache q = some v → h q = v) :
    ∃ cache', (∀ q v, cache' q = some v → h q = v) ∧
      (OracleComp.evalPure h prog, cache') ∈
        (OracleComp.runWith (RandomOracle.answer dist) prog cache).support := by
  induction prog using OracleComp.induction generalizing cache with
  | pure a => exact ⟨cache, hagree, by simp [OracleComp.runWith_pure, OracleComp.evalPure_pure]⟩
  | query_bind q cont ih =>
    have hmem_ans : (h q, Function.update cache q (some (h q))) ∈
        (RandomOracle.answer dist q cache).support := by
      cases hq : cache q with
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hq, PMF.mem_support_map_iff]
        exact ⟨h q, hh q, rfl⟩
      | some v =>
        obtain rfl := hagree q v hq
        rw [RandomOracle.answer_of_some _ _ _ _ hq, Function.update_eq_self_iff.mpr hq.symm,
          _root_.PMF.mem_support_pure_iff]
    have hagree' : ∀ q' v', Function.update cache q (some (h q)) q' = some v' → h q' = v' := by
      intro q' v' hq'
      by_cases hqq' : q' = q
      · subst hqq'; simpa using hq'
      · rw [Function.update_of_ne hqq'] at hq'
        exact hagree q' v' hq'
    obtain ⟨cache', hagree'', hcont⟩ := ih (h q) _ hagree'
    refine ⟨cache', hagree'', ?_⟩
    rw [OracleComp.runWith_freeMBind, OracleComp.runWith_query, PFunctor.FreeM.bind_eq_bind,
      OracleComp.evalPure_bind, OracleComp.evalPure_query, PMF.mem_support_bind_iff]
    exact ⟨(h q, _), hmem_ans, hcont⟩

private theorem miniCheaterFalse_pos (n σ : ℕ) :
    0 < Game.succProbability (bcsSoundnessGame (miniIOPFam n) encBitSym
      {x | ∃ w, miniRel x w} (miniCheaterFam n false true) σ) := by
  obtain ⟨rt, hrt⟩ := (BitString.uniformList σ).support_nonempty
  let h := bcsOracle (Stmt := Bool) (Chal := Fin (2 ^ n)) (fun _ => rt) (fun _ => 0)
  have hh : ∀ q, h q ∈ (bcsOracleDist Bool (Fin (2 ^ n)) σ q).support := by
    rintro (msg | fsq)
    · exact hrt
    · simp [h, bcsOracleDist]
  have heval : OracleComp.evalPure h (bcsSoundnessProg (miniIOPFam n) encBitSym
      {x | ∃ w, miniRel x w} (miniCheaterFam n false true)) = true := by
    simp [bcsSoundnessProg, miniCheaterFam, h, evalPure_bcsVerifyROM, bcsVerify,
      bcsChallenge, chainedFS, miniIOPFam, MerkleOpening.verify, merkleVerify, merkleRootOfPath,
      miniRel]
  obtain ⟨cache', -, hmem⟩ := evalPure_mem_support_runWith_answer
    (bcsOracleDist Bool (Fin (2 ^ n)) σ) _ h hh (fun _ => none) (by simp)
  rw [heval] at hmem
  refine succProbability_pos_of_mem_support ?_
  rw [bcsSoundnessGame, PMF.mem_support_map_iff]
  exact ⟨(true, cache'), hmem, rfl⟩

private theorem miniCheaterTrue_pos (n σ : ℕ) :
    0 < Game.succProbability (bcsKnowledgeSoundnessGame (miniIOPFam n) miniRel
      (fun _ oracles => oracles 0 0) encBitSym decBitSym false
      (miniCheaterFam n true false) σ) := by
  obtain ⟨rt, hrt⟩ := (BitString.uniformList σ).support_nonempty
  let h := bcsOracle (Stmt := Bool) (Chal := Fin (2 ^ n)) (fun _ => rt) (fun _ => 0)
  have hh : ∀ q, h q ∈ (bcsOracleDist Bool (Fin (2 ^ n)) σ q).support := by
    rintro (msg | fsq)
    · exact hrt
    · simp [h, bcsOracleDist]
  let st₁ : BCSTraceState Bool (Fin (2 ^ n)) := ([(encBitSym false, rt)], [])
  have hmemP : ((true, ({ roots := fun _ => rt, openings := [⟨false, []⟩] } : BCSProof 1 Bool)),
      st₁) ∈
      ((OracleComp.interpret (bcsMemoize σ)
        (miniCheaterFam n true false)).run ([], [])).support := by
    simp only [miniCheaterFam, OracleComp.liftLeft_query, interpret_bind,
      interpret_query, interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff]
    refine ⟨(rt, st₁), ?_, rfl⟩
    dsimp only [StateT.run]
    rw [bcsMemoize, RandomOracle.memoizeSum_inl, PMF.mem_support_map_iff]
    refine ⟨(rt, [(encBitSym false, rt)]), ?_, rfl⟩
    rw [memoize_of_none _ (encBitSym false) [] rfl]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      _root_.PMF.mem_support_pure_iff]
    exact ⟨rt, hrt, rfl⟩
  have hevalV : OracleComp.evalPure h
      (bcsVerifyROM (miniIOPFam n) encBitSym true
        { roots := fun _ => rt, openings := [⟨false, []⟩] }) = true := by
    simp [h, evalPure_bcsVerifyROM, bcsVerify, bcsChallenge, chainedFS, miniIOPFam,
      MerkleOpening.verify, merkleVerify, merkleRootOfPath]
  have hagree : ∀ (q : List Bool ⊕ BCSFSQuery Bool (Fin (2 ^ n))) v,
      RandomOracle.Cache.sum (RandomOracle.ofList st₁.1) (RandomOracle.ofList st₁.2) q =
        some v → h q = v := by
    rintro (msg | fsq) v hq
    · by_cases hmsg : msg = encBitSym false
      · subst hmsg
        simp only [st₁, RandomOracle.Cache.sum, RandomOracle.ofList, List.lookup_cons_self] at hq
        cases hq
        rfl
      · simp [st₁, RandomOracle.Cache.sum, RandomOracle.ofList, hmsg] at hq
    · simp [st₁, RandomOracle.Cache.sum, RandomOracle.ofList] at hq
  obtain ⟨cache', -, hmem_rw⟩ := evalPure_mem_support_runWith_answer
    (bcsOracleDist Bool (Fin (2 ^ n)) σ) _ h hh _ hagree
  rw [hevalV] at hmem_rw
  have hdist : bcsOracleDist Bool (Fin (2 ^ n)) σ =
      sumHandler (spec₁ := MerkleHashSpec) (spec₂ := BCSFSSpec Bool (Fin (2 ^ n)))
        (fun _ => BitString.uniformList σ) (fun _ => PMF.uniformOfFintype (Fin (2 ^ n))) :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have hrun :
      ((OracleComp.interpret (bcsMemoize σ) (bcsVerifyROM (miniIOPFam n) encBitSym true
          { roots := fun _ => rt, openings := [⟨false, []⟩] })).run st₁).map
          (fun (res, st') => (res, RandomOracle.Cache.sum
            (RandomOracle.ofList st'.1) (RandomOracle.ofList st'.2))) =
        OracleComp.runWith (RandomOracle.answer (bcsOracleDist Bool (Fin (2 ^ n)) σ))
          (bcsVerifyROM (miniIOPFam n) encBitSym true
            { roots := fun _ => rt, openings := [⟨false, []⟩] })
          (RandomOracle.Cache.sum (RandomOracle.ofList st₁.1) (RandomOracle.ofList st₁.2)) := by
    rw [hdist]
    exact RandomOracle.run_interpret_memoizeSum
      (fun _ => BitString.uniformList σ) (fun _ => PMF.uniformOfFintype (Fin (2 ^ n)))
      (bcsVerifyROM (miniIOPFam n) encBitSym true
        { roots := fun _ => rt, openings := [⟨false, []⟩] }) st₁
  rw [← hrun, PMF.mem_support_map_iff] at hmem_rw
  obtain ⟨⟨ok, st₂⟩, hmemV, heq⟩ := hmem_rw
  obtain rfl : ok = true := (Prod.mk.inj heq).1
  refine succProbability_pos_of_mem_support ?_
  simp only [bcsKnowledgeSoundnessGame, StateT.run'_eq, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pmf_norm, PMF.monad_map_eq_map, PMF.map_bind, PMF.mem_support_bind_iff,
    _root_.PMF.mem_support_pure_iff]
  refine ⟨(_, st₁), hmemP, (true, st₂), hmemV, ?_⟩
  simp [st₁, miniRel, bcsExtractWitness, bcsExtractOracles, bcsExtractTable,
    extractLeafFromTrace, findQueryInTrace, decBitSym, encBitSym]

/-- Concrete non-vacuous BCS soundness (`n = 6`, `|Chal| = 64`), honest completeness (`true`), and
knowledge-soundness checks (`0 < succProbability < 1 / 16` for both `miniCheaterFam 6 false true`
and `miniCheaterFam 6 true false`). -/
example :
    bcsHonestROMGame (miniIOPFam 6) encBitSym true true 16 = PMF.pure true ∧
      0 < Game.succProbability (bcsSoundnessGame (miniIOPFam 6) encBitSym
        {x | ∃ w, miniRel x w} (miniCheaterFam 6 false true) 16) ∧
      Game.succProbability (bcsSoundnessGame (miniIOPFam 6) encBitSym
        {x | ∃ w, miniRel x w} (miniCheaterFam 6 false true) 16) < 1 / 16 ∧
      0 < Game.succProbability (bcsKnowledgeSoundnessGame (miniIOPFam 6) miniRel
        (fun _ oracles => oracles 0 0) encBitSym decBitSym false
        (miniCheaterFam 6 true false) 16) ∧
      Game.succProbability (bcsKnowledgeSoundnessGame (miniIOPFam 6) miniRel
        (fun _ oracles => oracles 0 0) encBitSym decBitSym false
        (miniCheaterFam 6 true false) 16) < 1 / 16 := by
  have hcomp : IOPCompleteness (miniIOPFam 6) miniRel := by
    intro x w hx chals
    rcases hx with ⟨rfl, rfl⟩
    simp [iopVerify, iopAnswers, iopProverOracles, miniIOPFam]
  have hhonest := bcsHonestROMGame_eq_pure_true hcomp encBitSym (⟨rfl, rfl⟩ : miniRel true true) 16
  have hs := bcsROMSoundness_within (r := fun _ => 1) miniIOPFam (fun _ => {x | ∃ w, miniRel x w})
    (fun n x pref => x ∉ {x | ∃ w, miniRel x w} ∧ miniDoomedFam n x pref) miniGoodStepFam
    (fun n => (miniIOPFam_rbrKS n).toRoundByRoundSoundness) (fun n => ((2 ^ n : ℕ) : ℝ≥0)⁻¹)
    (fun n x _ pref π hd => miniIOPFam_escape n x pref π hd.2) (fun _ => encBitSym)
    (fun _ => decBitSym) (fun _ => decBitSym_encBitSym) (fun _ => false) (fun _ => 16)
  have hk := bcsROMKnowledgeSoundness_within (r := fun _ => 1) miniIOPFam (fun _ => miniRel)
    (fun _ _ oracles => oracles 0 0) miniDoomedFam miniGoodStepFam
    miniIOPFam_rbrKS (fun n => ((2 ^ n : ℕ) : ℝ≥0)⁻¹) miniIOPFam_escape
    (fun _ => encBitSym) (fun _ => decBitSym) (fun _ => decBitSym_encBitSym) (fun _ => false)
    (fun _ => 16)
  rw [Game.indistinguishableWithin_pure_false_iff] at hs hk
  have hs' := hs 6 ⟨0, 1, 1⟩ (fun m => miniCheaterFam m false true)
    (miniCheaterFam_queries 6 false true)
  have hk' := hk 6 ⟨0, 1, 1⟩ (fun m => miniCheaterFam m true false)
    (miniCheaterFam_queries 6 true false)
  have herr : bcsROMError 1 16 (Fintype.card (Fin (2 ^ 6))) 0 (1 + 1) ((2 ^ 6 : ℕ) : ℝ≥0)⁻¹ <
      1 / 16 := by
    rw [Fintype.card_fin, ← NNReal.coe_lt_coe]
    unfold bcsROMError
    norm_num
  exact ⟨hhonest, miniCheaterFalse_pos 6 16, hs'.trans_lt herr,
    miniCheaterTrue_pos 6 16, hk'.trans_lt herr⟩

/-! ### 4. Growing-family universal asymptotic recovery (`Forking`, `FiatShamir`, and `BCS`) -/

private theorem negligible_inv_pow {base : ℕ} (hbase : 1 < base) :
    Negligible fun n => (((base ^ n : ℕ) : ℝ≥0)⁻¹) := by
  have hgeo : Negligible fun n => (((base : ℝ≥0)⁻¹) ^ n) :=
    negligible_geometric (inv_lt_one_of_one_lt₀ (by exact_mod_cast hbase))
  simpa [inv_pow] using hgeo

private noncomputable def toyForkSigner (n : ℕ) :
    ForkingReduction.Signer Unit Unit Unit (Fin (2 ^ n)) Unit Unit :=
  ⟨(), fun _ _ => ((), none)⟩

private def toyForkCheck (n : ℕ) :
    ForkingReduction.Check Unit Unit (Fin (2 ^ n)) Unit Unit Unit :=
  ⟨fun _ _ => (), fun _ _ c _ => decide (c = 0), fun _ _ _ => true⟩

private def toyForkAdvFam (n : ℕ) (_ : Unit) :
    OracleComp (ForgerSpec Unit Unit Unit (Fin (2 ^ n))) (Unit × (Unit × Unit)) :=
  pure ((), (), ())

/-- Universal asymptotic `Negligible` recovery via `forkingProgramGame_false_indistinguishable`
over the growing challenge family `Fin (2 ^ n)`, paired with `0 < Game.succProbability` at `n = 4`.
-/
private theorem forking_asymptotic_recovery :
    Negligible (fun n => Game.succProbability
      (ForkingReduction.forkingProgramGame (PMF.pure ()) (toyForkSigner n)
        (fun _ => toyForkCheck n) (toyForkAdvFam n) (fun _ => []))) ∧
      0 < Game.succProbability
        (ForkingReduction.forkingProgramGame (PMF.pure ()) (toyForkSigner 4)
          (fun _ => toyForkCheck 4) (toyForkAdvFam 4) (fun _ => [])) := by
  have hκ : ∀ n (_s : Unit),
      ForkingReduction.RejectsProgrammed (toyForkSigner n) (toyForkCheck n) :=
    fun _ _ _ _ _ _ _ hr => by simp [toyForkSigner] at hr
  have hzero : ∀ n Qro
      (A : ∀ m, Unit → OracleComp (ForgerSpec Unit Unit Unit (Fin (2 ^ m)))
        (Unit × (Unit × Unit))),
      ForkingReduction.WithinForkingQueries n Qro A →
      (Forking.fork (PMF.pure ()) (forkingAlgorithm (0 : Fin (2 ^ n)) (Qro + 1)
        fun s => ForkingReduction.program (toyForkSigner n) (toyForkCheck n) (A n s) [])).map
        Option.isSome true ≤ 0 := by
    intro n Qro A _
    rw [nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
    intro hmem
    obtain ⟨opt, hopt, hc⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hmem
    rcases opt with _ | ⟨j, p1, p2⟩
    · simp at hc
    · obtain ⟨_, _, _, hne, h1, h2⟩ := ForkingReduction.exists_of_mem_support_fork
        (toyForkSigner n) (fun _ => toyForkCheck n) (hκ n) (A n) (fun _ => []) hopt
      simp only [toyForkCheck, decide_eq_true_eq] at h1 h2
      exact hne (h1.trans h2.symm)
  have hC : Negligible fun n => ((Fintype.card (Fin (2 ^ n)) : ℝ≥0)⁻¹) := by
    simpa only [Fintype.card_fin] using negligible_inv_pow (by decide : 1 < 2)
  have hind := ForkingReduction.forkingProgramGame_false_indistinguishable
    (fun _ => PMF.pure ()) toyForkSigner (fun n _ => toyForkCheck n) hκ (fun _ _ => [])
    (fallback := fun n => (0 : Fin (2 ^ n))) hzero hC
  have hneg : Negligible (fun n => Game.succProbability
      (ForkingReduction.forkingProgramGame (PMF.pure ()) (toyForkSigner n)
        (fun _ => toyForkCheck n) (toyForkAdvFam n) (fun _ => []))) := by
    simpa using hind toyForkAdvFam ⟨fun _ => 0, PolynomiallyBounded.const 0, fun _ _ => .pure _ 0⟩
  have hpos : 0 < Game.succProbability
      (ForkingReduction.forkingProgramGame (PMF.pure ()) (toyForkSigner 4)
        (fun _ => toyForkCheck 4) (toyForkAdvFam 4) (fun _ => [])) := by
    refine succProbability_pos_of_mem_support ?_
    simp only [ForkingReduction.forkingProgramGame, pmf_norm, PMF.pure_bind]
    rw [run_interpret_countingUniform_eq (0 : Fin 16)
      (ForkingReduction.program (toyForkSigner 4) (toyForkCheck 4) (toyForkAdvFam 4 ()) [])
      (ForkingReduction.isQueryBounded_program _ _ (.pure _ 0) []) 0,
      PMF.map_comp, PMF.mem_support_map_iff]
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp [toyForkAdvFam, toyForkSigner, toyForkCheck, ForkingReduction.program,
      ForkingReduction.finish, ForkingReduction.verdict, interpret_pure, StateT.run_pure,
      List.lookup, OracleComp.runWithAnswers_map_query]
  exact ⟨hneg, hpos⟩

/-- Universal asymptotic `Negligible` Fiat–Shamir NIZK zero-knowledge, plain soundness, and adaptive
soundness recovery over `n`-fold parallel repetition of `schnorr17` / `schnorr17Prod` with non-zero
distinguishing advantage on `toyNIZKDistFam` (`n ≥ 1`) and `pokProver_pos` (`n = 4`). -/
private theorem nizk_asymptotic_recovery :
    (Negligible fun n => Game.advantage
      (fiatShamirNIZKRealGame (schnorr17.parallelRepetition n) schnorr17Valid (toyNIZKDistFam n))
      (fiatShamirNIZKSimGame (parallelSimulate schnorr17Sim n) schnorr17Valid
        (toyNIZKDistFam n))) ∧
      (Negligible fun n => Game.succProbability (fiatShamirNIZKPokGame
        (schnorr17Prod.parallelRepetition n)
        ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩
        ((0, 1) : ZMod 17 × ZMod 17))) ∧
      (Negligible fun n => Game.succProbability (fiatShamirNIZKRealExtGameOn
        (fun y : ZMod 17 × ZMod 17 => decide (y.2 ≠ 0))
        (schnorr17Prod.parallelRepetition n) schnorr17ProdValid
        ⟨Unit, PMF.pure (), fun _ => pure ((0, 1), (fun _ => (0, 0), fun _ => 0))⟩)) := by
  have h17 : Negligible fun n => (17 : ℝ≥0)⁻¹ ^ n :=
    negligible_geometric (inv_lt_one_of_one_lt₀ (by norm_num : (1 : ℝ≥0) < 17))
  have hcard : Negligible fun n =>
      ((Fintype.card (Fin n → ZMod 17) : ℝ≥0)⁻¹) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      negligible_inv_pow (by decide : 1 < 17)
  have hzkInd := fiatShamirNIZK_zk_indistinguishable
    (fun n => schnorr17.parallelRepetition n) (fun _ α u => α • (1 : ZMod 17) = u)
    (fun n => parallelSimulate schnorr17Sim n) (fun _ => schnorr17Valid)
    (fun n => (17 : ℝ≥0)⁻¹ ^ n)
    (fun _ _ _ hv => of_decide_eq_true hv)
    (fun _ => parallelRepetition_specialHVZK schnorr_specialHVZK)
    (fun n => (schnorr_unpredictableCommitments (ι := z17Emb)
      (by decide : (1 : ZMod 17) ≠ 0)).parallelRepetition n)
    h17
  have hzk := hzkInd toyNIZKDistFam ⟨fun _ => 1, fun _ => 2,
    PolynomiallyBounded.const 1, PolynomiallyBounded.const 2, toyNIZKDistFam_callBounded⟩
  have hfalseProd : ∀ y : ZMod 17 × ZMod 17, decide (y.2 ≠ 0) = true →
      ∀ α : ZMod 17, ¬ (α • ((1, 0) : ZMod 17 × ZMod 17) = y) := by
    intro y hy α h
    simp only [decide_eq_true_eq, ne_eq] at hy
    simp only [Prod.smul_mk, smul_zero] at h
    exact hy (congrArg Prod.snd h).symm
  have hpokInd := fiatShamirNIZK_pokSoundness_indistinguishable
    (fun n => schnorr17Prod.parallelRepetition n)
    (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun n => parallelExtract (linearExtract z17Emb) n)
    (fun n => parallelRepetition_specialSoundness (k := n) (schnorr_specialSoundness (ι := z17Emb)))
    (fun _ => ((0, 1) : ZMod 17 × ZMod 17)) (fun _ => hfalseProd _ (by decide)) hcard
  have hpok : Negligible fun n => Game.succProbability (fiatShamirNIZKPokGame
      (schnorr17Prod.parallelRepetition n)
      ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩
      ((0, 1) : ZMod 17 × ZMod 17)) := by
    simpa using hpokInd
      (fun _ => ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩)
      ⟨fun _ => 0, PolynomiallyBounded.const 0, fun _ _ => .pure _ 0⟩
  have hadpInd := fiatShamirNIZK_adaptiveSoundness_indistinguishable
    (fun n => schnorr17Prod.parallelRepetition n)
    (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun n => parallelSimulate schnorr17ProdSim n)
    (fun n => parallelExtract (linearExtract z17Emb) n)
    (fun _ => schnorr17ProdValid) (fun n => (17 : ℝ≥0)⁻¹ ^ n)
    (fun _ _ _ hv => of_decide_eq_true hv)
    (fun n => parallelRepetition_specialSoundness (k := n) (schnorr_specialSoundness (ι := z17Emb)))
    (fun n => parallelRepetition_specialHVZK schnorr_specialHVZK)
    (fun n => (schnorr_unpredictableCommitments (ι := z17Emb)
      (by decide : ((1, 0) : ZMod 17 × ZMod 17) ≠ 0)).parallelRepetition n)
    (fun n => SimCoinSource.ofFintype (parallelSimulate schnorr17ProdSim n))
    (fun _ y => decide (y.2 ≠ 0)) (fun _ => hfalseProd) h17 hcard
  have hadp : Negligible fun n => Game.succProbability (fiatShamirNIZKRealExtGameOn
      (fun y : ZMod 17 × ZMod 17 => decide (y.2 ≠ 0))
      (schnorr17Prod.parallelRepetition n) schnorr17ProdValid
      ⟨Unit, PMF.pure (), fun _ => pure ((0, 1), (fun _ => (0, 0), fun _ => 0))⟩) := by
    simpa using hadpInd
      (fun _ => ⟨Unit, PMF.pure (), fun _ => pure ((0, 1), (fun _ => (0, 0), fun _ => 0))⟩)
      ⟨fun _ => 0, fun _ => 0, PolynomiallyBounded.const 0, PolynomiallyBounded.const 0,
        fun _ _ => ⟨.pure _ 0, .pure _ 0⟩⟩
  exact ⟨hzk, hpok, hadp⟩

/-- Universal asymptotic `Negligible` BCS ROM soundness and straight-line knowledge soundness
recovery via `bcsROMSoundness_indistinguishable` and `bcsROMKnowledgeSoundness_indistinguishable`
for `(miniIOPFam n, σ = n)`, with non-zero cheating probability at every `n`. -/
private theorem bcs_asymptotic_recovery :
    (Negligible fun n => Game.succProbability (bcsSoundnessGame (miniIOPFam n) encBitSym
      {x | ∃ w, miniRel x w} (miniCheaterFam n false true) n)) ∧
      (Negligible fun n => Game.succProbability (bcsKnowledgeSoundnessGame (miniIOPFam n)
        miniRel (fun _ oracles => oracles 0 ⟨0, by decide⟩) encBitSym decBitSym false
        (miniCheaterFam n true false) n)) := by
  have h2 : Negligible fun n => (((2 ^ n : ℕ) : ℝ≥0)⁻¹) :=
    negligible_inv_pow (by decide : 1 < 2)
  have hC : Negligible fun n => ((Fintype.card (Fin (2 ^ n)) : ℝ≥0)⁻¹) := by
    simpa only [Fintype.card_fin] using h2
  have hsInd := bcsROMSoundness_indistinguishable (r := fun _ => 1) miniIOPFam
    (fun _ => {x | ∃ w, miniRel x w})
    (fun n x pref => x ∉ {x | ∃ w, miniRel x w} ∧ miniDoomedFam n x pref) miniGoodStepFam
    (fun n => (miniIOPFam_rbrKS n).toRoundByRoundSoundness) (fun n => ((2 ^ n : ℕ) : ℝ≥0)⁻¹)
    (fun n x _ pref π hd => miniIOPFam_escape n x pref π hd.2) (fun _ => encBitSym)
    (fun _ => decBitSym) (fun _ => decBitSym_encBitSym) (fun _ => false) id
    (PolynomiallyBounded.const 1) h2 hC h2
  have hkInd := bcsROMKnowledgeSoundness_indistinguishable (r := fun _ => 1) miniIOPFam
    (fun _ => miniRel) (fun _ _ oracles => oracles 0 ⟨0, by decide⟩) miniDoomedFam miniGoodStepFam
    miniIOPFam_rbrKS (fun n => ((2 ^ n : ℕ) : ℝ≥0)⁻¹) miniIOPFam_escape
    (fun _ => encBitSym) (fun _ => decBitSym) (fun _ => decBitSym_encBitSym) (fun _ => false) id
    (PolynomiallyBounded.const 1) h2 hC h2
  have hs : Negligible fun n => Game.succProbability (bcsSoundnessGame (miniIOPFam n) encBitSym
      {x | ∃ w, miniRel x w} (miniCheaterFam n false true) n) := by
    simpa using hsInd (fun n => miniCheaterFam n false true)
      ⟨fun _ => 0, fun _ => 1, fun _ => 1,
        PolynomiallyBounded.const 0, PolynomiallyBounded.const 1, PolynomiallyBounded.const 1,
        fun n => miniCheaterFam_queries n false true⟩
  have hk : Negligible fun n => Game.succProbability (bcsKnowledgeSoundnessGame (miniIOPFam n)
      miniRel (fun _ oracles => oracles 0 ⟨0, by decide⟩) encBitSym decBitSym false
      (miniCheaterFam n true false) n) := by
    simpa using hkInd (fun n => miniCheaterFam n true false)
      ⟨fun _ => 0, fun _ => 1, fun _ => 1,
        PolynomiallyBounded.const 0, PolynomiallyBounded.const 1, PolynomiallyBounded.const 1,
        fun n => miniCheaterFam_queries n true false⟩
  exact ⟨hs, hk⟩

end CslibFrontierTests.Crypto.ConcreteFiatShamirBCS
