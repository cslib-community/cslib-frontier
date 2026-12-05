/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete
import CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete
import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete security instantiations for Fiat–Shamir, general forking, and BCS ROM

Exercises the concrete `Game.IndistinguishableWithin` bounds, parameter-selection inequalities,
parallel-repetition error tightening, and asymptotic recovery theorems in:
* `CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction.Concrete`
* `CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete`
* `CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete`

Includes concrete 128-bit security level parameter instantiations (`q_RO = 2 ^ 60`,
`|C| = 2 ^ 256`, Merkle digest `σ = 256`), quadratic inversion checks, `ZMod 17` Fiat–Shamir
NIZK zero-knowledge / soundness instantiations, `0`-query boundary checks, and a 1-round BCS
IOP concrete ROM soundness & knowledge-soundness witness (`Chal = Fin 64`, `ε_rbr = 1 / 64`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFiatShamirBCS

open Cslib Cslib.Crypto Cslib.Crypto.Protocols SigmaProtocol ROMSignature BCS
open Probability OracleComp
open scoped NNReal ENNReal

/-! ### 1. Concrete 128-bit parameter selection for Forking and BCS ROM -/

/-- With `q_RO = 2 ^ 60`, challenge space `2 ^ 256`, and underlying one-way bound `1 / 2 ^ 320`,
the Bellare–Neven concrete forking error is strictly within `1 / 2 ^ 128`. -/
theorem forking_128bit_example :
    ForkingReduction.forkBound (2 ^ 60) (2 ^ 256) (1 / (2 ^ 320 : ℝ≥0)) ≤ 1 / (2 ^ 128 : ℝ≥0) := by
  refine ForkingReduction.forkBound_le_of_halves (by push_cast; norm_num) ?_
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

/-- Quadratic lower-bound inversion at `q_RO = 2 ^ 40`, `|C| = 2 ^ 128`, and `ε = 1 / 2 ^ 80`. -/
theorem forking_quadratic_lower_example {ε_ow : ℝ≥0}
    (h : ((1 / (2 ^ 80 : ℝ≥0) : ℝ≥0) : ℝ) ≤
      ((0 : ℝ≥0) : ℝ) + ((2 ^ 40 + 1 : ℕ) : ℝ) / ((2 ^ 128 : ℕ) : ℝ) +
        √(((2 ^ 40 + 1 : ℕ) : ℝ) * (ε_ow : ℝ))) :
    (((1 / (2 ^ 80 : ℝ≥0) : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) -
        ((2 ^ 40 + 1 : ℕ) : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) ^ 2 /
          ((2 ^ 40 + 1 : ℕ) : ℝ) ≤ (ε_ow : ℝ) :=
  ForkingReduction.sq_sub_div_le_of_fork_le
    (Qro := 2 ^ 40) (cardC := 2 ^ 128) (ε := 1 / (2 ^ 80 : ℝ≥0)) (ε_extra := 0)
    (by push_cast; norm_num) h

/-- Two-pass forking query and time overhead monotonicity and positivity checks. -/
example :
    ForkingReduction.twoPassQueryBudget (2 ^ 60) = 2 * (2 ^ 60 + 1) ∧
      ForkingReduction.twoPassTimeOverhead 100 5 10 3 7 = 975 := by
  refine ⟨rfl, ?_⟩
  norm_num [ForkingReduction.twoPassTimeOverhead]

/-- Concrete 128-bit BCS ROM security instantiation (`r = 8`, `σ = 256`, `|Chal| = 2 ^ 200`,
`t_FS = 2 ^ 30`, `Q_MT = 2 ^ 30`, `ε_rbr = 1 / 2 ^ 180`): total BCS error is `≤ 1 / 2 ^ 128`. -/
theorem bcs_128bit_example :
    bcsROMError 8 256 (2 ^ 200) (2 ^ 30) (2 ^ 30) (1 / (2 ^ 180 : ℝ≥0)) ≤ 1 / (2 ^ 128 : ℝ≥0) := by
  refine (bcsROMError_le_of_split (δ₁ := 1 / (2 ^ 130 : ℝ≥0)) (δ₂ := 1 / (2 ^ 130 : ℝ≥0))
    (δ₃ := 1 / (2 ^ 130 : ℝ≥0)) ?_ ?_ ?_).trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  · rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · rw [← NNReal.coe_le_coe]; push_cast; norm_num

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

/-- Unpredictable commitments hold for `schnorr17` (`1 / 17`) and tighten exponentially under
`4`-fold parallel repetition (`1 / 17 ^ 4`). -/
theorem schnorr17_parallelRepetition_unpred :
    (schnorr17.parallelRepetition 4).UnpredictableCommitments (fun α u => α • (1 : ZMod 17) = u)
      ((17 : ℝ≥0)⁻¹ ^ 4) :=
  (schnorr_unpredictableCommitments (ι := z17Emb)
    (by decide : (1 : ZMod 17) ≠ 0)).parallelRepetition 4

/-- Concrete `Game.IndistinguishableWithin` NIZK zero-knowledge instantiation on `schnorr17`. -/
theorem schnorr17_nizk_zk_within :
    Game.IndistinguishableWithin
      (fun D n => fiatShamirNIZKRealGame schnorr17 schnorr17Valid (D n))
      (fun D n => fiatShamirNIZKSimGame schnorr17Sim schnorr17Valid (D n))
      (WithinNIZKCalls (fun _ => ZMod 17) (fun _ => ZMod 17) (fun _ => ZMod 17)
        (fun _ => ZMod 17) (fun _ => ZMod 17))
      (fun _ (r : ℕ × ℕ) => nizkZKError r.1 r.2 ((17 : ℝ≥0)⁻¹)) := by
  intro n r D hD
  have h := advantage_fiatShamirNIZKRealGame_simGame_le
    (fun α u hv => of_decide_eq_true hv) schnorr_specialHVZK
    (schnorr_unpredictableCommitments (ι := z17Emb) (by decide : (1 : ZMod 17) ≠ 0))
    hD
  refine h.trans_eq ?_
  simp [nizkZKError]

/-- Concrete zero-knowledge sufficiency on a nontrivial `(Qp = 2, Qro = 1)` distinguisher over
`schnorr17.parallelRepetition 4`. -/
private def toyNIZKDist :
    OracleComp (NIZKDistinguisherSpec (ZMod 17) (ZMod 17) (Fin 4 → ZMod 17)
      (Fin 4 → ZMod 17) (Fin 4 → ZMod 17)) Bool := do
  let _ ← OracleComp.query (.inl (1, 1))
  let _ ← OracleComp.query (.inl (2, 2))
  let _ ← OracleComp.query (.inr (1, fun _ => 0))
  return true

private theorem toyNIZKDist_callBounded : NIZKCallBounded toyNIZKDist 2 1 := by
  have hq1 : ∀ (q : (ZMod 17 × ZMod 17) ⊕ (ZMod 17 × (Fin 4 → ZMod 17))),
      IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (OracleComp.query (spec := NIZKDistinguisherSpec (ZMod 17) (ZMod 17)
          (Fin 4 → ZMod 17) (Fin 4 → ZMod 17) (Fin 4 → ZMod 17)) q)
        (Sum.elim (fun _ => 1) (fun _ => 0) q) := fun q => IsCostBounded.query q
  have hq2 : ∀ (q : (ZMod 17 × ZMod 17) ⊕ (ZMod 17 × (Fin 4 → ZMod 17))),
      IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        (OracleComp.query (spec := NIZKDistinguisherSpec (ZMod 17) (ZMod 17)
          (Fin 4 → ZMod 17) (Fin 4 → ZMod 17) (Fin 4 → ZMod 17)) q)
        (Sum.elim (fun _ => 0) (fun _ => 1) q) := fun q => IsCostBounded.query q
  refine ⟨?_, ?_⟩
  · simpa [toyNIZKDist] using (hq1 (.inl (1, 1))).bind fun _ =>
      (hq1 (.inl (2, 2))).bind fun _ => (hq1 (.inr (1, fun _ => 0))).bind fun _ => .pure true 0
  · simpa [toyNIZKDist] using (hq2 (.inl (1, 1))).bind fun _ =>
      (hq2 (.inl (2, 2))).bind fun _ => (hq2 (.inr (1, fun _ => 0))).bind fun _ => .pure true 0

example :
    Game.advantage
        (fiatShamirNIZKRealGame (schnorr17.parallelRepetition 4) schnorr17Valid toyNIZKDist)
        (fiatShamirNIZKSimGame (parallelSimulate schnorr17Sim 4) schnorr17Valid toyNIZKDist) ≤
      6 * ((17 : ℝ≥0)⁻¹ ^ 4) := by
  have h := advantage_fiatShamirNIZKRealGame_simGame_le
    (fun α u hv => of_decide_eq_true hv)
    (parallelRepetition_specialHVZK (k := 4) schnorr_specialHVZK)
    schnorr17_parallelRepetition_unpred
    toyNIZKDist_callBounded
  refine h.trans_eq ?_
  norm_num

private noncomputable abbrev schnorr17Prod :
    SigmaProtocol (ZMod 17) (ZMod 17 × ZMod 17) (ZMod 17 × ZMod 17) (ZMod 17) (ZMod 17) :=
  schnorr z17Emb ((1, 0) : ZMod 17 × ZMod 17)

private noncomputable abbrev schnorr17ProdSim :
    (ZMod 17 × ZMod 17) → ZMod 17 → PMF ((ZMod 17 × ZMod 17) × ZMod 17) :=
  linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 17) (ZMod 17 × ZMod 17)
    ((1, 0) : ZMod 17 × ZMod 17)) id z17Emb

private def schnorr17ProdValid (α : ZMod 17) (u : ZMod 17 × ZMod 17) : Bool :=
  decide (α • ((1, 0) : ZMod 17 × ZMod 17) = u)

/-- Concrete adaptive false-statement NIZK soundness test on a non-surjective subgroup language
`α • (1, 0)` over `ZMod 17 × ZMod 17` (`4`-fold parallel repetition): statements with `y.2 ≠ 0`
have no witness, so a `(0, 0)`-query prover succeeds with probability at most `1 / 17 ^ 4`. -/
private noncomputable def zeroQueryAdaptiveProver :
    NIZKSimProver (ZMod 17) (ZMod 17 × ZMod 17) (Fin 4 → ZMod 17 × ZMod 17)
      (Fin 4 → ZMod 17) (Fin 4 → ZMod 17) where
  Coins := Unit
  coins := PMF.pure ()
  prove _ := pure ((0, 1), (fun _ => (0, 0), fun _ => 0))

private theorem zeroQueryAdaptiveProver_callBounded :
    zeroQueryAdaptiveProver.CallBounded 0 0 := fun _ =>
  ⟨.pure _ 0, .pure _ 0⟩

example :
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
  exact fiatShamirNIZK_adaptiveSoundness_le_target
    (P := schnorr17Prod.parallelRepetition 4)
    (valid := schnorr17ProdValid) (δ := (17 : ℝ≥0)⁻¹ ^ 4) (target := 2 / ((17 ^ 4 : ℕ) : ℝ≥0))
    (fun _ _ hv => of_decide_eq_true hv)
    (parallelRepetition_specialSoundness (k := 4) (schnorr_specialSoundness (ι := z17Emb)))
    (parallelRepetition_specialHVZK (k := 4) schnorr_specialHVZK)
    hunpred
    (SimCoinSource.ofFintype (parallelSimulate schnorr17ProdSim 4))
    hfalse
    zeroQueryAdaptiveProver_callBounded
    (by simp only [nizkZKError, zero_mul, Nat.cast_zero, NNReal.coe_zero]; positivity)
    (by push_cast [Fintype.card_fun, Fintype.card_fin]; norm_num)

/-! ### 3. Concrete BCS ROM soundness and straight-line knowledge-soundness witnesses -/

/-- Minimal 1-round (`r = 1`), depth-0 (`d = 0`) public-coin IOP with challenge alphabet `Fin 64`:
honest prover commits to `w` at index `0`, verifier checks `x = true` and `(ans == [true] ∨ c = 0)`.
-/
private def miniIOP : PublicCoinIOP 1 0 Bool Bool Bool (Fin 64) where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x chals ans := x && (ans == [true] || chals ⟨0, by decide⟩ == 0)

private def miniRel (x w : Bool) : Prop := x = true ∧ w = true

private def miniDoomed (_x : Bool) (pref : List (OracleTable 0 Bool × Fin 64)) : Prop :=
  ∀ p ∈ pref, p.1 ⟨0, by decide⟩ = false → p.2 ≠ 0

private def miniGoodStep (_x : Bool) (_pref : List (OracleTable 0 Bool × Fin 64))
    (π : OracleTable 0 Bool) (c : Fin 64) : Prop :=
  π ⟨0, by decide⟩ = false → c ≠ 0

private theorem miniIOP_rbrKS :
    IOPRoundByRoundKnowledgeSoundness miniIOP miniRel (fun _ oracles => oracles 0 ⟨0, by decide⟩)
      miniDoomed miniGoodStep where
  init_doomed _ _ h := False.elim (List.not_mem_nil h)
  step_doomed _ pref π c hd hg p hp := by
    rcases List.mem_append.mp hp with hp | hp
    · exact hd p hp
    · rcases List.mem_singleton.mp hp with rfl
      exact hg
  extract_of_doomed x oracles chals hd hacc := by
    have h0 := hd (oracles ⟨0, by decide⟩, chals ⟨0, by decide⟩)
      (List.mem_ofFn.mpr ⟨⟨0, by decide⟩, rfl⟩)
    simp only [iopVerify, miniIOP, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hacc
    rcases hacc with ⟨rfl, hc | hc⟩
    · refine ⟨rfl, ?_⟩
      simpa [iopAnswers, miniIOP] using hc
    · cases hb : oracles ⟨0, by decide⟩ ⟨0, by decide⟩
      · exact False.elim (h0 hb hc)
      · exact ⟨rfl, hb⟩

private theorem miniIOP_escape (x : Bool) (pref : List (OracleTable 0 Bool × Fin 64))
    (π : OracleTable 0 Bool) (_ : miniDoomed x pref) :
    (PMF.uniformOfFintype (Fin 64)).toOuterMeasure {c | ¬ miniGoodStep x pref π c} ≤
      ((1 / 64 : ℝ≥0) : ℝ≥0∞) := by
  by_cases hπ : π ⟨0, by decide⟩ = false
  · have hπ' : π 0 = false := hπ
    have hset : {c : Fin 64 | ¬ miniGoodStep x pref π c} = ({0} : Set (Fin 64)) := by
      ext c
      simp [miniGoodStep, hπ']
    rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    norm_num
  · have hπ' : ¬ π 0 = false := hπ
    have hset : {c : Fin 64 | ¬ miniGoodStep x pref π c} = ∅ := by
      ext c
      simp [miniGoodStep, hπ']
    simp [hset]

private def encBitSym (b : Bool) : List Bool := [b]

private def decBitSym (bs : List Bool) : Bool := bs.headD false

private theorem decBitSym_encBitSym : Function.LeftInverse decBitSym encBitSym := fun _ => rfl

/-- Concrete `Game.IndistinguishableWithin` soundness and straight-line knowledge-soundness
instantiations for `miniIOP` with digest width `σ = 16`, `|Chal| = 64`, and escape error `1 / 64`.
-/
theorem miniIOP_bcsSoundness_within :
    Game.IndistinguishableWithin
      (fun P n => bcsSoundnessGame miniIOP encBitSym {x | ∃ w, miniRel x w} (P n) 16)
      (fun _ _ => PMF.pure false)
      (WithinBCSProverQueries (fun _ => miniIOP) (fun _ => encBitSym))
      (fun _ (b : BCSProverBudget) =>
        bcsROMError 1 16 64 b.fsQueries (b.mtQueries + b.verQueries) (1 / 64)) := by
  intro n b P hP
  have h := bcsROMSoundness_within (fun _ => miniIOP) (fun _ => {x | ∃ w, miniRel x w})
    (fun _ x pref => x ∉ {x | ∃ w, miniRel x w} ∧ miniDoomed x pref) (fun _ => miniGoodStep)
    (fun _ => miniIOP_rbrKS.toRoundByRoundSoundness) (fun _ => 1 / 64)
    (fun _ x _ pref π hd => miniIOP_escape x pref π hd.2) (fun _ => encBitSym)
    (fun _ => decBitSym) (fun _ => decBitSym_encBitSym) (fun _ => false) (fun _ => 16) n b P hP
  simpa only [Fintype.card_fin] using h

theorem miniIOP_bcsKnowledgeSoundness_within :
    Game.IndistinguishableWithin
      (fun P n => bcsKnowledgeSoundnessGame miniIOP miniRel
        (fun _ oracles => oracles 0 ⟨0, by decide⟩) encBitSym decBitSym false (P n) 16)
      (fun _ _ => PMF.pure false)
      (WithinBCSProverQueries (fun _ => miniIOP) (fun _ => encBitSym))
      (fun _ (b : BCSProverBudget) =>
        bcsROMError 1 16 64 b.fsQueries (b.mtQueries + b.verQueries) (1 / 64)) := by
  intro n b P hP
  have h := bcsROMKnowledgeSoundness_within (fun _ => miniIOP) (fun _ => miniRel)
    (fun _ _ oracles => oracles 0 ⟨0, by decide⟩) (fun _ => miniDoomed) (fun _ => miniGoodStep)
    (fun _ => miniIOP_rbrKS) (fun _ => 1 / 64) (fun _ x pref π hd => miniIOP_escape x pref π hd)
    (fun _ => encBitSym) (fun _ => decBitSym) (fun _ => decBitSym_encBitSym) (fun _ => false)
    (fun _ => 16) n b P hP
  simpa only [Fintype.card_fin] using h

/-- Concrete non-vacuity check on `miniIOP`: an honest-looking `0`-query prover claiming `false`
has soundness and knowledge-soundness failure probability at most `bcsROMError 1 16 64 0 1 (1/64)`
which evaluates strictly below `1 / 16 < 1`. -/
private noncomputable def miniCheater :
    OracleComp (BCSROMSpec Bool (Fin 64)) (Bool × BCSProof 1 Bool) :=
  pure (false, { roots := fun _ => [], openings := [⟨false, []⟩] })

private theorem miniCheater_queries :
    WithinBCSProverQueries (fun _ => miniIOP) (fun _ => encBitSym) 0 ⟨0, 0, 1⟩
      (fun _ => miniCheater) := by
  refine ⟨.pure _ 0, .pure _ 0, fun x prf hmem => ?_⟩
  simp only [miniCheater] at hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_supportWith_pure hmem)
  exact isCostBounded_bcsMTCost_bcsVerifyROM miniIOP encBitSym false _

example :
    Game.succProbability (bcsSoundnessGame miniIOP encBitSym {x | ∃ w, miniRel x w} miniCheater 16)
        < 1 / 16 ∧
      Game.succProbability (bcsKnowledgeSoundnessGame miniIOP miniRel
        (fun _ oracles => oracles 0 ⟨0, by decide⟩) encBitSym decBitSym false miniCheater 16)
        < 1 / 16 := by
  have hs := miniIOP_bcsSoundness_within
  have hk := miniIOP_bcsKnowledgeSoundness_within
  rw [Game.indistinguishableWithin_pure_false_iff] at hs hk
  have hs' := hs 0 ⟨0, 0, 1⟩ (fun _ => miniCheater) miniCheater_queries
  have hk' := hk 0 ⟨0, 0, 1⟩ (fun _ => miniCheater) miniCheater_queries
  have herr : bcsROMError 1 16 64 0 (0 + 1) (1 / 64) < 1 / 16 := by
    rw [← NNReal.coe_lt_coe]
    unfold bcsROMError
    norm_num
  exact ⟨hs'.trans_lt herr, hk'.trans_lt herr⟩

/-! ### 4. Growing-family asymptotic recovery & signature/BCS non-vacuity checks -/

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

/-- Asymptotic `Negligible` recovery via `forkingProgramGame_false_within` and
`forkingProgramGame_of_within` over the growing challenge family `Fin (2 ^ n)`, together with a
strictly positive concrete winning probability `0 < Game.succProbability ...` at `n = 4`. -/
theorem forking_asymptotic_recovery :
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
  have hwithin := ForkingReduction.forkingProgramGame_false_within
    (fun _ => PMF.pure ()) toyForkSigner (fun n _ => toyForkCheck n) hκ (fun _ _ => [])
    (fallback := fun n => (0 : Fin (2 ^ n))) hzero
  have hC : Negligible fun n => ((Fintype.card (Fin (2 ^ n)) : ℝ≥0)⁻¹) := by
    simpa only [Fintype.card_fin] using negligible_inv_pow (by decide : 1 < 2)
  have hneg := ForkingReduction.forkingProgramGame_of_within hwithin hC
    (A := toyForkAdvFam) (PolynomiallyBounded.const 0) (fun _ _ => .pure _ 0)
  have hpos : 0 < Game.succProbability
      (ForkingReduction.forkingProgramGame (PMF.pure ()) (toyForkSigner 4)
        (fun _ => toyForkCheck 4) (toyForkAdvFam 4) (fun _ => [])) := by
    rw [Game.succProbability, ENNReal.toNNReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr (ne_eq _ _ |>.mpr ?_), lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _)⟩
    rw [PMF.apply_eq_zero_iff, not_not]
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

/-- Asymptotic `Negligible` Fiat–Shamir NIZK zero-knowledge, plain soundness, and adaptive soundness
recovery over `n`-fold parallel repetition of `schnorr17` / `schnorr17Prod`. -/
theorem nizk_asymptotic_recovery :
    (Negligible fun n => Game.advantage
      (fiatShamirNIZKRealGame (schnorr17.parallelRepetition n) schnorr17Valid
        (do let _ ← OracleComp.query (spec := NIZKDistinguisherSpec (ZMod 17) (ZMod 17)
              (Fin n → ZMod 17) (Fin n → ZMod 17) (Fin n → ZMod 17)) (.inl (1, 1)); return true))
      (fiatShamirNIZKSimGame (parallelSimulate schnorr17Sim n) schnorr17Valid
        (do let _ ← OracleComp.query (spec := NIZKDistinguisherSpec (ZMod 17) (ZMod 17)
              (Fin n → ZMod 17) (Fin n → ZMod 17) (Fin n → ZMod 17)) (.inl (1, 1)); return true))) ∧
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
  have hzkWithin := fiatShamirNIZK_zk_parallelRepetition_within
    (fun _ => schnorr17) (fun _ α u => α • (1 : ZMod 17) = u) (fun _ => schnorr17Sim)
    (fun _ => schnorr17Valid) (fun _ => (17 : ℝ≥0)⁻¹) (fun n => n)
    (fun _ _ _ hv => of_decide_eq_true hv) (fun _ => schnorr_specialHVZK)
    (fun _ => schnorr_unpredictableCommitments (ι := z17Emb) (by decide : (1 : ZMod 17) ≠ 0))
  have hzk := fiatShamirNIZK_zk_of_within hzkWithin h17
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 0)
    (fun _ => ⟨IsCostBounded.query (Sum.inl (1, 1)) |>.bind fun _ => .pure true 0,
      IsCostBounded.query (Sum.inl (1, 1)) |>.bind fun _ => .pure true 0⟩)
  have hfalseProd : ∀ y : ZMod 17 × ZMod 17, decide (y.2 ≠ 0) = true →
      ∀ α : ZMod 17, ¬ (α • ((1, 0) : ZMod 17 × ZMod 17) = y) := by
    intro y hy α h
    simp only [decide_eq_true_eq, ne_eq] at hy
    simp only [Prod.smul_mk, smul_zero] at h
    exact hy (congrArg Prod.snd h).symm
  have hpokWithin := fiatShamirNIZK_pokSoundness_parallelRepetition_within
    (fun _ => schnorr17Prod) (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun _ => linearExtract z17Emb) (fun n => n)
    (fun _ => schnorr_specialSoundness (ι := z17Emb))
    (fun _ => ((0, 1) : ZMod 17 × ZMod 17)) (fun _ => hfalseProd _ (by decide))
  have hpokWithin' : Game.IndistinguishableWithin
      (fun (A : ∀ m, NIZKProver (ZMod 17 × ZMod 17) (Fin m → ZMod 17 × ZMod 17)
        (Fin m → ZMod 17) (Fin m → ZMod 17)) n =>
        fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition n) (A n) (0, 1))
      (fun _ _ => PMF.pure false)
      (WithinNIZKPlainQueries (fun _ => ZMod 17 × ZMod 17) (fun m => Fin m → ZMod 17 × ZMod 17)
        (fun m => Fin m → ZMod 17) (fun m => Fin m → ZMod 17) (fun _ => (0, 1)))
      (fun n Qro => ((Qro + 1 : ℕ) : ℝ≥0) /
        (Fintype.card (Fin n → ZMod 17) : ℝ≥0)) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hpokWithin
  have hpok := fiatShamirNIZK_pokSoundness_of_within hpokWithin' hcard
    (A := fun _ => ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩)
    (PolynomiallyBounded.const 0) (fun _ _ => .pure _ 0)
  have hadpWithin := fiatShamirNIZK_adaptiveSoundness_within
    (fun n => schnorr17Prod.parallelRepetition n)
    (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun _ α u => α • ((1, 0) : ZMod 17 × ZMod 17) = u)
    (fun n => parallelSimulate schnorr17ProdSim n)
    (fun n => parallelExtract (linearExtract z17Emb) n)
    (fun _ => schnorr17ProdValid) (fun n => (17 : ℝ≥0)⁻¹ ^ n)
    (fun _ _ _ hv => of_decide_eq_true hv)
    (fun n => parallelRepetition_specialSoundness (k := n)
      (schnorr_specialSoundness (ι := z17Emb)))
    (fun n => parallelRepetition_specialHVZK schnorr_specialHVZK)
    (fun n => (schnorr_unpredictableCommitments (ι := z17Emb)
      (by decide : ((1, 0) : ZMod 17 × ZMod 17) ≠ 0)).parallelRepetition n)
    (fun n => SimCoinSource.ofFintype (parallelSimulate schnorr17ProdSim n))
    (fun _ y => decide (y.2 ≠ 0)) (fun _ => hfalseProd)
  have hadp := fiatShamirNIZK_adaptiveSoundness_of_within hadpWithin h17 hcard
    (A := fun _ => ⟨Unit, PMF.pure (), fun _ => pure ((0, 1), (fun _ => (0, 0), fun _ => 0))⟩)
    (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 0)
    (fun _ _ => ⟨.pure _ 0, .pure _ 0⟩)
  exact ⟨hzk, hpok, hadp⟩

private def miniIOPFam (n : ℕ) : PublicCoinIOP 1 0 Bool Bool Bool (Fin (2 ^ n)) where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x chals ans := x && (ans == [true] || chals ⟨0, by decide⟩ == 0)

private def miniGoodStepFam (n : ℕ) (_x : Bool) (_pref : List (OracleTable 0 Bool × Fin (2 ^ n)))
    (π : OracleTable 0 Bool) (c : Fin (2 ^ n)) : Prop :=
  π ⟨0, by decide⟩ = false → c ≠ 0

private def miniDoomedFam (n : ℕ) (_x : Bool) (pref : List (OracleTable 0 Bool × Fin (2 ^ n))) :
    Prop :=
  ∀ p ∈ pref, p.1 ⟨0, by decide⟩ = false → p.2 ≠ 0

private theorem miniIOPFam_rbrKS (n : ℕ) :
    IOPRoundByRoundKnowledgeSoundness (miniIOPFam n) miniRel
      (fun _ oracles => oracles 0 ⟨0, by decide⟩) (miniDoomedFam n) (miniGoodStepFam n) where
  init_doomed _ _ h := False.elim (List.not_mem_nil h)
  step_doomed _ pref π c hd hg p hp := by
    rcases List.mem_append.mp hp with hp | hp
    · exact hd p hp
    · rcases List.mem_singleton.mp hp with rfl
      exact hg
  extract_of_doomed x oracles chals hd hacc := by
    have h0 := hd (oracles ⟨0, by decide⟩, chals ⟨0, by decide⟩)
      (List.mem_ofFn.mpr ⟨⟨0, by decide⟩, rfl⟩)
    simp only [iopVerify, miniIOPFam, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hacc
    rcases hacc with ⟨rfl, hc | hc⟩
    · refine ⟨rfl, ?_⟩
      simpa [iopAnswers, miniIOPFam] using hc
    · cases hb : oracles ⟨0, by decide⟩ ⟨0, by decide⟩
      · exact False.elim (h0 hb hc)
      · exact ⟨rfl, hb⟩

private theorem miniIOPFam_escape (n : ℕ) (x : Bool)
    (pref : List (OracleTable 0 Bool × Fin (2 ^ n))) (π : OracleTable 0 Bool)
    (_ : miniDoomedFam n x pref) :
    (PMF.uniformOfFintype (Fin (2 ^ n))).toOuterMeasure {c | ¬ miniGoodStepFam n x pref π c} ≤
      ((((2 ^ n : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  by_cases hπ : π ⟨0, by decide⟩ = false
  · have hπ' : π 0 = false := hπ
    have hset : {c : Fin (2 ^ n) | ¬ miniGoodStepFam n x pref π c} = ({0} : Set (Fin (2 ^ n))) := by
      ext c
      simp [miniGoodStepFam, hπ']
    rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    simp [ENNReal.coe_inv]
  · have hπ' : ¬ π 0 = false := hπ
    have hset : {c : Fin (2 ^ n) | ¬ miniGoodStepFam n x pref π c} = ∅ := by
      ext c
      simp [miniGoodStepFam, hπ']
    simp [hset]

/-- Asymptotic `Negligible` BCS ROM soundness and straight-line knowledge soundness recovery via
`bcsROMSoundness_of_within` and `bcsROMKnowledgeSoundness_of_within` for `(miniIOPFam n, σ = n)`.
-/
theorem bcs_asymptotic_recovery :
    (Negligible fun n => Game.succProbability (bcsSoundnessGame (miniIOPFam n) encBitSym
      {x | ∃ w, miniRel x w}
      (pure (false, { roots := fun _ => [], openings := [⟨false, []⟩] })) n)) ∧
      (Negligible fun n => Game.succProbability (bcsKnowledgeSoundnessGame (miniIOPFam n)
        miniRel (fun _ oracles => oracles 0 ⟨0, by decide⟩) encBitSym decBitSym false
        (pure (false, { roots := fun _ => [], openings := [⟨false, []⟩] })) n)) := by
  have h2 : Negligible fun n => (((2 ^ n : ℕ) : ℝ≥0)⁻¹) :=
    negligible_inv_pow (by decide : 1 < 2)
  have hC : Negligible fun n => ((Fintype.card (Fin (2 ^ n)) : ℝ≥0)⁻¹) := by
    simpa only [Fintype.card_fin] using h2
  have hsWithin := bcsROMSoundness_within miniIOPFam (fun _ => {x | ∃ w, miniRel x w})
    (fun n x pref => x ∉ {x | ∃ w, miniRel x w} ∧ miniDoomedFam n x pref) miniGoodStepFam
    (fun n => (miniIOPFam_rbrKS n).toRoundByRoundSoundness) (fun n => ((2 ^ n : ℕ) : ℝ≥0)⁻¹)
    (fun n x _ pref π hd => miniIOPFam_escape n x pref π hd.2) (fun _ => encBitSym)
    (fun _ => decBitSym) (fun _ => decBitSym_encBitSym) (fun _ => false) id
  have hkWithin := bcsROMKnowledgeSoundness_within miniIOPFam (fun _ => miniRel)
    (fun _ _ oracles => oracles 0 ⟨0, by decide⟩) miniDoomedFam miniGoodStepFam
    miniIOPFam_rbrKS (fun n => ((2 ^ n : ℕ) : ℝ≥0)⁻¹) miniIOPFam_escape
    (fun _ => encBitSym) (fun _ => decBitSym) (fun _ => decBitSym_encBitSym) (fun _ => false) id
  have hQ : ∀ n, WithinBCSProverQueries miniIOPFam (fun _ => encBitSym) n ⟨0, 0, 1⟩
      (fun m => pure (false, { roots := fun _ => [], openings := [⟨false, []⟩] })) := by
    intro n
    refine ⟨.pure _ 0, .pure _ 0, fun x prf hmem => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_supportWith_pure hmem)
    exact isCostBounded_bcsMTCost_bcsVerifyROM (miniIOPFam n) encBitSym false _
  exact ⟨bcsROMSoundness_of_within hsWithin h2 hC h2 (PolynomiallyBounded.const 0)
      (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 1) hQ,
    bcsROMKnowledgeSoundness_of_within hkWithin h2 hC h2 (PolynomiallyBounded.const 0)
      (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 1) hQ⟩

private noncomputable def zeroForkForger :
    Forger (ZMod 17) Bool (ZMod 17 × ZMod 17) (Bool × ZMod 17) (ZMod 17) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := pure (false, (1, 0))

/-- Concrete instantiation of `fiatShamir_eufCma_le_of_fork` on `schnorr17` with `ε_fork = 0`,
yielding `Game.succProbability ≤ 1 / 17`. -/
example :
    Game.succProbability (ROMSignature.eufCmaGame
      (fiatShamir (Function.Embedding.refl (Bool × ZMod 17)) schnorr17
        (PMF.pure ((0, 0) : ZMod 17 × ZMod 17)))
      zeroForkForger) ≤ (17 : ℝ≥0)⁻¹ := by
  have hfork :
      (Forking.fork
        ((PMF.pure ((0, 0) : ZMod 17 × ZMod 17)).bind fun key =>
          FiatShamir.coins schnorr17Sim zeroForkForger 0 key.2)
        (forkingAlgorithm (Classical.arbitrary (ZMod 17)) (0 + 1)
          (FiatShamir.forkingProgram (Function.Embedding.refl _) schnorr17 zeroForkForger))).map
          Option.isSome true ≤ (0 : ℝ≥0∞) := by
    rw [nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
    intro hmem
    obtain ⟨opt, hopt, hc⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hmem
    rcases opt with _ | ⟨j, p1, p2⟩
    · simp at hc
    · obtain ⟨s, hs, h, _, _, _, hout, _, hj, _, _, _, _⟩ := mem_support_fork hopt
      simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, FiatShamir.coins,
        PMF.mem_support_bind_iff] at hs
      rcases hs with ⟨_, _, a, -, hseq⟩
      rw [PMF.monad_pure_eq_pure, _root_.PMF.mem_support_pure_iff] at hseq
      subst hseq
      simp only [FiatShamir.forkingProgram, ForkingReduction.program, zeroForkForger,
        interpret_pure, StateT.run_pure, ForkingReduction.finish, List.lookup,
        OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
        OracleComp.runWithAnswers_map_query, ForkingReduction.verdict, FiatShamir.check] at hout
      rw [hout] at hj
      have hbad : schnorr17.verify 0 1 (h 0) 0 = false := by
        rw [Bool.eq_false_iff]
        change ¬ schnorr17.Accepts 0 1 (h 0) 0
        rw [schnorr_accepts_iff]
        simp
      simp [forkNamedPosition, hbad] at hj
  have hbound := fiatShamir_eufCma_le_of_fork (Function.Embedding.refl (Bool × ZMod 17))
    (keyGen := PMF.pure ((0, 0) : ZMod 17 × ZMod 17))
    (R := fun α u => α • (1 : ZMod 17) = u) (simulate := schnorr17Sim)
    (simulate' := schnorr17Sim) (δ := (17 : ℝ≥0)⁻¹) (δsim := 0) (ε_fork := 0)
    (fun _ h => by simp only [PMF.mem_support_pure_iff] at h; subst h; simp)
    schnorr_specialHVZK
    (fun _ _ => CloseTo.refl _)
    (fun _ _ t => schnorr_unpredictableCommitments (ι := z17Emb)
      (by decide : (1 : ZMod 17) ≠ 0) 0 0 (by simp) t)
    zeroForkForger (Qs := 0) (Qro := 0) (fun _ _ => ⟨.pure _ 0, .pure _ 0⟩) hfork
  simpa [fiatShamirConcreteError] using hbound

/-- Tight non-vacuity check on `fiatShamirNIZKPokGame` over `schnorr17Prod.parallelRepetition 4` at
false statement `(0, 1)`: the `0`-query prover outputting `(0, 0)` succeeds iff all 4 challenges
equal `0`, so its success probability is strictly positive (`> 0`) and at most `1 / 17 ^ 4`. -/
example :
    let A : NIZKProver (ZMod 17 × ZMod 17) (Fin 4 → ZMod 17 × ZMod 17)
        (Fin 4 → ZMod 17) (Fin 4 → ZMod 17) :=
      ⟨Unit, PMF.pure (), fun _ _ => pure (fun _ => (0, 0), fun _ => 0)⟩
    0 < Game.succProbability (fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition 4) A (0, 1)) ∧
      Game.succProbability (fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition 4) A (0, 1)) ≤
        1 / ((17 ^ 4 : ℕ) : ℝ≥0) := by
  intro A
  have hfalse : ∀ α : ZMod 17, ¬ (α • ((1, 0) : ZMod 17 × ZMod 17) = (0, 1)) := by
    intro α h
    have h0 := congrArg Prod.snd h
    simp at h0
  have hle : Game.succProbability
      (fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition 4) A (0, 1)) ≤
      1 / ((17 ^ 4 : ℕ) : ℝ≥0) := by
    have h := succProbability_fiatShamirNIZKPokGame_le_of_false
      (parallelRepetition_specialSoundness (k := 4) (schnorr_specialSoundness (ι := z17Emb)))
      hfalse A (Qro := 0) (fun _ => .pure _ 0)
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
    exact NNReal.coe_le_coe.mp (by push_cast at h ⊢; simpa using h)
  have hpos : 0 < Game.succProbability
      (fiatShamirNIZKPokGame (schnorr17Prod.parallelRepetition 4) A (0, 1)) := by
    rw [Game.succProbability, ENNReal.toNNReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr (ne_eq _ _ |>.mpr ?_), lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _)⟩
    rw [PMF.apply_eq_zero_iff, not_not]
    simp only [fiatShamirNIZKPokGame, fiatShamirNIZKVerify, A, ROMSignature.oracle, interp_norm,
      pmf_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map,
      PMF.pure_bind, PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff]
    refine ⟨((fun _ => 0 : Fin 4 → ZMod 17), [(((0, 1), fun _ => (0, 0)), fun _ => 0)]),
      ?_, ?_⟩
    · change ((fun _ : Fin 4 => (0 : ZMod 17)), _) ∈
        (memoize (fun _ => PMF.uniformOfFintype (Fin 4 → ZMod 17))
          ((0, 1), fun _ => (0, 0)) []).support
      rw [memoize_of_none _ _ _ rfl]
      simp
    · change schnorr17Prod.Accepts (0, 1) (0, 0) 0 0
      rw [schnorr_accepts_iff]
      simp [Prod.zero_eq_mk]
  exact ⟨hpos, hle⟩

/-- Nontrivial `x = true` BCS checks: `miniIOP` satisfies `IOPCompleteness` (giving honest ROM
completeness `PMF.pure true`), and a `true`-statement cheater `miniCheaterTrue` opening a dummy
`false` leaf satisfies the concrete knowledge-soundness bound `< 1 / 16`. -/
private noncomputable def miniCheaterTrue :
    OracleComp (BCSROMSpec Bool (Fin 64)) (Bool × BCSProof 1 Bool) := do
  let rt ← OracleComp.liftLeft (spec₂ := BCSFSSpec Bool (Fin 64))
    (OracleComp.query (spec := MerkleHashSpec) (encBitSym false))
  return (true, { roots := fun _ => rt, openings := [⟨false, []⟩] })

private theorem miniCheaterTrue_queries :
    WithinBCSProverQueries (fun _ => miniIOP) (fun _ => encBitSym) 0 ⟨0, 1, 1⟩
      (fun _ => miniCheaterTrue) := by
  refine ⟨?_, ?_, fun x prf hmem => ?_⟩
  · exact (IsCostBounded.query (spec := BCSROMSpec Bool (Fin 64))
      (Sum.inl (encBitSym false))).bind fun _ => .pure _ 0
  · exact (IsCostBounded.query (spec := BCSROMSpec Bool (Fin 64))
      (Sum.inl (encBitSym false))).bind fun _ => .pure _ 0
  · simp only [miniCheaterTrue, OracleComp.liftLeft, mem_supportWith_bind_iff] at hmem
    rcases hmem with ⟨_, _, hr⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_supportWith_pure hr)
    exact isCostBounded_bcsMTCost_bcsVerifyROM miniIOP encBitSym true _

example :
    bcsHonestROMGame miniIOP encBitSym true true 16 = PMF.pure true ∧
      Game.succProbability (bcsKnowledgeSoundnessGame miniIOP miniRel
        (fun _ oracles => oracles 0 ⟨0, by decide⟩) encBitSym decBitSym false
        miniCheaterTrue 16) < 1 / 16 := by
  have hcomp : IOPCompleteness miniIOP miniRel := by
    intro x w hx chals
    rcases hx with ⟨rfl, rfl⟩
    simp [iopVerify, iopAnswers, iopProverOracles, miniIOP]
  have hhonest := bcsHonestROMGame_eq_pure_true hcomp encBitSym (⟨rfl, rfl⟩ : miniRel true true) 16
  have hk := miniIOP_bcsKnowledgeSoundness_within
  rw [Game.indistinguishableWithin_pure_false_iff] at hk
  have hk' := hk 0 ⟨0, 1, 1⟩ (fun _ => miniCheaterTrue) miniCheaterTrue_queries
  have herr : bcsROMError 1 16 64 0 (1 + 1) (1 / 64) < 1 / 16 := by
    rw [← NNReal.coe_lt_coe]; unfold bcsROMError; norm_num
  exact ⟨hhonest, hk'.trans_lt herr⟩

end CslibFrontierTests.Crypto.ConcreteFiatShamirBCS
