/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete
import CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete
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
      (WithinNIZKCalls (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17))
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
      (WithinBCSProverQueries miniIOP encBitSym)
      (fun _ (b : BCSProverBudget) =>
        bcsROMError 1 16 64 b.fsQueries (b.mtQueries + b.verQueries) (1 / 64)) := by
  intro n b P hP
  have h := bcsROMSoundness_within miniIOP {x | ∃ w, miniRel x w}
    (fun x pref => x ∉ {x | ∃ w, miniRel x w} ∧ miniDoomed x pref) miniGoodStep
    miniIOP_rbrKS.toRoundByRoundSoundness (fun _ => 1 / 64)
    (fun _ x _ pref π hd => miniIOP_escape x pref π hd.2) encBitSym decBitSym decBitSym_encBitSym
    false (fun _ => 16) n b P hP
  simpa only [Fintype.card_fin] using h

theorem miniIOP_bcsKnowledgeSoundness_within :
    Game.IndistinguishableWithin
      (fun P n => bcsKnowledgeSoundnessGame miniIOP miniRel
        (fun _ oracles => oracles 0 ⟨0, by decide⟩) encBitSym decBitSym false (P n) 16)
      (fun _ _ => PMF.pure false)
      (WithinBCSProverQueries miniIOP encBitSym)
      (fun _ (b : BCSProverBudget) =>
        bcsROMError 1 16 64 b.fsQueries (b.mtQueries + b.verQueries) (1 / 64)) := by
  intro n b P hP
  have h := bcsROMKnowledgeSoundness_within miniIOP miniRel
    (fun _ oracles => oracles 0 ⟨0, by decide⟩) miniDoomed miniGoodStep
    miniIOP_rbrKS (fun _ => 1 / 64) (fun _ x pref π hd => miniIOP_escape x pref π hd)
    encBitSym decBitSym decBitSym_encBitSym false (fun _ => 16) n b P hP
  simpa only [Fintype.card_fin] using h

/-- Concrete non-vacuity check on `miniIOP`: an honest-looking `0`-query prover claiming `false`
has soundness and knowledge-soundness failure probability at most `bcsROMError 1 16 64 0 1 (1/64)`
which evaluates strictly below `1 / 16 < 1`. -/
private noncomputable def miniCheater :
    OracleComp (BCSROMSpec Bool (Fin 64)) (Bool × BCSProof 1 Bool) :=
  pure (false, { roots := fun _ => [], openings := [⟨false, []⟩] })

private theorem miniCheater_queries :
    WithinBCSProverQueries miniIOP encBitSym 0 ⟨0, 0, 1⟩ (fun _ => miniCheater) := by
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

end CslibFrontierTests.Crypto.ConcreteFiatShamirBCS
