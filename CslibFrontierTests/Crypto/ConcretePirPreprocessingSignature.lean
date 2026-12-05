/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Concrete
public import CslibFrontier.Crypto.Protocols.Signature.OneMoreConcrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Concrete tests for preprocessing PIR and one-more / lazy-ROM signature bounds

Exercises `CslibFrontier/Crypto/Protocols/PIR/Preprocessing/Concrete.lean` and
`CslibFrontier/Crypto/Protocols/Signature/OneMoreConcrete.lean` on concrete finite instances:
* 1-bit `Bool` preprocessing and adaptive query closeness
  (`indistinguishableWithin_adaptiveRealGame_of_closeTo`,
  `indistinguishableWithin_ofSeed_closeTo`);
* regular-hint Plinko stability (`indistinguishableWithin_plinkoApproxScheme_of_closeTo`,
  `c = 2, w = 2`);
* Piano table-seed reduction (`pianoWithTables_privacyAdvantage_le_of_reduction_le`,
  `M₁ = 1, M₂ = 1`);
* multi-target to single-target reduction (`multiTarget_succWithin_of_target`), zero-query
  one-more reduction (`succProbability_oneMoreExperiment_zero_le_multiTarget`), and `1`-query
  collision lower bound (`not_succWithin_oneMoreGame_of_collisionAttack`);
* concrete lazy random-oracle unforgeability (`ROMSignature.succProbability_ufCma0Game_le`,
  `ROMSignature.succProbability_sufCma0Game_le`, `ROMSignature.succWithin_ufCma0Game`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcretePirPreprocessingSignature

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

section PIRTests

open Cslib.Crypto.Protocols.PIR.Preprocessing

/-- Uniform 1-bit `Bool` PIR toy scheme whose query output is uniform on `Bool`. -/
@[expose] noncomputable def toyIdealScheme : Scheme Unit Bool Bool Bool Bool where
  preprocess _ := ProbComp.uniform Bool
  query _ _ := do
    let r ← ProbComp.uniform Bool
    pure (r, r)
  answer _ q := q
  reconstruct _ a := a
  refresh h _ _ _ := pure h

/-- Biased `Bool` sampler returning `true` with probability `1/4` and `false` with `3/4`. -/
@[expose] noncomputable def quarterTrueBool : ProbComp Bool := do
  let x ← ProbComp.uniform (Fin 4)
  pure (decide (x.val = 0))

/-- Toy `Bool` PIR scheme using `quarterTrueBool` in preprocessing. -/
@[expose] noncomputable def toyBiasedScheme : Scheme Unit Bool Bool Bool Bool :=
  toyIdealScheme.ofSeed quarterTrueBool (fun _ b => b)

theorem toyIdealScheme_private : toyIdealScheme.IsPerfectlyPrivateWith (ProbComp.uniform Bool) := by
  intro St adv db k st₀
  have hfrom : ∀ (h : Bool) (st : St),
      ProbComp.eval (toyIdealScheme.realAdaptiveFrom adv k h st) =
        ProbComp.eval (idealAdaptiveView (ProbComp.uniform Bool) adv k st) := by
    intro h st
    induction k generalizing h st with
    | zero => rfl
    | succ k ih =>
      simp only [Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep, idealAdaptiveView,
        idealAdaptiveStep, toyIdealScheme, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      refine congr_arg (PMF.bind (ProbComp.eval (adv.chooseQuery st))) (funext fun p => ?_)
      refine congr_arg (PMF.bind (ProbComp.eval (ProbComp.uniform Bool))) (funext fun r => ?_)
      exact congr_arg (PMF.bind (ProbComp.eval (adv.onQuery p.1 r))) (funext fun a => ih h a.1)
  simp only [Scheme.realAdaptiveView, ProbComp.eval_bind, toyIdealScheme]
  trans (ProbComp.eval (ProbComp.uniform Bool)).bind fun _ =>
      ProbComp.eval (idealAdaptiveView (ProbComp.uniform Bool) adv k st₀)
  · exact congr_arg (PMF.bind (ProbComp.eval (ProbComp.uniform Bool))) (funext fun h => hfrom h st₀)
  · simp [PMF.bind_const]

theorem closeTo_quarterTrueBool :
    CloseTo (ProbComp.eval quarterTrueBool) (PMF.uniformOfFintype Bool) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_bool]
  have h4 : ((4 : ℝ≥0∞)⁻¹) = (((1 / 4 : ℝ≥0) : ℝ≥0∞)) := by
    rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_inv (by norm_num),
      ENNReal.coe_inj]
    norm_num
  have h2 : ((2 : ℝ≥0∞)⁻¹) = (((1 / 2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_inv (by norm_num),
      ENNReal.coe_inj]
    norm_num
  have hpT : ProbComp.eval quarterTrueBool true = (((1 / 4 : ℝ≥0) : ℝ≥0∞)) := by
    simp only [quarterTrueBool, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin,
      Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [show (3 : Fin 4).val = 3 from rfl]
    simp only [decide_true, decide_false, Nat.reduceEqDiff, Bool.true_eq_false, ↓reduceIte,
      mul_one, mul_zero, add_zero, Nat.cast_ofNat]
    exact h4
  have hpF : ProbComp.eval quarterTrueBool false = (((3 / 4 : ℝ≥0) : ℝ≥0∞)) := by
    simp only [quarterTrueBool, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin,
      Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [show (3 : Fin 4).val = 3 from rfl]
    simp only [decide_true, decide_false, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte,
      mul_zero, mul_one, zero_add, Nat.cast_ofNat]
    rw [h4, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  have huT : PMF.uniformOfFintype Bool true = (((1 / 2 : ℝ≥0) : ℝ≥0∞)) := by
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    exact h2
  have huF : PMF.uniformOfFintype Bool false = (((1 / 2 : ℝ≥0) : ℝ≥0∞)) := by
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    exact h2
  have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  rw [hpT, hpF, huT, huF, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, tsub_eq_zero_of_le hle, zero_add, tsub_le_iff_right, ← NNReal.coe_le_coe]
  push_cast
  norm_num

theorem toyBiasedScheme_indistinguishable :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun _ => toyBiasedScheme)
      (adaptiveIdealGame fun _ => ProbComp.uniform Bool)
      AdaptivePrivacyAdversary.WithinQueries (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hpriv : ∀ _ : ℕ,
      (toyIdealScheme.ofSeed (ProbComp.uniform Bool) (fun _ b => b)).IsPerfectlyPrivateWith
        (ProbComp.uniform Bool) := fun _ => toyIdealScheme_private
  exact indistinguishableWithin_ofSeed_closeTo (fun _ => toyIdealScheme)
    (fun _ => quarterTrueBool) (fun _ => ProbComp.uniform Bool) (fun _ _ b => b)
    (fun _ => ProbComp.uniform Bool) (fun _ => 1 / 4) hpriv
    (fun _ => by simpa [ProbComp.eval_uniform] using closeTo_quarterTrueBool)

local instance : Fact (Even 2) := ⟨by decide⟩

/-- Conditioned-uniform sampler for Plinko parameters `c = 2, w = 2`. -/
@[expose] noncomputable def plinkoExactDist (x : Fin 2 × Fin 2) :
    ProbComp (Plinko.RegBlocksContaining 2 x.1 × Plinko.OffsetsContaining 2 2 x) := do
  let P ← ProbComp.uniform (Plinko.RegBlocksContaining 2 x.1)
  let o ← ProbComp.uniform (Plinko.OffsetsContaining 2 2 x)
  pure (P, o)

theorem plinkoExact_indistinguishable :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun _ => plinkoApproxScheme 2 2 plinkoExactDist)
      (adaptiveIdealGame fun _ => Plinko.plinkoSim 2 2)
      AdaptivePrivacyAdversary.WithinQueries (fun _ _ => 0) := by
  have hmain := indistinguishableWithin_plinkoApproxScheme_of_closeTo 2 2
    (fun _ => plinkoExactDist) (fun _ => 0) fun _ x => by
      simp only [plinkoExactDist, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      have hprod :
          ((PMF.uniformOfFintype (Plinko.RegBlocksContaining 2 x.1)).bind fun P =>
            (PMF.uniformOfFintype (Plinko.OffsetsContaining 2 2 x)).bind fun o =>
              PMF.pure (P, o)) =
          (PMF.uniformOfFintype (Plinko.RegBlocksContaining 2 x.1 ×
            Plinko.OffsetsContaining 2 2 x)).bind fun po => PMF.pure po :=
        (Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv
          (Equiv.refl (Plinko.RegBlocksContaining 2 x.1 × Plinko.OffsetsContaining 2 2 x))
          (fun po => PMF.pure po))
      rw [hprod, PMF.bind_pure]
      exact CloseTo.refl _
  intro n q advBundle hq
  simpa using hmain n q advBundle hq

theorem pianoUniform_indistinguishable :
    ∀ (db : ∀ _ : ℕ, Fin 2 × Fin 2 → Bool) (St : ℕ → Type)
      (adv : ∀ n, AdaptiveServer (Fin 2 × Fin 2) (Fin 2 → Fin 2) Bool (St n))
      (finalize : ∀ n, St n → Bool) (k : ℕ → ℕ) (st₀ : ∀ n, St n)
      (n : ℕ),
      (pianoWithTables 1 1 (Fin 2) (Fin 2)
          (uniformPianoTable 1 1 (Fin 2) (Fin 2))).privacyAdvantage
        (ProbComp.uniform (Fin 2 → Fin 2)) (adv n) (finalize n) (db n) (k n) (st₀ n) ≤ 0 := by
  intro db St adv finalize k st₀ n
  exact pianoWithTables_privacyAdvantage_le_of_reduction_le
    (fun _ => 1) (fun _ => 1) (fun _ => Fin 2) (fun _ => Fin 2)
    (fun _ => uniformPianoTable 1 1 (Fin 2) (Fin 2))
    (fun _ (_ : ℕ) => True) (fun _ _ => 0)
    db St adv finalize k st₀
    (fun _ _ _ => by simp)
    n 0 trivial

end PIRTests

section SignatureTests

open Cslib.Crypto.Signature

/-- Injective-verification toy signature scheme on `Fin 3` (`sign` returns `m`, `verify` checks
`m = s`). -/
@[expose] noncomputable def toySigScheme : Scheme Unit Unit (Fin 3) (Fin 3) where
  keyGen := pure ((), ())
  sign _ m := pure m
  verify _ m s := decide (m = s)

theorem toySigScheme_functional :
    ∀ pk y z s, toySigScheme.verify pk y s = true → toySigScheme.verify pk z s = true → y = z := by
  intro _ y z s hy hz
  simp only [toySigScheme, decide_eq_true_eq] at hy hz
  exact hy.trans hz.symm

theorem toySigScheme_signingCorrectness :
    Experiment.succProbability
        (signingCorrectnessExperiment toySigScheme (fun _ => ProbComp.uniform (Fin 3))) = 1 := by
  simp only [Experiment.succProbability, Game.succProbability, signingCorrectnessExperiment,
    toySigScheme, ProbComp.eval_pure, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.pure_bind]
  rw [show ((PMF.uniformOfFintype (Fin 3)).bind fun _ => PMF.pure (decide True)) =
      PMF.pure true from by simp only [decide_true, PMF.bind_const]]
  simp

theorem toySigScheme_collision_refutation :
    ¬ Game.SuccWithin (oneMoreGame toySigScheme (fun _ => ProbComp.uniform (Fin 2 → Fin 3)) 1)
        WithinOneMoreQueries (fun _ _ => 1 / 4) := by
  refine not_succWithin_oneMoreGame_of_collisionAttack toySigScheme toySigScheme_functional
    (n := 0) ?_
  rw [toySigScheme_signingCorrectness, mul_one, Fintype.card_fin]
  norm_num

theorem toySigScheme_zero_query_multiTarget
    (A : Unit → (Fin 2 → Fin 3) →
      Cslib.ProbOracleComp (fun _ : Fin 3 => Fin 3) (List (PreimageClaim 2 (Fin 3))))
    (hzero : WithinOneMoreQueries 0 0 A) :
    Experiment.succProbability
        (oneMoreExperiment toySigScheme (fun _ => ProbComp.uniform (Fin 2 → Fin 3)) 0 A) ≤
      Experiment.succProbability
        (multiTargetExperiment toySigScheme (fun _ => ProbComp.uniform (Fin 2 → Fin 3))
          (zeroQueryToMultiTarget A)) :=
  succProbability_oneMoreExperiment_zero_le_multiTarget toySigScheme
    (fun _ => ProbComp.uniform (Fin 2 → Fin 3)) A hzero

theorem toySigScheme_multiTarget_transfer
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.SuccWithin
      (fun A _ =>
        ProbComp.eval (targetExperiment toySigScheme (fun _ => ProbComp.uniform (Fin 3)) A))
      (fun _ _ _ => True) ε) :
    Game.SuccWithin
      (fun A _ => ProbComp.eval
        (multiTargetExperiment toySigScheme (fun _ => ProbComp.uniform (Fin 2 → Fin 3)) A))
      (fun _ _ _ => True) (fun n r => 2 * ε n r) :=
  multiTarget_succWithin_of_target (N := 2) toySigScheme (fun _ r => r) (fun _ _ _ _ => trivial)
    hsec

end SignatureTests

section ROMSignatureTests

open Cslib.Crypto.Protocols.ROMSignature

/-- Toy random-oracle signature scheme over `M = Fin 2`, `Sig = Fin 2`, `Digest = Fin 4` whose
verifier checks `H(msg, sig) = (msg + sig) mod 4`. -/
@[expose] noncomputable def toyROMScheme :
    Scheme Unit Unit (Fin 2) (Fin 2) (Fin 2 × Fin 2) (Fin 4) where
  keyGen := PMF.pure ((), ())
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign _ m _ := do
    let c ← Cslib.OracleComp.query (m, m)
    pure (if c.val % 2 = 0 then m else m + 1)
  verify _ m s :=
    (fun c : Fin 4 => decide (c.val = (m.val + s.val) % 4)) <$> Cslib.OracleComp.query (m, s)

open Classical in
theorem toyROMScheme_ver_card_le_one (_pk : Unit) (q : Fin 2 × Fin 2) :
    (Finset.univ.filter (fun c : Fin 4 =>
      ∃ msg sig : Fin 2, (msg, sig) = q ∧ decide (c.val = (msg.val + sig.val) % 4) = true)).card ≤
      1 := by
  rcases q with ⟨m, s⟩
  have hsub :
      (Finset.univ.filter (fun c : Fin 4 =>
        ∃ msg sig : Fin 2,
          (msg, sig) = (m, s) ∧ decide (c.val = (msg.val + sig.val) % 4) = true)) ⊆
        Finset.univ.filter (fun c : Fin 4 => decide (c.val = (m.val + s.val) % 4) = true) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hc ⊢
    rcases hc with ⟨msg, sig, ⟨rfl, rfl⟩, h⟩
    exact h
  refine (Finset.card_le_card hsub).trans ?_
  fin_cases m <;> fin_cases s <;> decide

theorem toyROMScheme_ufCma0_le (forger : Forger Unit (Fin 2) (Fin 2) (Fin 2 × Fin 2) (Fin 4))
    (hcb : forger.CallBounded 0 1) :
    Game.succProbability (ufCma0Game toyROMScheme forger) ≤ (2 : ℝ≥0) / 4 := by
  have h := succProbability_ufCma0Game_le toyROMScheme (fun _ m s => (m, s))
    (fun _ m s c => decide (c.val = (m.val + s.val) % 4)) (fun _ _ _ => rfl) 1
    (fun pk q => by convert toyROMScheme_ver_card_le_one pk q) forger 1 hcb
  simpa using h

theorem toyROMScheme_sufCma0_le (forger : Forger Unit (Fin 2) (Fin 2) (Fin 2 × Fin 2) (Fin 4))
    (hcb : forger.CallBounded 0 1) :
    Game.succProbability (sufCma0Game toyROMScheme forger) ≤ (2 : ℝ≥0) / 4 := by
  have h := succProbability_sufCma0Game_le toyROMScheme (fun _ m s => (m, s))
    (fun _ m s c => decide (c.val = (m.val + s.val) % 4)) (fun _ _ _ => rfl) 1
    (fun pk q => by convert toyROMScheme_ver_card_le_one pk q) forger 1 hcb
  simpa using h

theorem toyROMScheme_succWithin_ufCma0 :
    Game.SuccWithin (fun forger _ => ufCma0Game toyROMScheme forger)
      (fun _ hashes forger => forger.CallBounded 0 hashes)
      (fun _ hashes => (((hashes + 1) * 1 : ℕ) : ℝ≥0) / Fintype.card (Fin 4)) :=
  succWithin_ufCma0Game toyROMScheme (fun _ m s => (m, s))
    (fun _ m s c => decide (c.val = (m.val + s.val) % 4)) (fun _ _ _ => rfl) 1
    (fun pk q => by convert toyROMScheme_ver_card_le_one pk q)

end ROMSignatureTests

end CslibFrontierTests.Crypto.ConcretePirPreprocessingSignature
