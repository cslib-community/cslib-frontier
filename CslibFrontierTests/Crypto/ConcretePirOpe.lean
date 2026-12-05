/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (test)
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.ObliviousPolyEval.Concrete
import CslibFrontier.Crypto.Protocols.PIR.Concrete
import Mathlib.Data.ZMod.Basic

/-!
# Checked tests for game-level security, CloseTo, preprocessing, and PIR/OPE lower bounds

Exercises `CslibFrontier.Crypto.Protocols.ObliviousPolyEval.Concrete` and
`CslibFrontier.Crypto.Protocols.PIR.Concrete` with explicit halting Turing-machine view
distinguishers (`WithinViewTime`), statistical perturbation bounds, exact `advantage = 1` attacks,
and storage/depth/collusion impossibilities.
-/

namespace Cslib.Tests.ConcretePirOpe

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Probability
open Cslib.Crypto.Protocols.ObliviousPolyEval
open Cslib.Crypto.Protocols.PIR
open Cslib.Crypto.Protocols.SecretSharing
open Turing.MultiTapeTM
open scoped ENNReal NNReal

section WordTimeHelper

/-- Canonical injective encoding of any finite observation type into `List Bool` via
`Fintype.equivFin` and unary integers. -/
noncomputable def encFinite {V : Type} [Fintype V] : V ↪ List Bool :=
  ((Fintype.equivFin V).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩).trans encUnary

/-- Concrete halting Turing-machine step-budget predicate for distinguishers receiving an encoded
observation `enc v`: at parameter `n`, every `adv k` is realized by a uniform halting machine
running in `T k` steps with `T n ≤ t`. -/
def WithinViewTime {V : Type} (enc : V ↪ List Bool) (n t : ℕ)
    (adv : ℕ → V → ProbComp Bool) : Prop :=
  ∃ T : ℕ → ℕ, T n ≤ t ∧ ∀ k, ComputesInTimeOn enc encBool (fun _ => T k) (adv k)

/-- Every deterministic finite-domain distinguisher `d : V → Bool` satisfies `WithinViewTime enc` at
an explicit constant halting step bound `c : ℕ`. -/
theorem withinViewTime_of_finite {V : Type} [Finite V] (enc : V ↪ List Bool)
    (adv : ℕ → V → ProbComp Bool) (d : V → Bool) (h : ∀ k v, adv k v = pure (d v)) :
    ∃ c : ℕ, ∀ n, WithinViewTime enc n c adv := by
  obtain ⟨c, hc⟩ :=
    computableInTimeAndSpace_of_finite (encIn := enc) (encOut := encBool) d
  exact ⟨c, fun _ => ⟨fun _ => c, le_rfl, fun k =>
    hc.computesInTimeOn.congr fun v => congrArg ProbComp.eval (h k v).symm⟩⟩

end WordTimeHelper

section ObliviousPolyEvalTests

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Distinct nonzero evaluation points `(1, 2, 3)` in `ZMod 7`. -/
def opePts : Fin 3 → ZMod 7 := fun i => (i.val + 1 : ℕ)

theorem opePts_injective : Function.Injective opePts := by
  decide

/-- Shamir parameters over `ZMod 7` with threshold `1` and 3 parties. -/
def paramsZMod7 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := fun i => (i.val + 1 : ℕ)
  point_injective := by decide
  point_nonzero := by decide

/-- Degree-2 test polynomial `X^2` over `ZMod 7`. -/
noncomputable def opeP1 : Polynomial (ZMod 7) := Polynomial.X ^ 2

/-- Constant zero test polynomial over `ZMod 7`, matching `opeP1` at `S(0) = 0`. -/
noncomputable def opeP2 : Polynomial (ZMod 7) := 0

/-- Receiver evaluation polynomial `X` over `ZMod 7`. -/
noncomputable def opeS : Polynomial (ZMod 7) := Polynomial.X

theorem ope_same_output : opeP1.eval (opeS.eval 0) = opeP2.eval (opeS.eval 0) := by
  simp [opeP1, opeP2, opeS]

theorem ope_comp1_eq : opeP1.comp opeS = Polynomial.X ^ 2 := by
  simp [opeP1, opeS]

theorem ope_comp2_eq : opeP2.comp opeS = 0 := by
  simp [opeP2, opeS]

/-- Positive exact (`ε = 0`) concrete simulation of OPE sender evaluation views over `ZMod 7` at
mask degree `dR = 2` against all halting `WithinViewTime` adversaries. -/
theorem ope_senderEval_exact_withinViewTime :
    Game.IndistinguishableWithin
      (senderEvalGame 2 (PMF.uniformOfFintype (Fin 2 → ZMod 7)) opePts opeP1 opeS)
      (senderEvalSimGame 2 opePts (opeP1.eval (opeS.eval 0)))
      (WithinViewTime (encFinite (V := Fin 3 → ZMod 7))) (fun _ _ => 0) := by
  refine indistinguishableWithin_senderEvalGame opePts ?_ _
  rw [ope_comp1_eq, Polynomial.degree_X_pow]
  norm_num

/-- Biased `1 / 7`-spiked mask distribution on `Fin 2 → ZMod 7` satisfying `CloseTo ... (1 / 7)`. -/
noncomputable def biasedOpeMask : PMF (Fin 2 → ZMod 7) :=
  (PMF.uniformOfFintype (Fin 7)).bind fun k =>
    if k = 0 then PMF.pure 0 else PMF.uniformOfFintype (Fin 2 → ZMod 7)

theorem closeTo_biasedOpeMask :
    CloseTo biasedOpeMask (PMF.uniformOfFintype (Fin 2 → ZMod 7)) ((1 / 7 : ℝ≥0) : ℝ≥0∞) := by
  refine CloseTo.of_one_sub_mul_le fun r => ?_
  have hnn : (1 - (1 / 7 : ℝ≥0) : ℝ≥0) = 6 * 7⁻¹ := tsub_eq_of_eq_add_rev (by norm_num)
  have hcoeff : (1 - ((1 / 7 : ℝ≥0) : ℝ≥0∞)) = (6 : ℝ≥0∞) * (7 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hnn, ENNReal.coe_mul,
      ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  have hsum :
      ((1 - ((1 / 7 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) * PMF.uniformOfFintype (Fin 2 → ZMod 7) r =
        ∑ k ∈ (Finset.univ : Finset (Fin 7)).erase 0,
          (PMF.uniformOfFintype (Fin 7) k) *
            (if k = 0 then PMF.pure 0 r else PMF.uniformOfFintype (Fin 2 → ZMod 7) r) := by
    have hcongr :
        ∑ k ∈ (Finset.univ : Finset (Fin 7)).erase 0,
            (PMF.uniformOfFintype (Fin 7) k) *
              (if k = 0 then PMF.pure 0 r else PMF.uniformOfFintype (Fin 2 → ZMod 7) r) =
          ∑ _k ∈ (Finset.univ : Finset (Fin 7)).erase 0,
            (7 : ℝ≥0∞)⁻¹ * PMF.uniformOfFintype (Fin 2 → ZMod 7) r := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [Finset.ne_of_mem_erase hk, PMF.uniformOfFintype_apply]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin,
      nsmul_eq_mul, hcoeff]
    norm_num [mul_assoc]
  rw [hsum, biasedOpeMask, PMF.bind_apply, tsum_fintype]
  exact Finset.sum_le_sum_of_subset (Finset.erase_subset 0 Finset.univ)

/-- Concrete statistical `(t, 1 / 7)` OPE sender security under the `1 / 7`-biased mask. -/
theorem ope_senderEval_statistical_withinViewTime :
    Game.IndistinguishableWithin
      (senderEvalGame 2 biasedOpeMask opePts opeP1 opeS)
      (senderEvalSimGame 2 opePts (opeP1.eval (opeS.eval 0)))
      (WithinViewTime (encFinite (V := Fin 3 → ZMod 7))) (fun _ _ => (1 / 7 : ℝ≥0)) := by
  refine indistinguishableWithin_senderEvalGame_of_closeTo closeTo_biasedOpeMask opePts ?_ _
  rw [ope_comp1_eq, Polynomial.degree_X_pow]
  norm_num

/-- **Non-vacuity refutation (`dR = 1` vs degree 2):** Lagrange interpolation breaks `dR = 1` OPE
sender privacy with exact `advantage = 1`, yielding an explicit concrete Turing-machine time bound
`c` refuting `IndistinguishableWithin` at any `ε < 1`. -/
theorem ope_senderEval_insufficient_mask_break :
    Game.advantage
        (senderEvalGame 1 (PMF.uniformOfFintype (Fin 1 → ZMod 7)) opePts opeP1 opeS
          (lagrangeCoeffDistinguisher opePts 2 ((opeP1.comp opeS).coeff 2)) 0)
        (senderEvalGame 1 (PMF.uniformOfFintype (Fin 1 → ZMod 7)) opePts opeP2 opeS
          (lagrangeCoeffDistinguisher opePts 2 ((opeP1.comp opeS).coeff 2)) 0) = 1 ∧
      ∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
        ¬ Game.IndistinguishableWithin
            (senderEvalGame 1 (PMF.uniformOfFintype (Fin 1 → ZMod 7)) opePts opeP1 opeS)
            (senderEvalGame 1 (PMF.uniformOfFintype (Fin 1 → ZMod 7)) opePts opeP2 opeS)
            (WithinViewTime (encFinite (V := Fin 3 → ZMod 7))) ε := by
  have hm : (1 : ℕ) < 2 := by decide
  have hdeg₁ : ∀ r : Fin 1 → ZMod 7,
      (maskedCurve opeP1 (Polynomial.X * Shamir.Polynomial.tailPolynomial 1 r) opeS).degree <
        Fintype.card (Fin 3) := by
    intro r
    have hR :
        (Polynomial.X * Shamir.Polynomial.tailPolynomial 1 r : Polynomial (ZMod 7)).natDegree ≤
          1 := by
      have h0 := Shamir.Polynomial.natDegree_sharingPolynomial_le (0 : ZMod 7)
        (Shamir.Polynomial.tailPolynomial 1 r) (Shamir.Polynomial.tailPolynomial_degree_lt 1 r)
      simpa only [Shamir.Polynomial.sharingPolynomial, map_zero, zero_add] using h0
    have hnat : (maskedCurve opeP1 (Polynomial.X * Shamir.Polynomial.tailPolynomial 1 r)
        opeS).natDegree ≤ 2 := by
      refine natDegree_maskedCurve_le (dP := 2) (k := 1) (dR := 2) ?_ ?_ (hR.trans (by decide))
        (by decide) <;> simp [opeP1, opeS]
    simpa [Fintype.card_fin] using Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))
  have hdeg₂ : ∀ r : Fin 1 → ZMod 7,
      (maskedCurve opeP2 (Polynomial.X * Shamir.Polynomial.tailPolynomial 1 r) opeS).degree <
        Fintype.card (Fin 3) := by
    intro r
    have hR :
        (Polynomial.X * Shamir.Polynomial.tailPolynomial 1 r : Polynomial (ZMod 7)).natDegree ≤
          1 := by
      have h0 := Shamir.Polynomial.natDegree_sharingPolynomial_le (0 : ZMod 7)
        (Shamir.Polynomial.tailPolynomial 1 r) (Shamir.Polynomial.tailPolynomial_degree_lt 1 r)
      simpa only [Shamir.Polynomial.sharingPolynomial, map_zero, zero_add] using h0
    have hnat : (maskedCurve opeP2 (Polynomial.X * Shamir.Polynomial.tailPolynomial 1 r)
        opeS).natDegree ≤ 1 := by
      refine natDegree_maskedCurve_le (dP := 0) (k := 1) (dR := 1) ?_ ?_ hR (by decide)
      · simp [opeP2]
      · simp [opeS]
    have hlt :
        (maskedCurve opeP2 (Polynomial.X * Shamir.Polynomial.tailPolynomial 1 r) opeS).natDegree <
          Fintype.card (Fin 3) := by
      rw [Fintype.card_fin]
      exact hnat.trans_lt (by decide)
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
  have hne : (opeP1.comp opeS).coeff 2 ≠ (opeP2.comp opeS).coeff 2 := by
    rw [ope_comp1_eq, ope_comp2_eq]
    simp
  refine ⟨advantage_lagrangeCoeffDistinguisher_eq_one hm _ opePts_injective hdeg₁ hdeg₂ hne 0, ?_⟩
  obtain ⟨c, hc⟩ := withinViewTime_of_finite (encFinite (V := Fin 3 → ZMod 7))
    (lagrangeCoeffDistinguisher opePts 2 ((opeP1.comp opeS).coeff 2))
    (fun v => decide ((Lagrange.interpolate Finset.univ opePts v).coeff 2 =
      (opeP1.comp opeS).coeff 2))
    (fun _ _ => rfl)
  exact ⟨c, fun ε hε => not_indistinguishableWithin_senderEvalGame_of_coeff_ne hm _
    opePts_injective hdeg₁ hdeg₂ hne _ ε ⟨0, c, hc 0, hε⟩⟩

/-- Concrete OPE receiver privacy: 1-query set `{0}` is `0`-indistinguishable while authorized
2-query set `{0, 1}` suffers a concrete `advantage = 1` Shamir reconstruction break. -/
theorem ope_receiver_threshold_vs_break :
    Game.IndistinguishableWithin
        (receiverPrivacyGame paramsZMod7 (PMF.uniformOfFintype (Shamir.Randomness paramsZMod7))
          {0} (1 : ZMod 7))
        (receiverPrivacyGame paramsZMod7 (PMF.uniformOfFintype (Shamir.Randomness paramsZMod7))
          {0} (4 : ZMod 7))
        (WithinViewTime (encFinite (V := ({0} : Finset (Fin 3)) → ZMod 7))) (fun _ _ => 0) ∧
      ∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
        ¬ Game.IndistinguishableWithin
            (receiverPrivacyGame paramsZMod7 (PMF.uniformOfFintype (Shamir.Randomness paramsZMod7))
              {0, 1} (1 : ZMod 7))
            (receiverPrivacyGame paramsZMod7 (PMF.uniformOfFintype (Shamir.Randomness paramsZMod7))
              {0, 1} (4 : ZMod 7))
            (WithinViewTime (encFinite (V := ({0, 1} : Finset (Fin 3)) → ZMod 7))) ε := by
  refine ⟨indistinguishableWithin_receiverPrivacyGame_secrets paramsZMod7 {0} (by decide) 1 4 _,
    ?_⟩
  have hauth : Shamir.authorized paramsZMod7 ({0, 1} : Finset (Fin 3)) := by
    change paramsZMod7.threshold + 1 ≤ ({0, 1} : Finset (Fin 3)).card
    decide
  have hne : (1 : ZMod 7) ≠ 4 := by decide
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (V := ({0, 1} : Finset (Fin 3)) → ZMod 7))
    (receiverReconstructDistinguisher paramsZMod7 {0, 1} 1)
    (fun v => decide (Shamir.reconstruct paramsZMod7 ({0, 1} : Finset (Fin 3)) v = (1 : ZMod 7)))
    (fun _ _ => rfl)
  exact ⟨c, fun ε hε => not_indistinguishableWithin_receiverPrivacyGame_of_authorized paramsZMod7
    _ hauth hne _ ε ⟨0, c, hc 0, hε⟩⟩

end ObliviousPolyEvalTests

section PIRTests

/-- Concrete `twoServer (Fin 3)` privacy vs full-coalition XOR `advantage = 1` break under a real
halting Turing machine adversary. -/
theorem twoServer_single_vs_full_coalition_break :
    Game.IndistinguishableWithin (serverPrivacyGame (twoServer (Fin 3)) false (0 : Fin 3))
        (serverPrivacyGame (twoServer (Fin 3)) false (1 : Fin 3))
        (WithinViewTime (encFinite (V := Fin 3 → Bool))) (fun _ _ => 0) ∧
      ∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
        ¬ Game.IndistinguishableWithin
            (coalitionPrivacyGame (twoServer (Fin 3)) Finset.univ (0 : Fin 3))
            (coalitionPrivacyGame (twoServer (Fin 3)) Finset.univ (1 : Fin 3))
            (WithinViewTime (encFinite (V := ↥(Finset.univ : Finset Bool) → Fin 3 → Bool))) ε := by
  refine ⟨indistinguishableWithin_twoServer false 0 1 _, ?_⟩
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (V := ↥(Finset.univ : Finset Bool) → Fin 3 → Bool))
    (twoServerXorDistinguisher (Fin 3) 0)
    (fun qs => xor (qs ⟨false, Finset.mem_univ _⟩ (0 : Fin 3))
      (qs ⟨true, Finset.mem_univ _⟩ (0 : Fin 3)))
    (fun _ _ => rfl)
  exact ⟨c, fun ε hε => not_indistinguishableWithin_twoServer_full (ι := Fin 3)
    (by decide : (0 : Fin 3) ≠ 1) _ ε ⟨0, c, hc 0, hε⟩⟩

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Shamir parameters over `ZMod 5` with threshold `1` and 3 servers. -/
def paramsZMod5 : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := fun i => (i.val + 1 : ℕ)
  point_injective := by decide
  point_nonzero := by decide

/-- Shamir PIR on `Fin 3` over `ZMod 5`: 1-server `0`-indistinguishability vs `(1 + 1)`-collusion
refutation. -/
theorem shamir_t1_vs_succ_refutation :
    Game.IndistinguishableWithin (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) {0} (0 : Fin 3))
        (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) {0} (1 : Fin 3))
        (WithinViewTime (encFinite (V := ({0} : Finset (Fin 3)) → Fin 3 → ZMod 5)))
        (fun _ _ => 0) ∧
      ¬ ∀ (T : Finset (Fin 3)), T.card ≤ paramsZMod5.threshold + 1 → ∀ i i',
        Game.IndistinguishableWithin (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) T i)
          (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) T i')
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_shamir_of_card_le paramsZMod5 (by decide) 0 1 _,
    not_indistinguishableWithin_shamir_succ paramsZMod5⟩

/-- GKST smooth-code instantiation from concrete server-privacy `0`-indistinguishability on
`twoServer (Fin 3)` (yields a locally `2`-query, `1`-smooth decoder). -/
theorem twoServer_smoothDecoder_concrete :
    Code.IsSmoothDecoder (smoothCode (twoServer (Fin 3)) (0 : Fin 3)) 2 3
      ((1 / 2 : ℝ) - 2 * (0 : ℝ) / 2) (smoothDecoder (twoServer (Fin 3)) (0 : Fin 3)) := by
  have hpriv : ∀ s i, Game.IndistinguishableWithin
      (fun (adv : ℕ → (Fin 3 → Bool) → Game) n =>
        (ProbComp.eval ((twoServer (Fin 3)).serverQuery s i)).bind (adv n))
      (fun adv n => (ProbComp.eval ((twoServer (Fin 3)).serverQuery s (0 : Fin 3))).bind (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
    intro s i _ _ adv _
    rw [(isPrivate_twoServer (ι := Fin 3)).eval_serverQuery_eq s i 0]
    exact (Game.advantage_self _).le
  have hdec :=
    isSmoothDecoder_smoothDecoder_of_indistinguishableWithin (twoServer (Fin 3)) (0 : Fin 3) 0
      hpriv isCorrect_twoServer.recovers
  norm_num [Fintype.card_bool] at hdec ⊢
  exact hdec

private instance : Fact (Even 2) := ⟨⟨1, rfl⟩⟩

/-- Concrete query-bounded adaptive security for `pianoIdealScheme 2 2 (Fin 2) (Fin 2)`
(idealized scheme without PRF reduction / Theorem 3.3 failure rate, `#6041`) and
`plinkoHybridScheme 2 2` (idealized stand-in without iPRF/hint table, `#5736`). -/
theorem adaptive_piano_and_plinko_concrete (St : Type) :
    Game.IndistinguishableWithin
        (preprocRealGame (Preprocessing.Piano.pianoIdealScheme 2 2 (Fin 2) (Fin 2)))
        (preprocIdealGame (ProbComp.uniform (Fin 2 → Fin 2)))
        (fun (_ : ℕ) (q : ℕ) (adv : PreprocAdversary (Fin 2 × Fin 2) (Fin 2 → Fin 2) Bool St) =>
          adv.numQueries ≤ q) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (preprocRealGame (Preprocessing.Plinko.plinkoHybridScheme 2 2))
        (preprocIdealGame (Preprocessing.Plinko.plinkoSim 2 2))
        (fun (_ : ℕ) (q : ℕ)
          (adv : PreprocAdversary (Fin 2 × Fin 2) (Preprocessing.Plinko.PlinkoQuery 2 2)
            (Bool × Bool) St) => adv.numQueries ≤ q) (fun _ _ => 0) := by
  let WithinPiano : ℕ → ℕ →
      PreprocAdversary (Fin 2 × Fin 2) (Fin 2 → Fin 2) Bool St → Prop :=
    fun _ q adv => adv.numQueries ≤ q
  let WithinPlinko : ℕ → ℕ →
      PreprocAdversary (Fin 2 × Fin 2) (Preprocessing.Plinko.PlinkoQuery 2 2)
        (Bool × Bool) St → Prop :=
    fun _ q adv => adv.numQueries ≤ q
  exact ⟨indistinguishableWithin_pianoIdealScheme 2 2 (Fin 2) (Fin 2) WithinPiano,
    indistinguishableWithin_plinkoHybridScheme 2 2 WithinPlinko⟩

/-- Concrete symmetric preprocessing PIR contrast (`toyScheme 3 2` vs `parallelToyScheme 3 2`):
injective query privacy, halting Turing-machine repeat-query break (`advantage = 1`), repair via
`parallelToyScheme`, and batch SPIR impossibility with 1-bit client storage (`|St| ≤ 2`). -/
theorem symmetric_toy_break_and_parallel_repair (D : Fin 3 → Bool) :
    Game.IndistinguishableWithin
        (symServerViewGame (Symmetric.Preprocessing.toyScheme 3 2) D (fun j => ⟨j.val, by omega⟩))
        (symServerViewGame (Symmetric.Preprocessing.toyScheme 3 2) D
          (fun j => ⟨j.val + 1, by omega⟩))
        (WithinViewTime
          (encFinite (V := (Fin 3 → Bool) × Unit × (Fin 2 → Fin 3) × (Fin 2 → Bool))))
        (fun _ _ => 0) ∧
      (∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
        ¬ Game.IndistinguishableWithin
            (symServerViewGame (Symmetric.Preprocessing.toyScheme 3 2) D (fun _ => 0))
            (symServerViewGame (Symmetric.Preprocessing.toyScheme 3 2) D
              (fun j => if j.val = 0 then 0 else 1))
            (WithinViewTime
              (encFinite (V := (Fin 3 → Bool) × Unit × (Fin 2 → Fin 3) × (Fin 2 → Bool))))
            ε) ∧
      Game.IndistinguishableWithin
        (symServerViewGame (Symmetric.Preprocessing.parallelToyScheme 3 2) D (fun _ => 0))
        (symServerViewGame (Symmetric.Preprocessing.parallelToyScheme 3 2) D
          (fun j => if j.val = 0 then 0 else 1))
        (WithinViewTime
          (encFinite (V := (Fin 2 → Fin 3 → Bool) × Unit × (Fin 2 → Fin 3) × (Fin 2 → Bool))))
        (fun _ _ => 0) := by
  have h1 : Game.IndistinguishableWithin
      (symServerViewGame (Symmetric.Preprocessing.toyScheme 3 2) D (fun j => ⟨j.val, by omega⟩))
      (symServerViewGame (Symmetric.Preprocessing.toyScheme 3 2) D
        (fun j => ⟨j.val + 1, by omega⟩))
      (WithinViewTime
        (encFinite (V := (Fin 3 → Bool) × Unit × (Fin 2 → Fin 3) × (Fin 2 → Bool))))
      (fun _ _ => 0) :=
    indistinguishableWithin_toyScheme_injective 3 2 D
      (fun _ _ h => by simpa [Fin.ext_iff] using h)
      (fun _ _ h => by simpa [Fin.ext_iff] using h) _
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (V := (Fin 3 → Bool) × Unit × (Fin 2 → Fin 3) × (Fin 2 → Bool)))
    (toyRepeatDistinguisher 3 2 (by decide))
    (fun ⟨_, _, τu, _⟩ => decide (τu ⟨0, by omega⟩ = τu ⟨1, by omega⟩))
    (fun _ _ => rfl)
  have h2 : ∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
      ¬ Game.IndistinguishableWithin
          (symServerViewGame (Symmetric.Preprocessing.toyScheme 3 2) D (fun _ => 0))
          (symServerViewGame (Symmetric.Preprocessing.toyScheme 3 2) D
            (fun j => if j.val = 0 then 0 else 1))
          (WithinViewTime
            (encFinite (V := (Fin 3 → Bool) × Unit × (Fin 2 → Fin 3) × (Fin 2 → Bool))))
          ε :=
    ⟨c, fun ε hε => not_indistinguishableWithin_toyScheme_repeat (n := 3) (k := 2)
      (by decide) (by decide) D _ ε ⟨0, c, hc 0, hε⟩⟩
  exact ⟨h1, h2, indistinguishableWithin_parallelToyScheme 3 2 D _ _ _⟩

/-- Concrete batch SPIR storage-error impossibility (`n = 3, k = 2`, 1-bit client state `Bool`):
if a symmetric preprocessing scheme has `0`-indistinguishable server and client views, it cannot
be `1`-correct (`2 ^ (1 - 2) = 1 / 2 < 1`). -/
theorem batchSPIR_concrete_storage_impossibility
    {R Toff Tu Td : Type} (P : Symmetric.Preprocessing.Scheme 3 2 R Bool Toff Tu Td)
    (hpriv : ∀ D Q₀ Q₁, Game.IndistinguishableWithin (symServerViewGame P D Q₀)
      (symServerViewGame P D Q₁) (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0))
    (hdpriv : ∀ D₀ D₁ Q, D₀ ∘ Q = D₁ ∘ Q →
      Game.IndistinguishableWithin (symClientViewGame P D₀ Q)
        (symClientViewGame P D₁ Q) (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0)) :
    ¬ P.IsCorrectWith 1 :=
  not_isCorrectWith_of_symPrivacyWithin_and_storage P (s := 1)
    (by decide) (by decide) (by simp) hpriv hdpriv (by norm_num)

end PIRTests

end Cslib.Tests.ConcretePirOpe
