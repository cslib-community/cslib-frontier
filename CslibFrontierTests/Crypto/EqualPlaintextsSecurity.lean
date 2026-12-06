/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.EqualPlaintextsProtocol
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.NormNum.Prime

/-!
# Computational equal-plaintexts re-encryption security and non-vacuity tests

Constructs a uniform strict-PPT two-stage `WordEqualPlaintextsReencryptAdversary`
(`reencryptZeroTester`) yielding an unconditional fixed-group non-vacuity separation between
`equalPlaintextsReencryptRealGame` and `equalPlaintextsReencryptSimGame` (`1 / q - 1 / q²` lower
bound) instantiated on the order-11 Schnorr group `d23` (`not_equalPlaintextsReencrypt_d23`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.EqualPlaintextsSecurity

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.DecodablePrimeOrderGroupFamily
open scoped NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### PPT re-encryption adversary and fixed-group non-vacuity separation -/

/-- Uniform strict-PPT adversary choosing canonical `(0, 0)` and testing whether `ct₁` encodes
`(0, 0)`. -/
private noncomputable def reencryptZeroTester (F : DecodablePrimeOrderGroupFamily) :
    WordEqualPlaintextsReencryptAdversary F where
  choose _ x := pure (⟨F.encode x.1 0, F.encode x.1 0⟩, [])
  guess _ inp :=
    pure (decide (inp.ct₁.v = F.encode inp.desc 0) && decide (inp.ct₁.e = F.encode inp.desc 0))

private theorem reencryptZeroTester_isPPT (F : DecodablePrimeOrderGroupFamily) :
    (reencryptZeroTester F).IsPPT := by
  refine ⟨ComputableInPolyTime.isPPTOn (by fun_prop),
    ComputableInPolyTime.isPPTOn (by fun_prop)⟩

private theorem reencryptZeroTester_real_close (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β : ZMod (F.order d) =>
        PMF.pure (decide (β = 0))) ≤ 1 / 2 ^ n := by
  have heval :
      F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun β =>
        PMF.pure (decide ((β : ZMod (F.order d)) = 0)) := by
    simp only [equalPlaintextsReencryptRealGame, Game.withSetup_pure, reencryptZeroTester,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, F.isElem_encode, Bool.and_self,
      ↓reduceIte, F.add_encode, zero_add, (F.encode_injective d).eq_iff,
      smul_eq_zero, F.generator_ne_zero, or_false, ← Bool.decide_and, and_or_left, and_self,
      or_iff_left_of_imp And.left, PMF.bind_const]
  rw [heval]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun β => PMF.pure (decide (β = 0))

private theorem reencryptZeroTester_sim_close (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ : ZMod (F.order d) =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ : ZMod (F.order d) =>
          PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) ≤ 2 / 2 ^ n := by
  have heval :
      F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun v₁ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
          PMF.pure
            (decide ((v₁ : ZMod (F.order d)) = 0) && decide ((e₁ : ZMod (F.order d)) = 0)) := by
    simp only [equalPlaintextsReencryptSimGame, Game.withSetup_pure, reencryptZeroTester,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, F.isElem_encode, Bool.and_self,
      ↓reduceIte, (F.encode_injective d).eq_iff, smul_eq_zero, F.generator_ne_zero, or_false,
      PMF.bind_const]
  rw [heval]
  have hv₁ := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun v₁ =>
    (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
      PMF.pure (decide (v₁ = 0) && decide ((e₁ : ZMod (F.order d)) = 0))
  have he₁ :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
            PMF.pure (decide (v₁ = 0) && decide ((e₁ : ZMod (F.order d)) = 0)))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ =>
            PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) ≤ 1 / 2 ^ n :=
    Game.advantage_bind_le_nnreal _ _ _ fun v₁ =>
      F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun e₁ =>
        PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))
  exact ((Game.advantage_triangle _ _ _).trans (add_le_add hv₁ he₁)).trans_eq (by ring)

private theorem uniform_zero_succ (q : ℕ) [NeZero q] :
    Game.succProbability
      ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0))) =
      (q : ℝ≥0)⁻¹ := by
  have h := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  simp only [ZMod.card, eq_comm] at h
  rw [Game.succProbability, ← h, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

private theorem uniform_pair_zero_succ (q : ℕ) [NeZero q] :
    Game.succProbability
      ((PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
        (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
          PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) =
      (q : ℝ≥0)⁻¹ ^ 2 := by
  rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv,
    ← ENNReal.toNNReal_pow]
  congr 1
  simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, ite_and,
    Finset.sum_ite_eq', sq]

/-- Unconditional fixed-group non-vacuity witness: over any fixed prime-order group `d`, no
protocol security theorem holds for re-encryption + honest `equalPlaintexts` proofs because the
PPT adversary `reencryptZeroTester` achieves non-negligible distinguishing advantage
`1 / q - 1 / q² - O(2⁻ⁿ)`. -/
private theorem not_equalPlaintextsReencrypt_const (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) :
    ¬ ∀ A : WordEqualPlaintextsReencryptAdversary F, A.IsPPT →
      Negligible fun n =>
        Game.advantage (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) A n)
          (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) A n) := by
  intro hall
  have hneg := hall (reencryptZeroTester F) (reencryptZeroTester_isPPT F)
  let q := F.order d
  have hgap : ∀ n : ℕ, ((q : ℝ≥0)⁻¹ - (q : ℝ≥0)⁻¹ ^ 2) ≤
      Game.advantage (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d)
          (reencryptZeroTester F) n)
        (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n) +
        3 / 2 ^ n := by
    intro n
    have hreal :
        Game.advantage
          ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0)))
          (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d)
            (reencryptZeroTester F) n) ≤ 1 / 2 ^ n := by
      rw [Game.advantage_comm]
      exact reencryptZeroTester_real_close F d n
    have hsim := reencryptZeroTester_sim_close F d n
    have htri :
        Game.advantage
          ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0)))
          ((PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
            (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
              PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) ≤
        Game.advantage (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d)
            (reencryptZeroTester F) n)
          (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n) +
          3 / 2 ^ n := by
      have h1 := (Game.advantage_triangle
        ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0)))
        (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
        ((PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
          (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
            PMF.pure (decide (v₁ = 0) && decide (e₁ = 0)))).trans
        (add_le_add hreal
          ((Game.advantage_triangle
            (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
            (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
            _).trans (add_le_add le_rfl hsim)))
      exact h1.trans_eq (by ring)
    have hudiff : ((q : ℝ≥0)⁻¹ - (q : ℝ≥0)⁻¹ ^ 2) ≤
        Game.advantage
          ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0)))
          ((PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
            (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
              PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) := by
      rw [← NNReal.coe_le_coe, Game.coe_advantage, uniform_zero_succ, uniform_pair_zero_succ]
      have hle : (q : ℝ≥0)⁻¹ ^ 2 ≤ (q : ℝ≥0)⁻¹ := by
        simpa [sq] using mul_le_of_le_one_right zero_le
          (inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order d).one_lt.le))
      rw [NNReal.coe_sub hle]
      exact le_abs_self _
    exact hudiff.trans htri
  have hgeom : Negligible fun n : ℕ => (3 : ℝ≥0) / 2 ^ n := by
    simpa only [one_mul, div_eq_mul_inv, inv_pow, mul_comm] using
      (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).const_mul 3
  have hconst := negligible_of_le (hneg.add hgeom) hgap
  refine not_negligible_const ?_ hconst
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (F.prime_order d).two_le
  intro hzero
  have hr : ((q : ℝ))⁻¹ - ((q : ℝ))⁻¹ ^ 2 ≤ 0 := by
    have h0 : ((q : ℝ≥0)⁻¹ - (q : ℝ≥0)⁻¹ ^ 2 : ℝ≥0) = 0 := hzero
    have hle : (q : ℝ≥0)⁻¹ ≤ (q : ℝ≥0)⁻¹ ^ 2 := tsub_eq_zero_iff_le.mp h0
    have hler : ((q : ℝ))⁻¹ ≤ ((q : ℝ))⁻¹ ^ 2 := by
      simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] using
        NNReal.coe_le_coe.mpr hle
    linarith
  field_simp at hr
  nlinarith

private theorem not_equalPlaintextsReencrypt_d23 :
    ¬ ∀ A : WordEqualPlaintextsReencryptAdversary schnorrDecodableGroups, A.IsPPT →
      Negligible fun n =>
        Game.advantage
          (schnorrDecodableGroups.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d23) A n)
          (schnorrDecodableGroups.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d23) A n) :=
  not_equalPlaintextsReencrypt_const schnorrDecodableGroups d23

end CslibFrontierTests.Crypto.EqualPlaintextsSecurity
