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
# Computational equal-plaintexts security and re-encryption tests

Verifies concrete word encodings and `equalPlaintextsVerifyWord` acceptance/rejection on the
order-11 Schnorr group modulo `23` (`d23`), constructs an explicit false-statement predicate on
`ZMod 11` discharging adaptive ROM NIZK soundness, and constructs a uniform strict-PPT
two-stage `WordEqualPlaintextsReencryptAdversary` (`reencryptZeroTester`) yielding both a
concrete `DDH` indistinguishability instantiation and an unconditional fixed-group non-vacuity
witness separating `equalPlaintextsReencryptRealGame` from `equalPlaintextsReencryptSimGame`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.EqualPlaintextsSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.DecodablePrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol Cslib.Crypto.Protocols.ROMSignature
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete `d23` Schnorr-group word verification and rejection checks -/

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

-- Concrete verification test on `d23` (`order = 11`): for `pk = 3 • g` and `ct₀ = (g, 4 • g)`,
-- re-encrypting by `β = 2` gives `ct₁ = (3 • g, 10 • g)`. With commitment `r = 2`, `c = 1`, and
-- witness `-2`, response `z = 0` passes `equalPlaintextsVerifyWord`; flipping challenge to `2` or
-- shifting `ct₁.2` to `9 • g` fails.
example :
    let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
    let g := F.generator d23
    let pk := (3 : ZMod (F.order d23)) • g
    let ct₀ := ((1 : ZMod (F.order d23)) • g, (4 : ZMod (F.order d23)) • g)
    let ct₁ := ((3 : ZMod (F.order d23)) • g, (10 : ZMod (F.order d23)) • g)
    let ctBad := ((3 : ZMod (F.order d23)) • g, (9 : ZMod (F.order d23)) • g)
    let t := ((2 : ZMod (F.order d23)) • g, (6 : ZMod (F.order d23)) • g)
    let enc := F.equalPlaintextsEncoding
    F.equalPlaintextsVerifyWord
        ((1, d23), enc.statement (1, d23) (pk, ct₀, ct₁),
          enc.commitment (1, d23) t, enc.challenge (1, d23) (1 : ZMod (F.order d23)),
          enc.response (1, d23) (0 : ZMod (F.order d23))) = true ∧
      F.equalPlaintextsVerifyWord
        ((1, d23), enc.statement (1, d23) (pk, ct₀, ct₁),
          enc.commitment (1, d23) t, enc.challenge (1, d23) (2 : ZMod (F.order d23)),
          enc.response (1, d23) (0 : ZMod (F.order d23))) = false ∧
      F.equalPlaintextsVerifyWord
        ((1, d23), enc.statement (1, d23) (pk, ct₀, ctBad),
          enc.commitment (1, d23) t, enc.challenge (1, d23) (1 : ZMod (F.order d23)),
          enc.response (1, d23) (0 : ZMod (F.order d23))) = false := by
  intro F g pk ct₀ ct₁ ctBad t enc
  rw [F.verifierRealizedBy_equalPlaintextsVerifyWord (1, d23) (pk, ct₀, ct₁) t 1 0,
    F.verifierRealizedBy_equalPlaintextsVerifyWord (1, d23) (pk, ct₀, ct₁) t 2 0,
    F.verifierRealizedBy_equalPlaintextsVerifyWord (1, d23) (pk, ct₀, ctBad) t 1 0]
  have hinj := F.smul_generator_injective d23
  have hneq1 : ¬ ((0 : ZMod (F.order d23)) = 2 + 2 * (1 - 3) ∧
      (0 : ZMod (F.order d23)) = 6 + 2 * (4 - 10)) := by
    change ¬ ((0 : ZMod 11) = 2 + 2 * (1 - 3) ∧ (0 : ZMod 11) = 6 + 2 * (4 - 10))
    decide
  have hneq2 : ¬ ((0 : ZMod (F.order d23)) = 2 + 1 * (1 - 3) ∧
      (0 : ZMod (F.order d23)) = 6 + 1 * (4 - 9)) := by
    change ¬ ((0 : ZMod 11) = 2 + 1 * (1 - 3) ∧ (0 : ZMod 11) = 6 + 1 * (4 - 9))
    decide
  simp only [equalPlaintextsFamily, SigmaProtocol.comap, chaumPedersenFamily, chaumPedersen,
    linear, equalPlaintextsTriple, Function.Embedding.refl_apply, LinearMap.prod_apply,
    Prod.smul_mk, Prod.mk_add_mk, pk, ct₀, ct₁, ctBad, t, ← sub_smul, smul_smul, ← add_smul,
    decide_eq_true_eq, decide_eq_false_iff_not]
  simp only [Function.prod_apply, LinearMap.toSpanSingleton_apply, smul_smul, zero_mul,
    Prod.mk.injEq, g, hinj.eq_iff]
  refine ⟨⟨by ring, by ring⟩, hneq1, hneq2⟩

-- Canonical membership rejects empty words, non-subgroup residue `5`, and trailing zero bits.
example :
    SchnorrGroup.isElem (d23, []) = false ∧
      SchnorrGroup.isElem (d23, (5 : ℕ).bits) = false ∧
      SchnorrGroup.isElem (d23, (2 : ℕ).bits ++ [false]) = false := by
  decide

/-! ### Constructive false-statement ROM adaptive soundness over `ZMod 11` -/

private def falseZeroFirstAdmissible :
    ZMod 11 × (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11) → Bool
  | (_, ct₀, ct₁) => decide (ct₀.1 = 0 ∧ ct₁.1 = 0 ∧ ct₀.2 ≠ ct₁.2)

private theorem falseZeroFirstAdmissible_not_samePlaintext (u : ZMod 11)
    (ct₀ ct₁ : ZMod 11 × ZMod 11)
    (h : falseZeroFirstAdmissible (u, ct₀, ct₁) = true) :
    ¬ ∃ (m : ZMod 11) (β₀ β₁ : ZMod 11),
      ct₀ = (β₀ • (1 : ZMod 11), β₀ • u + m) ∧
      ct₁ = (β₁ • (1 : ZMod 11), β₁ • u + m) := by
  simp only [falseZeroFirstAdmissible, decide_eq_true_eq] at h
  rintro ⟨m, β₀, β₁, h₀, h₁⟩
  have hb₀ : β₀ = 0 := by simpa [h.1, smul_eq_mul] using (congrArg Prod.fst h₀).symm
  have hb₁ : β₁ = 0 := by simpa [h.2.1, smul_eq_mul] using (congrArg Prod.fst h₁).symm
  have he₀ : ct₀.2 = m := by simpa [hb₀, smul_eq_mul] using congrArg Prod.snd h₀
  have he₁ : ct₁.2 = m := by simpa [hb₁, smul_eq_mul] using congrArg Prod.snd h₁
  exact h.2.2 (he₀.trans he₁.symm)

-- Adaptive ROM soundness against any prover claiming equality of `(0, e₀)` and `(0, e₁)` with
-- `e₀ ≠ e₁` in `ZMod 11`.
example (valid : ZMod 11 → (ZMod 11 × (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11)) → Bool)
    (hvalid : ∀ β y, valid β y = true →
      SigmaProtocol.equalPlaintextsRelation (1 : ZMod 11) β y)
    {A : NIZKSimProver (ZMod 11) (ZMod 11 × (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11))
      (ZMod 11 × ZMod 11) (ZMod 11) (ZMod 11)}
    {Qp Qro : ℕ} (hA : A.CallBounded Qp Qro) :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn falseZeroFirstAdmissible
        (SigmaProtocol.equalPlaintexts (Function.Embedding.refl (ZMod 11)) (1 : ZMod 11))
        valid A) : ℝ) ≤
      Qp * (Qp + Qro) / 11 + (Qro + 1) / 11 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hsurj : Function.Surjective fun β : ZMod 11 => β • (1 : ZMod 11) := fun x =>
    ⟨x, by simp [smul_eq_mul]⟩
  simpa only [Nat.cast_ofNat, ZMod.card] using
    equalPlaintexts_succProbability_fiatShamirNIZKRealExtGameOn_le_of_false
      (q := 11) (ι := Function.Embedding.refl (ZMod 11)) (g := (1 : ZMod 11))
      one_ne_zero hsurj valid hvalid falseZeroFirstAdmissible_not_samePlaintext hA

/-! ### PPT re-encryption adversary, DDH corollary, and fixed-group non-vacuity -/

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

-- Any `DDH` setup renders `reencryptZeroTester`'s distinguishing advantage negligible.
example {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup) :
    Negligible fun n =>
      Game.advantage (F.equalPlaintextsReencryptRealGame setup (reencryptZeroTester F) n)
        (F.equalPlaintextsReencryptSimGame setup (reencryptZeroTester F) n) :=
  DDH.equalPlaintextsReencrypt hDDH (reencryptZeroTester_isPPT F)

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

example :
    ¬ ∀ A : WordEqualPlaintextsReencryptAdversary schnorrDecodableGroups, A.IsPPT →
      Negligible fun n =>
        Game.advantage
          (schnorrDecodableGroups.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d23) A n)
          (schnorrDecodableGroups.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d23) A n) :=
  not_equalPlaintextsReencrypt_const schnorrDecodableGroups d23

end CslibFrontierTests.Crypto.EqualPlaintextsSecurity
