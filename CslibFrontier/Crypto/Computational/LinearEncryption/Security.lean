/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearEncryption.DLIN
public import CslibFrontier.Crypto.Computational.LinearEncryption.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Chosen-Plaintext Security of Boneh–Boyen–Shacham Linear Encryption

This module proves word-level IND-CPA, bitwise word-IND-CPA (`Encryption.WordINDCPA`), and
chosen-plaintext oracle security (`Encryption.WordINDCPAOracle`) for Boneh–Boyen–Shacham Linear
Encryption (`linearKeyGenProb`, `linearEncryptGroupProb`, `linearBitEncryptProb`,
`linearWordEncryptProb`) under Decision Linear (`DLIN`) and, by composition with `DDH.dlin`,
under Decisional Diffie–Hellman (`DDH`).

## Main definitions

* `Cslib.Crypto.LinearEncryption.cpaToDLINDistinguisher`: 1-call uniform strict-PPT DLIN
  distinguisher simulating an IND-CPA adversary against Linear Encryption.

## Main results

* `Cslib.Crypto.LinearEncryption.isPPT_cpaToDLINDistinguisher`: uniform strict-PPT certificate for
  `cpaToDLINDistinguisher`.
* `Cslib.Crypto.LinearEncryption.advantage_cpa_dlin_le`: explicit quantitative CPA-to-DLIN
  reduction bound.
* `Cslib.Crypto.LinearEncryption.DLIN.indcpaOn_linearEncryptGroupProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.indcpa_linearBitEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.wordINDCPA_linearWordEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.wordINDCPAOracle_linearWordEncryptProb`: security under
  `DLIN`.
* `Cslib.Crypto.LinearEncryption.DDH.indcpaOn_linearEncryptGroupProb`,
  `Cslib.Crypto.LinearEncryption.DDH.indcpa_linearBitEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DDH.wordINDCPA_linearWordEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DDH.wordINDCPAOracle_linearWordEncryptProb`: security under
  `DDH`.
-/

@[expose] public section

namespace Cslib.Crypto.LinearEncryption

open Probability Turing.MultiTapeTM PrimeOrderGroupFamily Encryption
open scoped ENNReal NNReal

section KeyTripleDistribution

private noncomputable def keyExpTriplePMF (q : ℕ) [NeZero q] :
    PMF (ZMod q × ZMod q × ZMod q) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype (ZMod q)).bind fun y =>
      (PMF.uniformOfFintype (ZMod q)).bind fun z =>
        PMF.pure (y * z, x * z, x * y * z)

private noncomputable def unifTriplePMF (q : ℕ) [NeZero q] :
    PMF (ZMod q × ZMod q × ZMod q) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun u =>
    (PMF.uniformOfFintype (ZMod q)).bind fun v =>
      (PMF.uniformOfFintype (ZMod q)).bind fun h =>
        PMF.pure (u, v, h)

private theorem keyExpTriplePMF_apply_nz (q : ℕ) [Fact q.Prime]
    {u v h : ZMod q} (hu : u ≠ 0) (hv : v ≠ 0) (hh : h ≠ 0) :
    keyExpTriplePMF q (u, v, h) = (q : ℝ≥0∞)⁻¹ ^ 3 := by
  rw [show (q : ℝ≥0∞)⁻¹ ^ 3 =
      (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * 1)) by simp [pow_three]]
  simp only [keyExpTriplePMF, PMF.bind_apply, PMF.pure_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, ZMod.card, ← Finset.mul_sum]
  congr 3
  have huniq : ∀ x y z : ZMod q,
      (u, v, h) = (y * z, x * z, x * y * z) ↔
        x = h * u⁻¹ ∧ y = h * v⁻¹ ∧ z = u * v * h⁻¹ := by
    intro x y z
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      have hx : x ≠ 0 := fun hx0 => by simp [hx0] at hh
      have hy : y ≠ 0 := fun hy0 => by simp [hy0] at hh
      have hz : z ≠ 0 := fun hz0 => by simp [hz0] at hh
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
  rw [Finset.sum_eq_single (h * u⁻¹)]
  · rw [Finset.sum_eq_single (h * v⁻¹)]
    · rw [Finset.sum_eq_single (u * v * h⁻¹)]
      · have heq : (u, v, h) =
            ((h * v⁻¹) * (u * v * h⁻¹), (h * u⁻¹) * (u * v * h⁻¹),
              (h * u⁻¹) * (h * v⁻¹) * (u * v * h⁻¹)) :=
          (huniq (h * u⁻¹) (h * v⁻¹) (u * v * h⁻¹)).mpr ⟨rfl, rfl, rfl⟩
        simp [heq]
      · intro z _ hz
        have hf : ¬(u, v, h) = ((h * v⁻¹) * z, (h * u⁻¹) * z, (h * u⁻¹) * (h * v⁻¹) * z) := by
          rw [huniq]; exact fun ⟨_, _, hzeq⟩ => hz hzeq
        simp [hf]
      · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun z _ => ?_
      have hf : ¬(u, v, h) = (y * z, (h * u⁻¹) * z, (h * u⁻¹) * y * z) := by
        rw [huniq]; exact fun ⟨_, hyeq, _⟩ => hy hyeq
      simp [hf]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    have hf : ¬(u, v, h) = (y * z, x * z, x * y * z) := by
      rw [huniq]; exact fun ⟨hxeq, _⟩ => hx hxeq
    simp [hf]
  · simp

private theorem unifTriplePMF_apply (q : ℕ) [Fact q.Prime] (p : ZMod q × ZMod q × ZMod q) :
    unifTriplePMF q p = (q : ℝ≥0∞)⁻¹ ^ 3 := by
  rw [show (q : ℝ≥0∞)⁻¹ ^ 3 =
      (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * 1)) by simp [pow_three]]
  simp only [unifTriplePMF, PMF.bind_apply, PMF.pure_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, ZMod.card, ← Finset.mul_sum]
  congr 3
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2.1]
    · rw [Finset.sum_eq_single p.2.2]
      · simp
      · intro h _ hh
        have hne : p ≠ (p.1, p.2.1, h) := fun heq => hh (congrArg (fun x => x.2.2) heq).symm
        simp [hne]
      · simp
    · intro v _ hv
      refine Finset.sum_eq_zero fun h _ => ?_
      have hne : p ≠ (p.1, v, h) := fun heq => hv (congrArg (fun x => x.2.1) heq).symm
      simp [hne]
    · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun h _ => ?_
    have hne : p ≠ (u, v, h) := fun heq => hu (congrArg Prod.fst heq).symm
    simp [hne]
  · simp

private theorem badTriple_card_le (q : ℕ) [Fact q.Prime] :
    ((Finset.univ.filter fun p : ZMod q × ZMod q × ZMod q =>
        p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0).card : ℝ) ≤ 3 * q ^ 2 := by
  let S₁ : Finset (ZMod q × ZMod q × ZMod q) := Finset.univ.filter fun p => p.1 = 0
  let S₂ : Finset (ZMod q × ZMod q × ZMod q) := Finset.univ.filter fun p => p.2.1 = 0
  let S₃ : Finset (ZMod q × ZMod q × ZMod q) := Finset.univ.filter fun p => p.2.2 = 0
  have hsub : Finset.univ.filter (fun p : ZMod q × ZMod q × ZMod q =>
      p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0) ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro p hp; simpa [S₁, S₂, S₃] using hp
  have hcard1 : S₁.card ≤ q ^ 2 := by
    have heq : S₁ = Finset.image (fun yz : ZMod q × ZMod q => (0, yz.1, yz.2)) Finset.univ := by
      ext ⟨a, b, c⟩; simp [S₁, eq_comm]
    rw [heq]; exact (Finset.card_image_le).trans (by simp [ZMod.card, sq])
  have hcard2 : S₂.card ≤ q ^ 2 := by
    have heq : S₂ = Finset.image (fun xz : ZMod q × ZMod q => (xz.1, 0, xz.2)) Finset.univ := by
      ext ⟨a, b, c⟩; simp [S₂, eq_comm]
    rw [heq]; exact (Finset.card_image_le).trans (by simp [ZMod.card, sq])
  have hcard3 : S₃.card ≤ q ^ 2 := by
    have heq : S₃ = Finset.image (fun xy : ZMod q × ZMod q => (xy.1, xy.2, 0)) Finset.univ := by
      ext ⟨a, b, c⟩; simp [S₃, eq_comm]
    rw [heq]; exact (Finset.card_image_le).trans (by simp [ZMod.card, sq])
  have hle : (Finset.univ.filter fun p : ZMod q × ZMod q × ZMod q =>
      p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0).card ≤ 3 * q ^ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by have := Finset.card_union_le S₂ S₃; omega))
  exact_mod_cast hle

private theorem badTriple_sum_unif_le (q : ℕ) [Fact q.Prime] :
    (∑ p ∈ Finset.univ.filter (fun p : ZMod q × ZMod q × ZMod q =>
        p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0),
      (unifTriplePMF q p).toReal) ≤ 3 / (q : ℝ) := by
  have hterm (p : ZMod q × ZMod q × ZMod q) :
      (unifTriplePMF q p).toReal = (q : ℝ)⁻¹ ^ 3 := by
    rw [unifTriplePMF_apply, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  calc ((Finset.univ.filter _).card : ℝ) * (q : ℝ)⁻¹ ^ 3
      ≤ (3 * (q : ℝ) ^ 2) * (q : ℝ)⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_right (badTriple_card_le q) (by positivity)
    _ = 3 / (q : ℝ) := by field_simp

private theorem badTriple_sum_keyExp_eq (q : ℕ) [Fact q.Prime] :
    (∑ p ∈ Finset.univ.filter (fun p : ZMod q × ZMod q × ZMod q =>
        p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0),
      (keyExpTriplePMF q p).toReal) =
    (∑ p ∈ Finset.univ.filter (fun p : ZMod q × ZMod q × ZMod q =>
        p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0),
      (unifTriplePMF q p).toReal) := by
  let bad : Finset (ZMod q × ZMod q × ZMod q) :=
    Finset.univ.filter fun p => p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0
  let good : Finset (ZMod q × ZMod q × ZMod q) :=
    Finset.univ.filter fun p => ¬(p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0)
  have h1 : (∑ p ∈ bad, (keyExpTriplePMF q p).toReal) +
      (∑ p ∈ good, (keyExpTriplePMF q p).toReal) = 1 := by
    simpa [bad, good] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : ZMod q × ZMod q × ZMod q => p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0)
        fun p => (keyExpTriplePMF q p).toReal).trans
        (Cslib.Probability.PMF.sum_toReal (keyExpTriplePMF q))
  have h2 : (∑ p ∈ bad, (unifTriplePMF q p).toReal) +
      (∑ p ∈ good, (unifTriplePMF q p).toReal) = 1 := by
    simpa [bad, good] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : ZMod q × ZMod q × ZMod q => p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0)
        fun p => (unifTriplePMF q p).toReal).trans
        (Cslib.Probability.PMF.sum_toReal (unifTriplePMF q))
  have hgood : (∑ p ∈ good, (keyExpTriplePMF q p).toReal) =
      ∑ p ∈ good, (unifTriplePMF q p).toReal := by
    refine Finset.sum_congr rfl fun ⟨u, v, h⟩ hp => ?_
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
    rw [keyExpTriplePMF_apply_nz q hp.1 hp.2.1 hp.2.2, unifTriplePMF_apply]
  linarith

private theorem advantage_keyExpTriple_unifTriple_le (q : ℕ) [Fact q.Prime]
    (K : ZMod q × ZMod q × ZMod q → Game) :
    Game.advantage ((keyExpTriplePMF q).bind K) ((unifTriplePMF q).bind K) ≤
      3 / (q : ℝ≥0) := by
  let bad : Finset (ZMod q × ZMod q × ZMod q) :=
    Finset.univ.filter fun p => p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0
  let good : Finset (ZMod q × ZMod q × ZMod q) :=
    Finset.univ.filter fun p => ¬(p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0)
  have hbind (μ : PMF (ZMod q × ZMod q × ZMod q)) :
      ((μ.bind K true).toReal) = ∑ p, (μ p).toReal * (K p true).toReal := by
    rw [Cslib.Probability.PMF.bind_apply_toReal_tsum, tsum_fintype]
  have hdiff : ((keyExpTriplePMF q).bind K true).toReal -
      ((unifTriplePMF q).bind K true).toReal =
      ∑ p ∈ bad, ((keyExpTriplePMF q p).toReal - (unifTriplePMF q p).toReal) *
        (K p true).toReal := by
    rw [hbind, hbind, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : ZMod q × ZMod q × ZMod q => p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0)]
    have hgood0 : ∑ p ∈ good,
        ((keyExpTriplePMF q p).toReal * (K p true).toReal -
          (unifTriplePMF q p).toReal * (K p true).toReal) = 0 := by
      refine Finset.sum_eq_zero fun ⟨u, v, h⟩ hp => ?_
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
      rw [keyExpTriplePMF_apply_nz q hp.1 hp.2.1 hp.2.2, unifTriplePMF_apply, sub_self]
    change (∑ p ∈ bad, _) + (∑ p ∈ good, _) = ∑ p ∈ bad, _
    rw [hgood0, add_zero]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hup : ∑ p ∈ bad, ((keyExpTriplePMF q p).toReal - (unifTriplePMF q p).toReal) *
      (K p true).toReal ≤ 3 / (q : ℝ) := by
    have h1 : ∀ p ∈ bad, ((keyExpTriplePMF q p).toReal - (unifTriplePMF q p).toReal) *
        (K p true).toReal ≤ (keyExpTriplePMF q p).toReal := fun p _ => by
      have hka : 0 ≤ (keyExpTriplePMF q p).toReal := ENNReal.toReal_nonneg
      have hua : 0 ≤ (unifTriplePMF q p).toReal := ENNReal.toReal_nonneg
      have h0 : 0 ≤ (K p true).toReal := ENNReal.toReal_nonneg
      have h1' : (K p true).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (K p) true)).trans_eq
          ENNReal.toReal_one
      nlinarith
    exact (Finset.sum_le_sum h1).trans
      ((badTriple_sum_keyExp_eq q).le.trans (badTriple_sum_unif_le q))
  have hlow : -(3 / (q : ℝ)) ≤ ∑ p ∈ bad,
      ((keyExpTriplePMF q p).toReal - (unifTriplePMF q p).toReal) * (K p true).toReal := by
    have h1 : ∀ p ∈ bad, -(unifTriplePMF q p).toReal ≤
        ((keyExpTriplePMF q p).toReal - (unifTriplePMF q p).toReal) * (K p true).toReal := by
      intro p _
      have hka : 0 ≤ (keyExpTriplePMF q p).toReal := ENNReal.toReal_nonneg
      have hua : 0 ≤ (unifTriplePMF q p).toReal := ENNReal.toReal_nonneg
      have h0 : 0 ≤ (K p true).toReal := ENNReal.toReal_nonneg
      have h1' : (K p true).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (K p) true)).trans_eq
          ENNReal.toReal_one
      nlinarith
    have hsum := Finset.sum_le_sum h1
    rw [Finset.sum_neg_distrib] at hsum
    exact (neg_le_neg (badTriple_sum_unif_le q)).trans hsum
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.succProbability, Game.succProbability,
    ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal, hdiff]
  push_cast
  exact abs_le.mpr ⟨hlow, hup⟩

end KeyTripleDistribution

section CPAToDLIN

variable (F : PrimeOrderGroupFamily)

/-- Uniform strict-PPT DLIN distinguisher built from an IND-CPA adversary against
Boneh–Boyen–Shacham Linear Encryption: embeds the DLIN challenge `(u, v, h)` into the public key
`encodeLinearPublicKey F d u v h` and the challenge tuple `(t₁, t₂, t₃)` into the challenge
ciphertext `(encode t₁, encode t₂, encodeMsg d m + encode t₃)`. -/
noncomputable def cpaToDLINDistinguisher {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : DLINDistinguisher F :=
  fun n d u v h t₁ t₂ t₃ => do
    let pk := encodeLinearPublicKey F d u v h
    let choice ← adversary.choose n pk
    if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
      let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
      let t₃' := F.add (d, encodeMsg d m, F.encode d t₃)
      let ct := encProd encBits (encProd encBits encBits)
        (F.encode d t₁, F.encode d t₂, t₃')
      adversary.guess n choice.2 ct
    else
      return false

/-- `cpaToDLINDistinguisher` is uniform strict PPT whenever `valid`, `encodeMsg`, and `adversary`
are computable / uniform strict PPT. -/
theorem isPPT_cpaToDLINDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (cpaToDLINDistinguisher F valid encodeMsg adversary bit).IsPPT := by
  let E0 := encDLINInput F
  let E1 := encProd E0 (encChoiceOut encMsg)
  have hpk0 : ComputableInPolyTime (fun x : DLINInput F =>
      encodeLinearPublicKey F x.groupParameters x.u x.v x.h) E0 encBits := by
    have hd : ComputableInPolyTime DLINInput.groupParameters E0 F.encDesc := by fun_prop
    have hu : ComputableInPolyTime (fun x : DLINInput F => F.encode x.groupParameters x.u)
        E0 encBits := by fun_prop
    have hv : ComputableInPolyTime (fun x : DLINInput F => F.encode x.groupParameters x.v)
        E0 encBits := by fun_prop
    have hh : ComputableInPolyTime (fun x : DLINInput F => F.encode x.groupParameters x.h)
        E0 encBits := by fun_prop
    exact ((hd.prod (hu.prod (hv.prod hh))).encoding_comp).of_enc_eq fun x => by
      simp [encodeLinearPublicKey]
  have hn0 : ComputableInPolyTime DLINInput.secParam E0 encUnary := by fun_prop
  have hchoose := hA.choose.on.preprocess (prepare := fun x : DLINInput F =>
    (x.secParam, encodeLinearPublicKey F x.groupParameters x.u x.v x.h)) (hn0.prod hpk0)
  have hfst : ComputableInPolyTime Prod.fst E1 E0 := ComputableInPolyTime.fst E0 _
  have hsnd : ComputableInPolyTime Prod.snd E1 (encChoiceOut encMsg) :=
    ComputableInPolyTime.snd E0 _
  have hpk1 := hpk0.comp' hfst
  have hn1 := hn0.comp' hfst
  have hcond : ComputableInPolyTime (fun p : DLINInput F × Encryption.ChoiceOut Msg =>
      valid p.1.secParam (encodeLinearPublicKey F p.1.groupParameters p.1.u p.1.v p.1.h)
        (Encryption.ChoiceOut.msg₀ p.2) (Encryption.ChoiceOut.msg₁ p.2)) E1 encBool :=
    hvalid.comp' (hn1.prod (hpk1.prod (hsnd.fst'.fst'.prod hsnd.fst'.snd')))
  have hbranch := IsPPTOn.cond hcond
    (hA.guess.preprocess
      (prepare := fun p : DLINInput F × Encryption.ChoiceOut Msg =>
        (p.1.secParam, p.2.2, encProd encBits (encProd encBits encBits)
          (F.encode _ p.1.t₁, F.encode _ p.1.t₂,
            F.add (p.1.groupParameters, encodeMsg p.1.groupParameters
              (if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2),
              F.encode _ p.1.t₃))))
      (.prod (by fun_prop) <| .prod (by fun_prop) <| .encoding_comp <| .prod (by fun_prop) <|
        .prod (by fun_prop) <| F.computableInPolyTime_add.comp <| .prod (by fun_prop) <|
          .prod (hencMsg.comp <| .prod (by fun_prop) <|
            .ite' (encC := encBool) (.const bit) (by fun_prop) (by fun_prop)) (by fun_prop)))
    (ComputableInPolyTime.const false).isPPTOn
  exact hchoose.bind_with hbranch

private noncomputable def idealCPAGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game :=
  let q := F.order (d n); let g := F.generator (d n)
  (keyExpTriplePMF q).bind fun ⟨xu, xv, xh⟩ =>
    let pk := encodeLinearPublicKey F (d n) (xu • g) (xv • g) (xh • g)
    (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
      if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
        let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            let ct := encProd encBits (encProd encBits encBits)
              (F.encode (d n) (α • (xu • g)), F.encode (d n) (β • (xv • g)),
                F.add (d n, encodeMsg (d n) m, F.encode (d n) ((α + β) • (xh • g))))
            ProbComp.eval (adversary.guess n choice.2 ct)
      else
        PMF.pure false

private noncomputable def cpaTail {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (x y z : ZMod (F.order (d n))) : Game :=
  let g := F.generator (d n)
  let pk := encodeLinearPublicKey F (d n) ((y * z) • g) ((x * z) • g) ((x * y * z) • g)
  (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
    if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
      let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          let ct := encProd encBits (encProd encBits encBits)
            (F.encode (d n) (α • ((y * z) • g)), F.encode (d n) (β • ((x * z) • g)),
              F.add (d n, encodeMsg (d n) m, F.encode (d n) ((α + β) • ((x * y * z) • g))))
          ProbComp.eval (adversary.guess n choice.2 ct)
    else
      PMF.pure false

private theorem advantage_gameOn_cpaMid_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
        (linearEncryptGroupProb F encodeMsg d) adversary bit n))
      ((ProbComp.eval (F.sampleExp n (d n))).bind fun x =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun y =>
          (ProbComp.eval (F.sampleExp n (d n))).bind fun z =>
            cpaTail F valid encodeMsg d adversary bit n x y z) ≤ 2 / 2 ^ n := by
  dsimp only [Encryption.gameOn, linearKeyGenProb, linearEncryptGroupProb,
    encodeLinearPublicKey, cpaTail]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, apply_ite ProbComp.eval,
    undelimit_encProd, dropDelimited_encProd, encBits_apply, F.smul_encode, Nat.cast_add,
    PMF.bind_bind, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun x =>
    Game.advantage_bind_le_nnreal _ _ _ fun y =>
      Game.advantage_bind_le_nnreal _ _ _ fun z =>
        Game.advantage_bind_le_nnreal _ _ _ fun choice => ?_
  by_cases hv :
      valid n (encodeLinearPublicKey F (d n)
          (((y : ZMod (F.order (d n))) * (z : ZMod (F.order (d n)))) • F.generator (d n))
          (((x : ZMod (F.order (d n))) * (z : ZMod (F.order (d n)))) • F.generator (d n))
          (((x : ZMod (F.order (d n))) * (y : ZMod (F.order (d n))) *
            (z : ZMod (F.order (d n)))) • F.generator (d n)))
        (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) = true
  · dsimp only [encodeLinearPublicKey] at hv
    simp only [hv, ↓reduceIte]
    exact F.advantage_bind_sampleExp_pair_le n (d n) fun α β =>
      let m := if bit = true then Encryption.ChoiceOut.msg₁ choice
        else Encryption.ChoiceOut.msg₀ choice
      let ct := encProd encBits (encProd encBits encBits)
        (F.encode (d n) (α • (((y : ZMod (F.order (d n))) *
            (z : ZMod (F.order (d n)))) • F.generator (d n))),
         F.encode (d n) (β • (((x : ZMod (F.order (d n))) *
            (z : ZMod (F.order (d n)))) • F.generator (d n))),
         F.add (d n, encodeMsg (d n) m,
           F.encode (d n) ((α + β) • (((x : ZMod (F.order (d n))) *
            (y : ZMod (F.order (d n))) * (z : ZMod (F.order (d n)))) • F.generator (d n)))))
      ProbComp.eval (adversary.guess n choice.2 ct)
  · dsimp only [encodeLinearPublicKey] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

private theorem advantage_gameOn_idealCPAGame_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
        (linearEncryptGroupProb F encodeMsg d) adversary bit n))
      (idealCPAGame F valid encodeMsg d adversary bit n) ≤ 5 / 2 ^ n := by
  let q := F.order (d n)
  let mid : Game :=
    (ProbComp.eval (F.sampleExp n (d n))).bind fun x =>
      (ProbComp.eval (F.sampleExp n (d n))).bind fun y =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun z =>
          cpaTail F valid encodeMsg d adversary bit n x y z
  have h1 := advantage_gameOn_cpaMid_le F valid encodeMsg d adversary bit n
  have h2 : Game.advantage mid (idealCPAGame F valid encodeMsg d adversary bit n) ≤ 3 / 2 ^ n := by
    have hideal : idealCPAGame F valid encodeMsg d adversary bit n =
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype (ZMod q)).bind fun z =>
              cpaTail F valid encodeMsg d adversary bit n x y z := by
      dsimp only [idealCPAGame, keyExpTriplePMF, cpaTail, q]
      simp only [PMF.bind_bind, PMF.pure_bind]
    rw [hideal]
    exact F.advantage_bind_sampleExp_triple_le n (d n) (cpaTail F valid encodeMsg d adversary bit n)
  exact (Game.advantage_triangle _ mid _).trans
    ((add_le_add h1 h2).trans_eq (by rw [← add_div]; norm_num))

private theorem advantage_idealCPAGame_dlinReal_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage (idealCPAGame F valid encodeMsg d adversary bit n)
      (dlinRealGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n) ≤
      3 / (F.order (d n) : ℝ≥0) := by
  let q := F.order (d n); let g := F.generator (d n)
  let K (p : ZMod q × ZMod q × ZMod q) : Game :=
    let pk := encodeLinearPublicKey F (d n) (p.1 • g) (p.2.1 • g) (p.2.2 • g)
    (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
      if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
        let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            let ct := encProd encBits (encProd encBits encBits)
              (F.encode (d n) (α • (p.1 • g)), F.encode (d n) (β • (p.2.1 • g)),
                F.add (d n, encodeMsg (d n) m, F.encode (d n) ((α + β) • (p.2.2 • g))))
            ProbComp.eval (adversary.guess n choice.2 ct)
      else
        PMF.pure false
  have hL : idealCPAGame F valid encodeMsg d adversary bit n = (keyExpTriplePMF q).bind K := by
    dsimp only [idealCPAGame, keyExpTriplePMF, K]
  have hR : dlinRealGame F (fun m => PMF.pure (d m))
      (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n = (unifTriplePMF q).bind K := by
    dsimp only [dlinRealGame, Game.withSetup, dlinRealExperiment, cpaToDLINDistinguisher,
      unifTriplePMF, K, q, g]
    simp only [PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
    pmf_swap with xu xv xh
    simp_rw [mul_smul]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order (d n))))
      (ProbComp.eval (adversary.choose n _))]
    congr 1; funext choice
    split_ifs <;> simp [PMF.bind_const]
  rw [hL, hR]
  exact advantage_keyExpTriple_unifTriple_le q K

private noncomputable def dlinRandomBranch {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (xh : ZMod (F.order (d n))) (bit : Bool) : Game :=
  let q := F.order (d n); let g := F.generator (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun xu =>
    (PMF.uniformOfFintype (ZMod q)).bind fun xv =>
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          let pk := encodeLinearPublicKey F (d n) (xu • g) (xv • g) (xh • g)
          (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
            if valid n pk (Encryption.ChoiceOut.msg₀ choice)
                (Encryption.ChoiceOut.msg₁ choice) then
              let m := if bit then Encryption.ChoiceOut.msg₁ choice
                else Encryption.ChoiceOut.msg₀ choice
              (PMF.uniformOfFintype (ZMod q)).bind fun c =>
                let ct := encProd encBits (encProd encBits encBits)
                  (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
                    F.add (d n, encodeMsg (d n) m, F.encode (d n) ((c * xh) • g)))
                ProbComp.eval (adversary.guess n choice.2 ct)
            else PMF.pure false

private theorem dlinRandomGame_eq_bind_branch {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ) (bit : Bool) :
    dlinRandomGame F (fun m => PMF.pure (d m))
      (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n =
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind
      fun xh => dlinRandomBranch F valid encodeMsg d adversary n xh bit := by
  dsimp only [dlinRandomGame, Game.withSetup, dlinRandomExperiment, cpaToDLINDistinguisher,
    dlinRandomBranch]
  simp only [PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
  conv_lhs =>
    enter [2, xu]
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order (d n))))
      (PMF.uniformOfFintype (ZMod (F.order (d n))))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order (d n))))
    (PMF.uniformOfFintype (ZMod (F.order (d n))))]
  congr 1; funext xh; congr 1; funext xu; congr 1; funext xv
  congr 1; funext a; congr 1; funext b
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order (d n))))
    (ProbComp.eval (adversary.choose n _))]
  congr 1; funext choice
  split_ifs <;> simp [PMF.bind_const]

private theorem dlinRandomBranch_nz_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (xh : ZMod (F.order (d n))) (hxh : xh ≠ 0) :
    dlinRandomBranch F valid encodeMsg d adversary n xh false =
      dlinRandomBranch F valid encodeMsg d adversary n xh true := by
  let q := F.order (d n); let g := F.generator (d n)
  dsimp only [dlinRandomBranch]
  congr 1; funext xu; congr 1; funext xv; congr 1; funext a; congr 1; funext b
  congr 1; funext choice
  by_cases hv :
      valid n (encodeLinearPublicKey F (d n) (xu • g) (xv • g) (xh • g))
        (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) = true
  · dsimp only [g] at hv
    obtain ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩ := hsound (xu • g) (xv • g) (xh • g) _ _ hv
    have hmask (mG : F.Carrier (d n)) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun c =>
          let ct := encProd encBits (encProd encBits encBits)
            (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
              F.encode (d n) (mG + (c * xh) • g))
          ProbComp.eval (adversary.guess n choice.2 ct)) =
        ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
          let ct := encProd encBits (encProd encBits encBits)
            (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
              F.encode (d n) (r • g))
          ProbComp.eval (adversary.guess n choice.2 ct)) := by
      obtain ⟨α, hα⟩ := F.smul_generator_surjective (d n) mG
      have hstep : (fun c : ZMod q =>
          let ct := encProd encBits (encProd encBits encBits)
            (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
              F.encode (d n) (mG + (c * xh) • g))
          ProbComp.eval (adversary.guess n choice.2 ct)) =
          (fun c : ZMod q =>
            let ct := encProd encBits (encProd encBits encBits)
              (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
                F.encode (d n) (((Equiv.mulRight₀ xh hxh).trans (Equiv.addLeft α) c) • g))
            ProbComp.eval (adversary.guess n choice.2 ct)) := by
        funext c
        simp only [Equiv.trans_apply, Equiv.coe_addLeft, add_smul, hα, g]
        rfl
      rw [hstep]
      exact PMF.uniformOfFintype_bind_equiv ((Equiv.mulRight₀ xh hxh).trans (Equiv.addLeft α))
        fun r =>
          let ct := encProd encBits (encProd encBits encBits)
            (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
              F.encode (d n) (r • g))
          ProbComp.eval (adversary.guess n choice.2 ct)
    simp only [hv, ↓reduceIte, Bool.false_eq_true, hm₀, hm₁, F.add_encode]
    rw [hmask m₀, hmask m₁]
  · dsimp only [g] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte]

private theorem advantage_dlinRandom_false_true_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) :
    Game.advantage
      (dlinRandomGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary false) n)
      (dlinRandomGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary true) n) ≤
      1 / (F.order (d n) : ℝ≥0) := by
  let q := F.order (d n)
  let branch := dlinRandomBranch F valid encodeMsg d adversary n
  have hrew := dlinRandomGame_eq_bind_branch F valid encodeMsg d adversary n
  have hnz := dlinRandomBranch_nz_eq F valid encodeMsg d adversary n hsound
  rw [hrew false, hrew true, ← NNReal.coe_le_coe, Game.coe_advantage, Game.succProbability,
    Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal,
    Cslib.Probability.PMF.bind_apply_toReal_tsum, Cslib.Probability.PMF.bind_apply_toReal_tsum,
    tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  have hsingle :
      (∑ xh : ZMod q, (((PMF.uniformOfFintype (ZMod q)) xh).toReal *
          ((branch xh false) true).toReal -
        ((PMF.uniformOfFintype (ZMod q)) xh).toReal * ((branch xh true) true).toReal)) =
      (q : ℝ)⁻¹ * (((branch 0 false) true).toReal - ((branch 0 true) true).toReal) := by
    rw [Finset.sum_eq_single (0 : ZMod q)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      ring
    · intro xh _ hxh; dsimp only [branch]; simp only [hnz xh hxh, sub_self]
    · simp
  rw [hsingle, abs_mul, abs_of_nonneg (by positivity)]
  have hb0 : 0 ≤ ((branch 0 false) true).toReal := ENNReal.toReal_nonneg
  have hb1 : ((branch 0 false) true).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (branch 0 false) true)).trans_eq
      ENNReal.toReal_one
  have ht0 : 0 ≤ ((branch 0 true) true).toReal := ENNReal.toReal_nonneg
  have ht1 : ((branch 0 true) true).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (branch 0 true) true)).trans_eq
      ENNReal.toReal_one
  have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  have habs : |((branch 0 false) true).toReal - ((branch 0 true) true).toReal| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  change (q : ℝ)⁻¹ * |((branch 0 false) true).toReal - ((branch 0 true) true).toReal| ≤
    ((1 / (F.order (d n) : ℝ≥0) : ℝ≥0) : ℝ)
  push_cast
  rw [one_div]
  change (q : ℝ)⁻¹ * _ ≤ (q : ℝ)⁻¹
  nlinarith

/-- **Quantitative `DLIN → INDCPAOn` bound**: the chosen-plaintext distinguishing advantage of
`adversary` against `(linearKeyGenProb F d, linearEncryptGroupProb F encodeMsg d)` at parameter
`n` is at most the sum of the two `DLIN` advantages of `cpaToDLINDistinguisher` (`bit = false` and
`bit = true`) plus `10 / 2 ^ n + 7 / F.order (d n)`. -/
theorem advantage_cpa_dlin_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) :
    Encryption.advantage
      (Encryption.gameOn valid (linearKeyGenProb F d) (linearEncryptGroupProb F encodeMsg d)
        adversary) n ≤
      Game.advantage
        (dlinRealGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n) +
      Game.advantage
        (dlinRealGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n) +
      10 / 2 ^ n + 7 / (F.order (d n) : ℝ≥0) := by
  let L0 : Game := ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
    (linearEncryptGroupProb F encodeMsg d) adversary false n)
  let L1 : Game := ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
    (linearEncryptGroupProb F encodeMsg d) adversary true n)
  let I0 := idealCPAGame F valid encodeMsg d adversary false n
  let I1 := idealCPAGame F valid encodeMsg d adversary true n
  let D0 := dlinRealGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary false) n
  let R0 := dlinRandomGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary false) n
  let D1 := dlinRealGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary true) n
  let R1 := dlinRandomGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary true) n
  have h01 := advantage_gameOn_idealCPAGame_le F valid encodeMsg d adversary false n
  have h02 := advantage_idealCPAGame_dlinReal_le F valid encodeMsg d adversary false n
  have h34 := advantage_dlinRandom_false_true_le F valid encodeMsg d adversary n hsound
  have h56 := advantage_idealCPAGame_dlinReal_le F valid encodeMsg d adversary true n
  have h67 := advantage_gameOn_idealCPAGame_le F valid encodeMsg d adversary true n
  calc Encryption.advantage
        (Encryption.gameOn valid (linearKeyGenProb F d) (linearEncryptGroupProb F encodeMsg d)
          adversary) n
      ≤ L0.advantage I0 + (I0.advantage D0 + (D0.advantage R0 + (R0.advantage R1 +
          (R1.advantage D1 + (D1.advantage I1 + I1.advantage L1))))) := by
        refine (Game.advantage_triangle L0 I0 L1).trans (add_le_add_right ?_ _)
        refine (Game.advantage_triangle I0 D0 L1).trans (add_le_add_right ?_ _)
        refine (Game.advantage_triangle D0 R0 L1).trans (add_le_add_right ?_ _)
        refine (Game.advantage_triangle R0 R1 L1).trans (add_le_add_right ?_ _)
        refine (Game.advantage_triangle R1 D1 L1).trans (add_le_add_right ?_ _)
        exact Game.advantage_triangle D1 I1 L1
    _ ≤ 5 / 2 ^ n + (3 / (F.order (d n) : ℝ≥0) + (D0.advantage R0 + (1 / (F.order (d n) : ℝ≥0) +
          (D1.advantage R1 + (3 / (F.order (d n) : ℝ≥0) + 5 / 2 ^ n))))) := by
        rw [Game.advantage_comm R1 D1, Game.advantage_comm D1 I1, Game.advantage_comm I1 L1]
        gcongr
    _ = D0.advantage R0 + D1.advantage R1 + 10 / 2 ^ n + 7 / (F.order (d n) : ℝ≥0) := by
        ring

/-- Uniform strict-PPT reduction from `DLIN` to `Encryption.INDCPAOn` for group-element
Boneh–Boyen–Shacham Linear Encryption `(linearKeyGenProb F d, linearEncryptGroupProb F encodeMsg d)`
over deterministic group schedule `d : ℕ → F.Desc`. -/
theorem DLIN.indcpaOn_linearEncryptGroupProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hsound : ∀ n (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (linearKeyGenProb F d) (linearEncryptGroupProb F encodeMsg d) := by
  intro adversary hA
  have h0 := hDLIN _ (isPPT_cpaToDLINDistinguisher F hvalid hencMsg hA false)
  have h1 := hDLIN _ (isPPT_cpaToDLINDistinguisher F hvalid hencMsg hA true)
  have hinv := DLIN.negligible_inv_order_pure hDLIN
  have h7 : Negligible fun n => (7 : ℝ≥0) / (F.order (d n) : ℝ≥0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 7
  have hpow : Negligible fun n => (10 : ℝ≥0) / 2 ^ n := by
    negligible
  have hsum : Negligible fun n =>
      Game.advantage (dlinRealGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary false) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n) +
      Game.advantage (dlinRealGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary true) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n) +
      10 / 2 ^ n + 7 / (F.order (d n) : ℝ≥0) :=
    ((h0.add h1).add hpow).add h7
  negligible using fun n => advantage_cpa_dlin_le F valid encodeMsg d adversary n (hsound n)

/-- Uniform strict-PPT reduction from `DLIN` to single-bit `Encryption.INDCPA` for Linear
Encryption `(linearKeyGenProb F d, linearBitEncryptProb F d)`. -/
theorem DLIN.indcpa_linearBitEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n))) :
    INDCPA (linearKeyGenProb F d) (linearBitEncryptProb F d) :=
  hDLIN.indcpaOn_linearEncryptGroupProb (ComputableInPolyTime.const true)
    (fun _ _ _ _ m₀ m₁ _ =>
      ⟨⟨F.bitElement _ m₀, F.encodeBit_eq_encode_bitElement _ m₀⟩,
       ⟨F.bitElement _ m₁, F.encodeBit_eq_encode_bitElement _ m₁⟩⟩)
    F.computableInPolyTime_encodeBit

/-- Uniform strict-PPT reduction from `DLIN` to multi-bit `Encryption.WordINDCPA` for bitwise
Linear Encryption `(linearKeyGenProb F d, linearWordEncryptProb F d)` whenever `d` is computable in
polynomial time. -/
theorem DLIN.wordINDCPA_linearWordEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPA (linearKeyGenProb F d) (linearWordEncryptProb F d) :=
  (hDLIN.indcpa_linearBitEncryptProb).wordINDCPA_bitwiseEncrypt
    (isPPTOn_linearKeyGenProb F hd) (isPPTOn_linearBitEncryptProb F hd)

/-- Uniform strict-PPT reduction from `DLIN` to chosen-plaintext oracle security
`Encryption.WordINDCPAOracle` for bitwise Linear Encryption
`(linearKeyGenProb F d, linearWordEncryptProb F d)` whenever `d` is computable in polynomial
time. -/
theorem DLIN.wordINDCPAOracle_linearWordEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (linearKeyGenProb F d) (linearWordEncryptProb F d) :=
  (hDLIN.wordINDCPA_linearWordEncryptProb hd).wordINDCPAOracle
    (isPPTOn_linearWordEncryptProb F hd)

/-- Uniform strict-PPT reduction from `DDH` to `Encryption.INDCPAOn` for group-element
Boneh–Boyen–Shacham Linear Encryption. -/
theorem DDH.indcpaOn_linearEncryptGroupProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hsound : ∀ n (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (linearKeyGenProb F d) (linearEncryptGroupProb F encodeMsg d) :=
  (DDH.dlin hDDH).indcpaOn_linearEncryptGroupProb hvalid hsound hencMsg

/-- Uniform strict-PPT reduction from `DDH` to single-bit `Encryption.INDCPA` for Linear
Encryption. -/
theorem DDH.indcpa_linearBitEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n))) :
    INDCPA (linearKeyGenProb F d) (linearBitEncryptProb F d) :=
  (DDH.dlin hDDH).indcpa_linearBitEncryptProb

/-- Uniform strict-PPT reduction from `DDH` to multi-bit `Encryption.WordINDCPA` for bitwise
Linear Encryption. -/
theorem DDH.wordINDCPA_linearWordEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPA (linearKeyGenProb F d) (linearWordEncryptProb F d) :=
  (DDH.dlin hDDH).wordINDCPA_linearWordEncryptProb hd

/-- Uniform strict-PPT reduction from `DDH` to chosen-plaintext oracle security
`Encryption.WordINDCPAOracle` for bitwise Linear Encryption. -/
theorem DDH.wordINDCPAOracle_linearWordEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (linearKeyGenProb F d) (linearWordEncryptProb F d) :=
  (DDH.dlin hDDH).wordINDCPAOracle_linearWordEncryptProb hd

end CPAToDLIN

end Cslib.Crypto.LinearEncryption
