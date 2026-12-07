/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# The Asymmetric `q`-DBDHI Hardness Assumption

This module defines the `q`-Decisional Bilinear Diffie–Hellman Inversion (`q`-DBDHI) hardness
assumption for an asymmetric `PairingGroupFamily`, novel to this library and inspired by the
symmetric `q`-DBDHI assumption of [DodisYampolskiy2005] (Section 3.2 and Section 4.2).

## Main definitions

- `Cslib.Crypto.PairingGroupFamily.QDBDHIInput`
- `Cslib.Crypto.PairingGroupFamily.powersEnc`
- `Cslib.Crypto.PairingGroupFamily.encQDBDHIInput`
- `Cslib.Crypto.PairingGroupFamily.QDBDHIDistinguisher`
- `Cslib.Crypto.PairingGroupFamily.QDBDHIDistinguisher.IsPPT`
- `Cslib.Crypto.PairingGroupFamily.qDbdhiRealGame`
- `Cslib.Crypto.PairingGroupFamily.qDbdhiRandomGame`
- `Cslib.Crypto.PairingGroupFamily.QDBDHI`

## Main results

- `Cslib.Crypto.PairingGroupFamily.QDBDHI.negligible_expected_inv_order`
-/

public section

open Turing.MultiTapeTM Cslib.Probability
open scoped ENNReal NNReal

namespace Cslib.Crypto.PairingGroupFamily

/-- Input provided to a `q`-DBDHI distinguisher over an asymmetric pairing group family `P`. -/
structure QDBDHIInput (P : PairingGroupFamily) where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The public group description. -/
  groupParameters : P.G₀.Desc
  /-- The list `[g₀, α • g₀, ..., α^(degree n) • g₀]` in `G₀`. -/
  powers₀ : List (P.G₀.Carrier groupParameters)
  /-- The element `α • g₁` in `G₁`. -/
  leftOne : P.G₁.Carrier groupParameters
  /-- The challenge element in `GT` (`α⁻¹ • gT` in the real game, uniform in the random game). -/
  targetChallenge : P.GT.Carrier groupParameters

/-- Binary bit-string embedding of `P.G₀` elements used inside `encQDBDHIInput`. -/
abbrev powersEnc (P : PairingGroupFamily) (d : P.G₀.Desc) :
    P.G₀.Carrier d ↪ List Bool :=
  ⟨P.G₀.encode d, P.G₀.encode_injective d⟩

/-- Structured polynomial-time encoding of `QDBDHIInput P`. -/
enc_structure encQDBDHIInput (P : PairingGroupFamily) : QDBDHIInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  powers₀ : (encList (powersEnc P groupParameters)) using
    ((encList (powersEnc P groupParameters)).injective),
  leftOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  targetChallenge : (P.GT.encode groupParameters) using (P.GT.encode_injective groupParameters)

/-- Projecting `powers₀` from `QDBDHIInput` as a list of encoded group words is computable in
polynomial time. -/
theorem encQDBDHIInput_powers₀_bits (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x => x.powers₀.map (P.G₀.encode x.groupParameters))
      P.encQDBDHIInput (encList encBits) := by
  refine (encQDBDHIInput_powers₀_polyTime P ComputableInPolyTime.id').of_enc_eq fun x => ?_
  simp [encList, powersEnc, List.flatMap_map, Function.comp_def]

/-- Type of distinguishers for the `q`-DBDHI assumption over `P`. -/
abbrev QDBDHIDistinguisher (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → List (P.G₀.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d →
    ProbComp Bool

/-- A `q`-DBDHI distinguisher is PPT if it runs in probabilistic polynomial time on
`encQDBDHIInput`. -/
@[expose] def QDBDHIDistinguisher.IsPPT {P : PairingGroupFamily}
    (D : P.QDBDHIDistinguisher) : Prop :=
  Cslib.Probability.IsPPTOn P.encQDBDHIInput encBool
    (fun x : QDBDHIInput P =>
      D x.secParam x.groupParameters x.powers₀ x.leftOne x.targetChallenge)

/-- The real `q`-DBDHI experiment, where the challenge element in `GT` is `α⁻¹ • gT`
(using Lean's convention `0⁻¹ = 0` in `ZMod q` when `α = 0`). -/
@[expose] noncomputable def qDbdhiRealGame (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (D : P.QDBDHIDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  ProbComp.eval (D n d powers₀ (α • P.G₁.generator d) (α⁻¹ • P.GT.generator d))

/-- The random `q`-DBDHI experiment, where the challenge element in `GT` is `β • gT` for an
independent uniform scalar `β`. -/
@[expose] noncomputable def qDbdhiRandomGame (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (D : P.QDBDHIDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  ProbComp.eval (D n d powers₀ (α • P.G₁.generator d) (β • P.GT.generator d))

/-- The `q`-Decisional Bilinear Diffie–Hellman Inversion (`q`-DBDHI) assumption over an asymmetric
pairing group family `P`, parameterized by a degree bound `degree : ℕ → ℕ` and arbitrary parameter
law `setup : ℕ → PMF P.G₀.Desc`. This asymmetric formulation is novel to this library.

**Relation to standard assumptions & plausibility:** [DodisYampolskiy2005] (Section 3.2 and
Section 4.2, pp. 417–421) state symmetric `q`-DBDHI over a single source group `G₀ = G₁` with
efficient parameter generation and `α ← (ZMod q)ˣ`. When `G₀ = G₁`, `setup` is efficient, and
`1 / q` is negligible, this definition specializes to symmetric `q`-DBDHI up to the single point
`α = 0`, where `qDbdhiRealGame` uses `ZMod q`'s inversion convention `0⁻¹ = 0` (`0⁻¹ • gT = 0`).
For asymmetric families, exposing `[g₀, α • g₀, ..., α^(degree n) • g₀]` only in `G₀` and a single
linear term `α • g₁` in `G₁` avoids exposing higher powers of `α` in `G₁` while keeping `q`-DBDHI
plausible in the generic bilinear group model (no bilinear pairing of `α^i • g₀` and `g₁` or
`α • g₁` yields `α⁻¹ • gT`). -/
@[expose] def QDBDHI (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  Game.Indistinguishable (P.qDbdhiRealGame degree setup) (P.qDbdhiRandomGame degree setup)
    QDBDHIDistinguisher.IsPPT

/-- Accept when both `u₁ = α • g₁ ∈ G₁` and `z ∈ GT` are the group identity `0`. -/
private def qDbdhiIdentityTest (P : PairingGroupFamily) : P.QDBDHIDistinguisher :=
  fun _ _ _ u₁ z => pure (decide (u₁ = 0) && decide (z = 0))

private theorem isPPT_qDbdhiIdentityTest (P : PairingGroupFamily) :
    (qDbdhiIdentityTest P).IsPPT := by
  have hid : ComputableInPolyTime id P.encQDBDHIInput P.encQDBDHIInput :=
    ComputableInPolyTime.id'
  have hd : ComputableInPolyTime (fun x : P.QDBDHIInput => x.groupParameters)
      P.encQDBDHIInput P.G₀.encDesc :=
    P.encQDBDHIInput_groupParameters_polyTime hid
  have hl₁ : ComputableInPolyTime (fun x : P.QDBDHIInput => P.G₁.encode x.groupParameters x.leftOne)
      P.encQDBDHIInput encBits :=
    P.encQDBDHIInput_leftOne_polyTime hid
  have htc : ComputableInPolyTime
      (fun x : P.QDBDHIInput => P.GT.encode x.groupParameters x.targetChallenge)
      P.encQDBDHIInput encBits :=
    P.encQDBDHIInput_targetChallenge_polyTime hid
  have hz₁ : ComputableInPolyTime (fun x : P.QDBDHIInput => P.G₁.encode x.groupParameters 0)
      P.encQDBDHIInput encBits :=
    PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero
      (C := P.G₁) (d := fun x : P.QDBDHIInput => x.groupParameters) hd
  have hzT : ComputableInPolyTime (fun x : P.QDBDHIInput => P.GT.encode x.groupParameters 0)
      P.encQDBDHIInput encBits :=
    PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero
      (C := P.GT) (d := fun x : P.QDBDHIInput => x.groupParameters) hd
  refine (hl₁.beq hz₁ |>.bool_and' (htc.beq hzT)).isPPTOn.congr fun x => ?_
  simp only [qDbdhiIdentityTest, ProbComp.eval_pure, Bool.beq_eq_decide_eq,
    (P.G₁.encode_injective _).eq_iff, (P.GT.encode_injective _).eq_iff]

private theorem qDbdhiReal_identity_apply (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (d : P.G₀.Desc) (n : ℕ) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      ProbComp.eval (qDbdhiIdentityTest P n d
        (List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d)
        (α • P.G₁.generator d) (α⁻¹ • P.GT.generator d))) true =
      (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  simp only [qDbdhiIdentityTest, ProbComp.eval_pure, smul_eq_zero,
    P.G₁.generator_ne_zero, P.GT.generator_ne_zero, or_false, inv_eq_zero, ← Bool.decide_and,
    and_self]
  rw [PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card]

private theorem qDbdhiRandom_identity_apply (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (d : P.G₀.Desc) (n : ℕ) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
        ProbComp.eval (qDbdhiIdentityTest P n d
          (List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d)
          (α • P.G₁.generator d) (β • P.GT.generator d))) true =
      (P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  simp [qDbdhiIdentityTest, ProbComp.eval_pure, smul_eq_zero, P.G₁.generator_ne_zero,
    P.GT.generator_ne_zero, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    PMF.pure_apply, ite_and, Finset.sum_ite_eq', ZMod.card]

private theorem inv_order_eq_sq_add_sub_one (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (P.G₀.order d : ℝ≥0∞)⁻¹ =
      (P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹ +
        ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) *
          ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹) := by
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  have hq0 : (P.G₀.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : (P.G₀.order d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hnat : (P.G₀.order d : ℝ≥0∞) = 1 + ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show P.G₀.order d = 1 + (P.G₀.order d - 1) by omega)
  calc (P.G₀.order d : ℝ≥0∞)⁻¹
      = ((P.G₀.order d : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
    _ = ((1 + ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)) * (P.G₀.order d : ℝ≥0∞)⁻¹) *
          (P.G₀.order d : ℝ≥0∞)⁻¹ := by
        rw [← hnat]
    _ = (P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹ +
          ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) *
            ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹) := by
        ring

private theorem expected_inv_order_le_two_mul_advantage_qdbdhi (P : PairingGroupFamily)
    (degree : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage (P.qDbdhiRealGame degree setup (qDbdhiIdentityTest P) n)
        (P.qDbdhiRandomGame degree setup (qDbdhiIdentityTest P) n) := by
  set E := ∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹ with hE
  set I := ∑' d, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹) with hI
  set R := ∑' d, setup n d *
    (((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) *
      ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹)) with hR
  have hreal : (P.qDbdhiRealGame degree setup (qDbdhiIdentityTest P) n) true = I + R := by
    have hbind : (P.qDbdhiRealGame degree setup (qDbdhiIdentityTest P) n) true =
        ∑' d, setup n d * ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          ProbComp.eval (qDbdhiIdentityTest P n d
            (List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d)
            (α • P.G₁.generator d) (α⁻¹ • P.GT.generator d))) true :=
      PMF.bind_apply (setup n) _ true
    rw [hbind, hI, hR, ← tsum_add]
    refine tsum_congr fun d => ?_
    rw [qDbdhiReal_identity_apply, ← mul_add, ← inv_order_eq_sq_add_sub_one]
  have hideal : (P.qDbdhiRandomGame degree setup (qDbdhiIdentityTest P) n) true = I := by
    have hbind : (P.qDbdhiRandomGame degree setup (qDbdhiIdentityTest P) n) true =
        ∑' d, setup n d * ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            ProbComp.eval (qDbdhiIdentityTest P n d
              (List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d)
              (α • P.G₁.generator d) (β • P.GT.generator d))) true :=
      PMF.bind_apply (setup n) _ true
    rw [hbind, hI]
    exact tsum_congr fun d => congrArg (setup n d * ·) (qDbdhiRandom_identity_apply P degree d n)
  have hle_sum : E ≤ 2 * R := by
    rw [hE, hR, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_assoc, mul_comm (2 : ℝ≥0∞) (setup n d), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
    have hq0 : (P.G₀.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqtop : (P.G₀.order d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hnat : (P.G₀.order d : ℝ≥0∞) ≤ 2 * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show P.G₀.order d ≤ 2 * (P.G₀.order d - 1) by omega)
    calc (P.G₀.order d : ℝ≥0∞)⁻¹
        = ((P.G₀.order d : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
      _ ≤ (2 * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹) *
            (P.G₀.order d : ℝ≥0∞)⁻¹ := by
          gcongr
      _ = 2 * (((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) *
            ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹)) := by
          ring
  have hrem_top : R ≠ ⊤ := fun htop =>
    PMF.apply_ne_top (P.qDbdhiRealGame degree setup (qDbdhiIdentityTest P) n) true (by
      rw [hreal, htop, add_top])
  have hadv : R.toNNReal = Game.advantage (P.qDbdhiRealGame degree setup (qDbdhiIdentityTest P) n)
      (P.qDbdhiRandomGame degree setup (qDbdhiIdentityTest P) n) := by
    apply NNReal.eq
    rw [Game.coe_advantage]
    unfold Game.succProbability
    rw [hreal, hideal, ENNReal.toNNReal_add (hideal ▸ PMF.apply_ne_top _ _) hrem_top,
      NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
  rw [← hadv, ← ENNReal.toNNReal_ofNat, ← ENNReal.toNNReal_mul]
  exact ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hrem_top) hle_sum

/-- Under `PairingGroupFamily.QDBDHI`, the expected inverse group order
`(∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal` is negligible. -/
theorem QDBDHI.negligible_expected_inv_order {P : PairingGroupFamily} {degree : ℕ → ℕ}
    {setup : ℕ → PMF P.G₀.Desc} (hQDBDHI : P.QDBDHI degree setup) :
    Negligible fun n => (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal :=
  negligible_of_le
    ((hQDBDHI (qDbdhiIdentityTest P) (isPPT_qDbdhiIdentityTest P)).const_mul 2)
    (expected_inv_order_le_two_mul_advantage_qdbdhi P degree setup)

end Cslib.Crypto.PairingGroupFamily
