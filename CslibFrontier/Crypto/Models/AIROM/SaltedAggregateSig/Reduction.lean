/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.SimAdapter
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform -- shake: keep
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` Unforgeability Reduction for Salted BGLS Multi-Message Aggregate Signatures

Proves the concrete `(P, T)`-`BF-ROM` adaptive `EUF-CMA` and key-only `EUF-KOA` unforgeability
reductions for salted BGLS multi-message aggregate signatures over an abstract bilinear pairing
`pair : G0 ->_l[F] G1 ->_l[F] Gt` with homomorphism `psi : G1 ->_l[F] G0` satisfying
`forall pk, pair (psi pk) g1 = pair g0 pk`.

Combines the good-salt slice decomposition and query-preserving `aggToFdh` adapter in
`CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Adapter` and the co-CDH simulation adapter
in `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.SimAdapter` with
`SaltedFDH.bfrom_saltedFdh_le` (at `P = 0`, `Salt = Unit`, signing budget `q + (maxAgg - 1)`) to
reach the trapdoor-free co-CDH target games `saltedAggCDHGame` and `saltedAggKoaCDHGame`. Handles
`P = 0`, `T = 0`, `q = 0`, `maxAgg = 0`, and `|Salt| = 1` uniformly without a separate zero-query
proof.

**Scope note (tracked in #25914):** These query-bounded `BF-ROM` reductions carry no adversary
efficiency class or reduction efficiency certificate and target the proof-built co-CDH games
`saltedAggCDHGame` and `saltedAggKoaCDHGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedAggregateSig.bfrom_saltedAgg_le`: concrete `(P, T)`-`BF-ROM` adaptive
  aggregate `EUF-CMA` bound
  `P / |Salt| + (1 + (maxAgg - 1) * T) / |G0| + ((q + 1) * T) * Pr[saltedAggCDHGame]`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.bfrom_saltedAggKoa_le`: concrete `(P, T)`-`BF-ROM`
  key-only (`EUF-KOA`) aggregate bound
  `P / |Salt| + (1 + (maxAgg - 1) * T) / |G0| + T * Pr[saltedAggKoaCDHGame]`.
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal

section MainBFROM

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [DecidableEq G₀] in
private theorem bfrom_saltedAgg_eq_false_of_zero_or_empty {P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg q : ℕ)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (hbad : maxAgg = 0 ∨ IsEmpty M) :
    bfromGame O (saltedAggExp pair g₁ maxAgg q) B = PMF.pure false := by
  unfold bfromGame evalAgainstOracle
  exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ =>
    saltedAggExp_eq_false_of_zero_or_empty pair g₁ maxAgg q B H hbad).trans (PMF.bind_const _ _)

private noncomputable def cdhStep (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ)
    {P : ℕ} (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (a : Salt) (idx : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype G₀).bind fun y =>
    O.toPMF.bind fun H0 => (uniformOracle (SaltedAggEntry G₁ M) F).bind fun r =>
      ProbComp.eval do
        let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y idx B
          q [] none ⟨[], 0, none⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)

private noncomputable def cdhSaltSlice {P : ℕ} (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁)
    (maxAgg q T : ℕ) (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (a : Salt) : PMF Bool :=
  if hQ : 0 < maxAgg ∧ 0 < T then
    haveI : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) hQ.2⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype G₀).bind fun y => O.toPMF.bind fun H0 =>
        (uniformOracle (SaltedAggEntry G₁ M) F).bind fun r =>
          (PMF.uniformOfFintype (Fin ((q + 1) * T))).bind fun idx =>
            ProbComp.eval do
              let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y
                idx.val B q [] none ⟨[], 0, none⟩
              return match out with | none => false | some w => decide (w = (sk : F) • y)
  else PMF.pure false

omit [Nonempty Salt] in
private theorem goodSalt_aggExp_eq_fdh {P maxAgg q : ℕ} (m0 : M)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (a : Salt) (ha : a ∉ O.fixed.image Prod.fst) :
    ((PMF.uniformOfFintype Fˣ).bind fun sk => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none).run
        fun x => pure (H x))) =
      O.toPMF.bind fun H0 => (uniformOracle (SaltedAggEntry G₁ M) F).bind fun rOther =>
        bfromGame (⟨∅, Finset.card_empty.le, fun _ => 0⟩ : BitFixingOracle (Unit × M) G₀ 0)
          (saltedFdhExp (Salt := Unit) blsPerm (q + (maxAgg - 1)))
          (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) := by
  refine (congrArg (PMF.bind (PMF.uniformOfFintype Fˣ)) (funext fun sk =>
    toPMF_bind_aggAssemble O g₀ hg₀ ((sk : F) • g₁) a ha fun H =>
      ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none).run
        fun x => pure (H x)))).trans ((PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _)
          (funext fun H0 => (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _)
            (funext fun rOther => ?_)))))
  rw [bfromGame, evalAgainstOracle, BitFixingOracle.toPMF_empty_eq_uniformOracle, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun hHon => ?_)
  simp only [saltedFdhExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun sk => ?_)
  rw [Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
  exact eval_aggLoop_eq_fdh hpair hψ maxAgg q m0 a H0 rOther hHon sk B

omit [DecidableEq Gₜ] [Nonempty Salt] in
private theorem goodSalt_fdhTarget_le_cdh {P maxAgg q T : ℕ} (hM : 0 < maxAgg) (m0 : M)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    (((q + (maxAgg - 1) + 1) * T : ℕ) : ℝ≥0∞) *
        (O.toPMF.bind fun H0 => (uniformOracle (SaltedAggEntry G₁ M) F).bind fun rOther =>
          saltedFdhTargetInvertGame (fun s => blsPerm s) (q + (maxAgg - 1)) T
            (⟨∅, Finset.card_empty.le, fun _ => 0⟩ : BitFixingOracle (Unit × M) G₀ 0)
            (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)) true ≤
      (((maxAgg - 1) * T : ℕ) : ℝ≥0∞) * (Fintype.card G₀ : ℝ≥0∞)⁻¹ +
        (((q + 1) * T : ℕ) : ℝ≥0∞) * (cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a) true := by
  by_cases hT : 0 < T
  · have : Nonempty (Fin ((q + (maxAgg - 1) + 1) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
    have : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) hT⟩⟩
    let step := cdhStep g₀ ψ g₁ maxAgg q O B a
    have hcomm : _ = (PMF.uniformOfFintype (Fin ((q + (maxAgg - 1) + 1) * T))).bind fun i =>
        step i.val :=
      (congrArg (PMF.bind O.toPMF) (funext fun H0 => saltedFdhTarget_aggToFdh_eq g₀ hg₀ ψ g₁
        (psi_smul_g₁ hpair hψ) maxAgg q T hT m0 a H0 B)).trans ((PMF.bind_comm O.toPMF _ _).trans
        (congrArg (PMF.bind _) (funext fun idx => (PMF.bind_comm O.toPMF _ _).trans
          (congrArg (PMF.bind _) (funext fun sk => PMF.bind_comm O.toPMF _ _)))))
    have hcdh : cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a =
        (PMF.uniformOfFintype (Fin ((q + 1) * T))).bind fun i => step i.val := by
      simp only [cdhSaltSlice, dite_eq_left (⟨hM, hT⟩ : 0 < maxAgg ∧ 0 < T), step, cdhStep]
      exact (congrArg (PMF.bind _) (funext fun sk => (congrArg (PMF.bind _) (funext fun y =>
        (congrArg (PMF.bind _) (funext fun H0 => PMF.bind_comm _ _ _)).trans
          (PMF.bind_comm _ _ _))).trans (PMF.bind_comm _ _ _))).trans (PMF.bind_comm _ _ _)
    have heq : (q + (maxAgg - 1) + 1) * T = (q + 1) * T + (maxAgg - 1) * T := by ring
    have hL := Probability.PMF.card_mul_uniformOfFintype_bind_apply
      (α := Fin ((q + (maxAgg - 1) + 1) * T)) (fun i => step i.val) true
    have hR := Probability.PMF.card_mul_uniformOfFintype_bind_apply
      (fun i : Fin ((q + 1) * T) => step i.val) true
    rw [Fintype.card_fin] at hL hR
    rw [hcomm, hcdh, hL, hR, Fintype.sum_equiv (Fin.castOrderIso heq).toEquiv
      (fun i : Fin _ => step i.val true) (fun i : Fin _ => step i.val true) (fun _ => rfl),
      Fin.sum_univ_add, add_comm]
    refine add_le_add ((Finset.sum_le_sum fun j _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) le_rfl
    refine Probability.PMF.bind_apply_le_on_support _ fun sk _ => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype G₀)]
    refine Probability.PMF.bind_apply_le_on_support _ fun H0 _ => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype G₀)]
    refine Probability.PMF.bind_apply_le_on_support _ fun r _ => ?_
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ← ENNReal.coe_natCast,
      ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_le_coe]
    exact saltedAggSimLoop_unplanted_avg_le g₀ ψ g₁ maxAgg q a H0 r sk hB _
      (Nat.le_add_right _ _)
  · simp [Nat.eq_zero_of_not_pos hT]

omit [Nonempty Salt] in
private theorem goodSalt_agg_le {P maxAgg q T : ℕ} (hM : 0 < maxAgg) (m0 : M)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (ha : a ∉ O.fixed.image Prod.fst) :
    ((PMF.uniformOfFintype Fˣ).bind fun sk => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none).run
        fun x => pure (H x))) true ≤
      ((1 + (maxAgg - 1) * T : ℕ) : ℝ≥0∞) * (Fintype.card G₀ : ℝ≥0∞)⁻¹ +
        (((q + 1) * T : ℕ) : ℝ≥0∞) * (cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a) true := by
  rw [goodSalt_aggExp_eq_fdh m0 g₀ hg₀ ψ pair g₁ hpair hψ O B a ha]
  let c : ℝ≥0∞ := (((q + (maxAgg - 1) + 1) * T : ℕ) : ℝ≥0∞)
  let t H0 rOther := (saltedFdhTargetInvertGame (fun s => blsPerm s) (q + (maxAgg - 1)) T
    (⟨∅, Finset.card_empty.le, fun _ => 0⟩ : BitFixingOracle (Unit × M) G₀ 0)
    (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)) true
  simp only [PMF.bind_apply]
  refine (Probability.PMF.tsum_mul_mono_support O.toPMF
    (g := fun H0 => c * (∑' rO, (uniformOracle (SaltedAggEntry G₁ M) F) rO * t H0 rO) +
      (Fintype.card G₀ : ℝ≥0∞)⁻¹)
    fun H0 _ => (Probability.PMF.tsum_mul_mono_support (uniformOracle (SaltedAggEntry G₁ M) F)
      (g := fun rO => c * t H0 rO + (Fintype.card G₀ : ℝ≥0∞)⁻¹) fun rOther _ => ?_).trans_eq
      (Probability.PMF.tsum_mul_affine _ _ _ _)).trans
    (((Probability.PMF.tsum_mul_affine _ _ _ _).trans (add_comm _ _)).le.trans ?_)
  · have hr := bfrom_saltedFdh_le (q := q + (maxAgg - 1)) blsPerm
      ⟨∅, Finset.card_empty.le, fun _ => 0⟩ (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)
      (isQueryBounded_aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther hB)
    dsimp only [c, t]
    ennreal_to_real
    simpa only [Game.coe_succProbability, Nat.cast_zero, zero_div, zero_add, one_div,
      add_comm (Fintype.card G₀ : ℝ)⁻¹] using hr
  · simp only [c, t, ← PMF.bind_apply]
    refine (add_le_add le_rfl (goodSalt_fdhTarget_le_cdh hM m0 g₀ hg₀ ψ pair g₁
      hpair hψ O B hB a)).trans_eq (by
        push_cast
        ring)

omit [DecidableEq G₀] in
private theorem bfrom_saltedAgg_avg_salt {P maxAgg q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    bfromGame O (saltedAggExp pair g₁ maxAgg q) B =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype Fˣ).bind fun sk => O.toPMF.bind fun H =>
          ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none).run
            fun x => pure (H x)) := by
  simp only [bfromGame, evalAgainstOracle, saltedAggExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [PMF.bind_comm O.toPMF]
  refine (congrArg (PMF.bind (PMF.uniformOfFintype Fˣ)) (funext fun sk =>
    PMF.bind_comm O.toPMF _ _)).trans ?_
  exact PMF.bind_comm (PMF.uniformOfFintype Fˣ) (PMF.uniformOfFintype Salt) _

omit [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ] in
private theorem saltedAggCDHGame_avg_salt {P maxAgg q T : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    saltedAggCDHGame g₀ ψ g₁ maxAgg q T O B =
      (PMF.uniformOfFintype Salt).bind fun a => cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a := by
  by_cases hQ : 0 < maxAgg ∧ 0 < T
  · simp only [saltedAggCDHGame, cdhSaltSlice, dite_eq_left hQ]
    rw [congrArg (PMF.bind (PMF.uniformOfFintype Fˣ)) (funext fun sk =>
      PMF.bind_comm (PMF.uniformOfFintype G₀) (PMF.uniformOfFintype Salt) _)]
    exact PMF.bind_comm (PMF.uniformOfFintype Fˣ) (PMF.uniformOfFintype Salt) _
  · simp [saltedAggCDHGame, cdhSaltSlice, hQ, PMF.bind_const]

/-- **BF-ROM Salted BGLS Aggregate Signature `EUF-CMA` Reduction.** Against any `P`-bit-fixing
oracle `O` on `Salt x SaltedAggEntry G1 M -> G0`, every adaptive `q`-signing-query aggregate
adversary `B` making at most `T` random-oracle queries per round and outputting aggregates of size
at most `maxAgg` forges in `saltedAggExp` with probability at most
`P / |Salt| + (1 + (maxAgg - 1) * T) / |G0| + ((q + 1) * T) * Pr[saltedAggCDHGame]`. Handles
`P = 0`, `T = 0`, `q = 0`, `maxAgg = 0`, and `|Salt| = 1` cleanly. -/
public theorem bfrom_saltedAgg_le {P maxAgg q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedAggExp pair g₁ maxAgg q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((1 + (maxAgg - 1) * T : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (saltedAggCDHGame g₀ ψ g₁ maxAgg q T O B) : ℝ) := by
  by_cases hok : 0 < maxAgg ∧ Nonempty M
  · obtain ⟨hM, ⟨m0⟩⟩ := hok
    let badSalts : Finset Salt := O.fixed.image Prod.fst
    let base : ℝ≥0∞ := ((1 + (maxAgg - 1) * T : ℕ) : ℝ≥0∞) * (Fintype.card G₀ : ℝ≥0∞)⁻¹
    let k : ℝ≥0∞ := (((q + 1) * T : ℕ) : ℝ≥0∞)
    have henn : (bfromGame O (saltedAggExp pair g₁ maxAgg q) B) true ≤
        (P : ℝ≥0∞) * (Fintype.card Salt : ℝ≥0∞)⁻¹ +
          (base + k * (saltedAggCDHGame g₀ ψ g₁ maxAgg q T O B) true) := by
      rw [bfrom_saltedAgg_avg_salt, saltedAggCDHGame_avg_salt, PMF.bind_apply, PMF.bind_apply]
      refine (Probability.PMF.tsum_mul_mono_support (PMF.uniformOfFintype Salt) (g := fun a =>
        (if a ∈ badSalts then (1 : ℝ≥0∞) else 0) +
          (base + k * (cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a) true)) fun a _ => ?_).trans ?_
      · by_cases ha : a ∈ badSalts
        · exact (PMF.coe_le_one _ _).trans (by rw [ite_eq_left ha]; exact le_self_add)
        · rw [ite_eq_right ha, zero_add]
          exact goodSalt_agg_le hM m0 g₀ hg₀ ψ pair g₁ hpair hψ O B hB a ha
      rw [tsum_congr (fun a => mul_add _ _ _), tsum_add]
      refine add_le_add ((Probability.PMF.tsum_mul_le_card_mul_add (PMF.uniformOfFintype Salt)
        (fun a => (PMF.uniformOfFintype_apply (α := Salt) a).le) badSalts (B := 0)
        fun a => by simp).trans ((add_zero _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          ((Finset.card_image_le (f := Prod.fst)).trans O.card_le)) zero_le)))
        (le_of_eq (by rw [tsum_congr (fun a => by rw [add_comm base]),
          Probability.PMF.tsum_mul_affine, add_comm]))
    rw [Game.coe_succProbability, Game.coe_succProbability]
    dsimp only [base, k] at henn
    ennreal_to_real at henn
    simp only [← div_eq_mul_inv] at henn
    linarith
  · rw [bfrom_saltedAgg_eq_false_of_zero_or_empty pair g₁ maxAgg q O B
      (if hM : 0 < maxAgg then Or.inr (not_nonempty_iff.mp fun h => hok ⟨hM, h⟩)
       else Or.inl (Nat.eq_zero_of_not_pos hM)), Game.succProbability, PMF.pure_apply,
      ite_eq_right (by decide : ¬ (true = false)), ENNReal.toNNReal_zero, NNReal.coe_zero]
    positivity

/-- **BF-ROM Salted BGLS Aggregate Signature Key-Only (`EUF-KOA`) Reduction.** Against any
`P`-bit-fixing oracle `O`, every `T`-query key-only aggregate adversary `B` outputting aggregates
of size at most `maxAgg` forges in `saltedAggKoaExp` with probability at most
`P / |Salt| + (1 + (maxAgg - 1) * T) / |G0| + T * Pr[saltedAggKoaCDHGame]`. Handles `P = 0`,
`T = 0`, `maxAgg = 0`, and `|Salt| = 1` cleanly. -/
public theorem bfrom_saltedAggKoa_le {P maxAgg T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggKoaOnline G₁ Salt M G₀)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedAggKoaExp pair g₁ maxAgg) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((1 + (maxAgg - 1) * T : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        (T : ℝ) *
          (Game.succProbability (saltedAggKoaCDHGame g₀ ψ g₁ maxAgg T O B) : ℝ) := by
  have hExp : bfromGame O (saltedAggKoaExp pair g₁ maxAgg) B =
      bfromGame O (saltedAggExp pair g₁ maxAgg 0) (saltedAggKoaToCma B) := rfl
  have hCdh : saltedAggKoaCDHGame g₀ ψ g₁ maxAgg T O B =
      saltedAggCDHGame g₀ ψ g₁ maxAgg 0 T O (saltedAggKoaToCma B) := rfl
  rw [hExp, hCdh]
  simpa only [zero_add, one_mul] using bfrom_saltedAgg_le (q := 0) g₀ hg₀ ψ pair g₁ hpair hψ O
    (saltedAggKoaToCma B) (isQueryBounded_saltedAggKoaToCma hB)

end MainBFROM

end Cslib.Crypto.AIROM.SaltedAggregateSig
