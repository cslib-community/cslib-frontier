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
import CslibFrontier.Probability.PMF.Uniform -- shake: keep
import CslibFrontier.Probability.PMF.UniformEval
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

## Main results

* `Cslib.Crypto.AIROM.SaltedAggregateSig.bfrom_saltedAgg_le`: concrete `(P, T)`-`BF-ROM` adaptive
  aggregate `EUF-CMA` bound `P / |Salt| + 1 / |G0| + ((q + maxAgg) * T) * Pr[saltedAggCDHGame]`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.bfrom_saltedAggKoa_le`: concrete `(P, T)`-`BF-ROM`
  key-only (`EUF-KOA`) aggregate bound `P / |Salt| + 1 / |G0| + (maxAgg * T) *
  Pr[saltedAggKoaCDHGame]`.
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH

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

private noncomputable def cdhSaltSlice {P : ℕ} (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁)
    (maxAgg q T : ℕ) (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (a : Salt) : PMF Bool :=
  if hQ : 0 < maxAgg ∧ 0 < T then
    haveI : Nonempty (Fin ((q + maxAgg) * T)) :=
      ⟨⟨0, Nat.mul_pos (Nat.add_pos_right q hQ.1) hQ.2⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype G₀).bind fun y => O.toPMF.bind fun H0 =>
        (uniformOracle (SaltedAggEntry G₁ M) F).bind fun r =>
          (PMF.uniformOfFintype (Fin ((q + maxAgg) * T))).bind fun idx =>
            ProbComp.eval do
              let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y
                idx.val B q [] none ⟨[], 0, none⟩
              return match out with | none => false | some w => decide (w = (sk : F) • y)
  else PMF.pure false

private theorem uniform_unit_bind {α : Type} (f : Unit → PMF α) :
    (PMF.uniformOfFintype Unit).bind f = f () := by
  have hu : PMF.uniformOfFintype Unit = PMF.pure () := by
    ext ⟨⟩
    simp
  rw [hu, PMF.pure_bind]

private theorem pmf_bind_pull_third {α β γ δ : Type} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : α → β → γ → PMF δ) :
    (p.bind fun a => q.bind fun b => r.bind fun c => f a b c) =
      r.bind fun c => p.bind fun a => q.bind fun b => f a b c :=
  (congrArg (PMF.bind p) (funext fun _ => PMF.bind_comm q r _)).trans (PMF.bind_comm p r _)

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
  rw [uniform_unit_bind, saltedFdhLoop, aggToFdh]
  refine (eval_aggLoop_eq_fdhCont hpair hψ maxAgg q m0 a H0 rOther hHon sk B q [] none
    (by simp)).trans ?_
  congr 3
  funext resp
  cases resp with
  | forge _ _ => simp
  | sign _ _ => cases (q + (maxAgg - 1)) <;> rfl

omit [DecidableEq Gₜ] [Nonempty Salt] in
private theorem goodSalt_fdhTarget_eq_cdh {P maxAgg q T : ℕ} (hM : 0 < maxAgg) (m0 : M)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (a : Salt) :
    (O.toPMF.bind fun H0 => (uniformOracle (SaltedAggEntry G₁ M) F).bind fun rOther =>
      saltedFdhTargetInvertGame (fun s => blsPerm s) (q + (maxAgg - 1)) T
        (⟨∅, Finset.card_empty.le, fun _ => 0⟩ : BitFixingOracle (Unit × M) G₀ 0)
        (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)) =
      cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a := by
  have hQeq : (q + (maxAgg - 1) + 1) * T = (q + maxAgg) * T := by
    rw [show q + (maxAgg - 1) + 1 = q + maxAgg by omega]
  by_cases hT : 0 < T
  · have hQ : 0 < (q + (maxAgg - 1) + 1) * T := hQeq ▸ Nat.mul_pos (Nat.add_pos_right q hM) hT
    have : Nonempty (Fin ((q + maxAgg) * T)) := ⟨⟨0, Nat.mul_pos (Nat.add_pos_right q hM) hT⟩⟩
    have : Nonempty (Fin ((q + (maxAgg - 1) + 1) * T)) := ⟨⟨0, hQ⟩⟩
    unfold saltedFdhTargetInvertGame cdhSaltSlice
    simp only [dite_eq_left hQ, dite_eq_left (⟨hM, hT⟩ : 0 < maxAgg ∧ 0 < T), uniform_unit_bind]
    refine (pmf_bind_pull_third _ _ _ _).trans (congrArg (PMF.bind _) (funext fun sk =>
      (pmf_bind_pull_third _ _ _ _).trans (congrArg (PMF.bind _) (funext fun y =>
        congrArg (PMF.bind _) (funext fun H0 =>
          (congrArg (PMF.bind _) (funext fun rOther => ?_)).trans
            (bind_mergeTable ((sk : F) • g₁) _))))))
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => _) fun H0_fdh _ => ?_).trans
      (PMF.bind_const _ _)
    rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv (scalarTableEquiv g₀ hg₀ sk),
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun rHon => ?_)
    rw [← Probability.PMF.uniformOfFintype_map_equiv (Fin.castOrderIso hQeq).toEquiv, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun idx => ?_)
    rw [saltedFdhSimLoop, aggToFdh]
    simp only [Function.comp_def, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
    refine Eq.trans ?_ (eval_simLoop_eq_fdhSim hg₀ hpair hψ maxAgg q m0 sk a H0 rOther H0_fdh rHon
      y idx.val B q [] none ⟨[], 0, none⟩ (by simp)).symm
    congr 2
    funext ⟨resp, s'⟩
    cases resp with
    | forge _ _ => rfl
    | sign _ _ =>
      dsimp only
      generalize (idx : ℕ) = idxVal
      cases (q + (maxAgg - 1)) <;> rfl
  · simp [Nat.eq_zero_of_not_pos hT, saltedFdhTargetInvertGame, cdhSaltSlice]

omit [Nonempty Salt] in
private theorem goodSalt_agg_le {P maxAgg q T : ℕ} (hM : 0 < maxAgg) (m0 : M)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (ha : a ∉ O.fixed.image Prod.fst) :
    (((PMF.uniformOfFintype Fˣ).bind fun sk => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none).run
        fun x => pure (H x))) true).toReal ≤
      1 / (Fintype.card G₀ : ℝ) +
        (((q + maxAgg) * T : ℕ) : ℝ) * (cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a true).toReal := by
  rw [goodSalt_aggExp_eq_fdh m0 g₀ hg₀ ψ pair g₁ hpair hψ O B a ha,
    ← goodSalt_fdhTarget_eq_cdh hM m0 g₀ hg₀ ψ pair g₁ hpair hψ O B a]
  simp only [Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun rOther _ => mul_le_mul_of_nonneg_left (by
      simpa only [Game.coe_succProbability, Nat.cast_zero, zero_div, zero_add,
        show q + (maxAgg - 1) + 1 = q + maxAgg by omega] using
        bfrom_saltedFdh_le (q := q + (maxAgg - 1)) blsPerm ⟨∅, Finset.card_empty.le, fun _ => 0⟩
          (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)
          (isQueryBounded_aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther hB))
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul,
    mul_left_comm _ (((q + maxAgg) * T : ℕ) : ℝ), ← Finset.mul_sum]

omit [DecidableEq G₀] in
private theorem bfrom_saltedAgg_avg_salt {P maxAgg q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    (Game.succProbability (bfromGame O (saltedAggExp pair g₁ maxAgg q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        (((PMF.uniformOfFintype Fˣ).bind fun sk => O.toPMF.bind fun H =>
          ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none).run
            fun x => pure (H x))) true).toReal := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle]
  have hcomm : (O.toPMF.bind fun H => ProbComp.eval ((saltedAggExp pair g₁ maxAgg q B).run
      fun x => pure (H x))) = (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype Fˣ).bind fun sk => O.toPMF.bind fun H => ProbComp.eval
        ((saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none).run fun x => pure (H x)) := by
    simp only [saltedAggExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    exact pmf_bind_pull_third _ _ _ _
  rw [hcomm, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]

omit [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ] in
private theorem saltedAggCDHGame_avg_salt {P maxAgg q T : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    (Game.succProbability (saltedAggCDHGame g₀ ψ g₁ maxAgg q T O B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        (cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a true).toReal := by
  by_cases hQ : 0 < maxAgg ∧ 0 < T
  · have : Nonempty (Fin ((q + maxAgg) * T)) :=
      ⟨⟨0, Nat.mul_pos (Nat.add_pos_right q hQ.1) hQ.2⟩⟩
    have hcomm : saltedAggCDHGame g₀ ψ g₁ maxAgg q T O B =
        (PMF.uniformOfFintype Salt).bind fun a => cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a := by
      simp only [saltedAggCDHGame, cdhSaltSlice, dite_eq_left hQ]
      exact pmf_bind_pull_third _ _ _ _
    rw [Game.coe_succProbability, hcomm, Probability.PMF.bind_apply_toReal]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  · simp [saltedAggCDHGame, cdhSaltSlice, hQ, Game.succProbability]

/-- **BF-ROM Salted BGLS Aggregate Signature `EUF-CMA` Reduction.** Against any `P`-bit-fixing
oracle `O` on `Salt x SaltedAggEntry G1 M -> G0`, every adaptive `q`-signing-query aggregate
adversary `B` making at most `T` random-oracle queries per round and outputting aggregates of size
at most `maxAgg` forges in `saltedAggExp` with probability at most
`P / |Salt| + 1 / |G0| + ((q + maxAgg) * T) * Pr[saltedAggCDHGame]`. Handles `P = 0`, `T = 0`,
`q = 0`, `maxAgg = 0`, and `|Salt| = 1` cleanly. -/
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
        1 / (Fintype.card G₀ : ℝ) +
        (((q + maxAgg) * T : ℕ) : ℝ) *
          (Game.succProbability (saltedAggCDHGame g₀ ψ g₁ maxAgg q T O B) : ℝ) := by
  by_cases hok : 0 < maxAgg ∧ Nonempty M
  · obtain ⟨hM, ⟨m0⟩⟩ := hok
    let badSalts : Finset Salt := O.fixed.image Prod.fst
    have hbad_le : (badSalts.card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
    have hS_ne : (Fintype.card Salt : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := Salt)
    rw [bfrom_saltedAgg_avg_salt pair g₁ O B, saltedAggCDHGame_avg_salt g₀ ψ g₁ O B]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun a =>
        (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card G₀ : ℝ) +
          (((q + maxAgg) * T : ℕ) : ℝ) * (cdhSaltSlice g₀ ψ g₁ maxAgg q T O B a true).toReal)
        fun a _ => by
          by_cases ha : a ∈ badSalts
          · rw [ite_eq_left ha]
            exact le_add_of_le_of_nonneg
              (le_add_of_le_of_nonneg (Probability.PMF.toReal_apply_le_one _ _) (by positivity))
              (by positivity)
          · rw [ite_eq_right ha, zero_add]
            exact goodSalt_agg_le hM m0 g₀ hg₀ ψ pair g₁ hpair hψ O B hB a ha)
      (by positivity)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, mul_add, mul_add, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hS_ne,
      one_mul, mul_left_comm]
    gcongr
  · have hbad : maxAgg = 0 ∨ IsEmpty M := by
      by_cases hM : 0 < maxAgg
      · exact Or.inr (not_nonempty_iff.mp fun h => hok ⟨hM, h⟩)
      · exact Or.inl (Nat.eq_zero_of_not_pos hM)
    rw [bfrom_saltedAgg_eq_false_of_zero_or_empty pair g₁ maxAgg q O B hbad]
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero, NNReal.coe_zero]
    positivity

/-- **BF-ROM Salted BGLS Aggregate Signature Key-Only (`EUF-KOA`) Reduction.** Against any
`P`-bit-fixing oracle `O`, every `T`-query key-only aggregate adversary `B` outputting aggregates
of size at most `maxAgg` forges in `saltedAggKoaExp` with probability at most
`P / |Salt| + 1 / |G0| + (maxAgg * T) * Pr[saltedAggKoaCDHGame]`. Handles `P = 0`, `T = 0`,
`maxAgg = 0`, and `|Salt| = 1` cleanly. -/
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
        1 / (Fintype.card G₀ : ℝ) +
        ((maxAgg * T : ℕ) : ℝ) *
          (Game.succProbability (saltedAggKoaCDHGame g₀ ψ g₁ maxAgg T O B) : ℝ) := by
  have hExp : bfromGame O (saltedAggKoaExp pair g₁ maxAgg) B =
      bfromGame O (saltedAggExp pair g₁ maxAgg 0) (saltedAggKoaToCma B) := rfl
  have hCdh : saltedAggKoaCDHGame g₀ ψ g₁ maxAgg T O B =
      saltedAggCDHGame g₀ ψ g₁ maxAgg 0 T O (saltedAggKoaToCma B) := rfl
  rw [hExp, hCdh]
  simpa only [zero_add] using bfrom_saltedAgg_le (q := 0) g₀ hg₀ ψ pair g₁ hpair hψ O
    (saltedAggKoaToCma B) (isQueryBounded_saltedAggKoaToCma hB)

end MainBFROM

end Cslib.Crypto.AIROM.SaltedAggregateSig
