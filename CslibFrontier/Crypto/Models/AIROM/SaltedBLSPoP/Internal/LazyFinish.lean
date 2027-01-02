/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyCompile
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyEager
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyQueries
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Single-Good-Salt Bound (`goodSalt_blsPop_le_sim`) for Salted PoP-BLS

Internal helper completing `goodSalt_blsPop_le_sim`: couples a single planted `y` and fixed
`rStar` (`fixedStar_y_le`), presamples `y` and sums over planting indices
(`goodSalt_blsPop_fixedStar_le`), and averages over uniform `rStar : F`.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal NNReal Probability

section Finish

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private theorem eval_uniform_sumResp_split [Fintype F] [DecidableEq F]
    {M G₁ : Type} [Fintype M] [Fintype G₁] [DecidableEq M] [DecidableEq G₁]
    (p : ProbOracleComp (SimResp F M G₁) Bool) :
    (do let t ← PMF.uniformOfFintype ((q : M ⊕ G₁) → SimResp F M G₁ q)
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (t q))
          p) true =
      ∑ rSig : M → F, uniformOracle M F rSig *
        ∑ rPop : G₁ → Fˣ, uniformOracle G₁ Fˣ rPop *
          ProbComp.eval (p.run fun q => pure (combineSimResp rSig rPop q)) true := by
  let e : (M → F) × (G₁ → Fˣ) ≃ ((q : M ⊕ G₁) → SimResp F M G₁ q) :=
    { toFun := fun (rS, rP) => combineSimResp rS rP
      invFun := fun t => (fun m => t (.inl m), fun pk => t (.inr pk))
      left_inv := fun (_, _) => by ext <;> rfl
      right_inv := fun t => funext fun q => by cases q <;> rfl }
  change ((PMF.uniformOfFintype ((q : M ⊕ G₁) → SimResp F M G₁ q)).bind fun t => _) true = _
  rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map,
    ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp_rw [PMF.bind_map]
  simp only [PMF.bind_apply, tsum_fintype, uniformOracle, Function.comp_def, e]
  refine Finset.sum_congr rfl fun rSig _ => congrArg _ (Finset.sum_congr rfl fun rPop _ =>
    congrArg _ (congrArg (fun ν : PMF Bool => ν true)
      (ProbOracleComp.interpret_pure_eq_eval_run _ (fun q => combineSimResp rSig rPop q))))

/-- Single-`(rStar, idx, y)` coupling bound from `compileBLSLoopOpt` to `saltedBLSPoPSimLoop`. -/
public theorem fixedStar_y_le [Fintype F] [DecidableEq F]
    [Fintype G₀] [Nonempty G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [DecidableEq Salt] [Fintype M] [DecidableEq M] [DecidableEq Gₜ]
    {k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State}
    (idx : Fin ((q + 1) * (T + 1))) (y : G₀) :
    (∑' p : Option M × BLSPlantState M G₁ G₀,
      ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx.val)
        (compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none)
        ⟨fun _ => none, [], [], none, false⟩ p *
        match p.1 with
        | none => 0
        | some m => if p.2.planted.map Prod.fst = some m ∧ ¬p.2.aborted then 1 else 0) ≤
    (if y = 0 then (1 : ENNReal) else 0) +
    (if y = 0 then 0 else
      ∑ rSig : M → F, uniformOracle M F rSig *
        ∑ rPop : G₁ → Fˣ, uniformOracle G₁ Fˣ rPop *
          ProbComp.eval (do
            let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
              rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
            return match out with | none => false | some w => decide (w = (sk : F) • y)) true) := by
  let prog := compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none
  let s₀ : BLSPlantState M G₁ G₀ := ⟨fun _ => none, [], [], none, false⟩
  by_cases hy : y = 0
  · subst hy
    simp only [↓reduceIte, add_zero]
    refine (tsum_le_tsum fun p => mul_le_of_le_one_right zero_le ?_).trans_eq (PMF.tsum_coe _)
    cases p.1 with | none => exact zero_le | some _ => dsimp only; split_ifs <;> norm_num
  · simp only [hy, ↓reduceIte, zero_add]
    have hrel0 : simRel (F := F) g₀ y s₀ (fun _ => none) ⟨[], 0, none⟩ :=
      ⟨rfl, rfl, fun _ _ h => by simp [s₀] at h, fun _ h => by simp at h,
        fun _ => by simp [s₀], fun _ => by simp, (fun _ h => by cases h), fun _ => rfl⟩
    have h1 := compileBLSLoopOpt_le_compileSim hg₀ hy pair g₁ k (sk : F) a H0 rStar idx.val
      B q [] none s₀ (fun _ => none) ⟨[], 0, none⟩ hrel0
    have hle1 : (∑' p : Option M × BLSPlantState M G₁ G₀,
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx.val) prog s₀ p *
          match p.1 with
          | none => 0
          | some m => if p.2.planted.map Prod.fst = some m ∧ ¬p.2.aborted then 1 else 0) ≤
        ((ProbOracleComp.runWith
          (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
          (compileSimWithPoP pair g₀ g₁ k (sk : F) a H0 rStar y idx.val B q [] none
            ⟨[], 0, none⟩) (fun _ => none)).map Prod.fst) true := by
      refine (tsum_congr fun p => ?_).le.trans h1
      by_cases hp : p ∈ (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx.val) prog
          s₀).support
      · have hpy := runWith_blsTrackPlant_planted_eq y idx.val prog s₀
          (fun _ _ h => by simp [s₀] at h) hp
        cases p.1 with
        | none => rfl
        | some m => simp [prog, planted_map_fst_iff hpy]
      · rw [show (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx.val) prog s₀) p = 0 by
          simpa only [PMF.mem_support_iff, not_not] using hp]
        simp only [zero_mul]
    rw [← congrArg (fun ν : PMF Bool => ν true)
      (RandomOracle.uniform_interpret_prob_eq_lazy (Response := SimResp F M G₁)
        (compileSimWithPoP pair g₀ g₁ k (sk : F) a H0 rStar y idx.val B q [] none
          ⟨[], 0, none⟩)), eval_uniform_sumResp_split (F := F)] at hle1
    exact hle1.trans (Finset.sum_le_sum fun rSig _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun rPop _ => mul_le_mul_of_nonneg_left
        (compileSimWithPoP_eager_le hpair k (sk : F) a H0 rSig rPop rStar y idx.val B q []
          none ⟨[], 0, none⟩) zero_le) zero_le)

private theorem presample_y_idx_le [Fintype F] [DecidableEq F]
    [Fintype G₀] [Nonempty G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [DecidableEq Salt] [Fintype M] [DecidableEq M] [DecidableEq Gₜ]
    {k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (idx : Fin ((q + 1) * (T + 1))) :
    (∑' p : Option M × BLSPlantState M G₁ G₀,
      ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) idx.val)
        (compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none)
        ⟨fun _ => none, [], [], none, false⟩ p *
        match p.1 with
        | none => 0
        | some m => if (∃ x, p.2.planted = some (m, x)) ∧ p.2.aborted = false then 1 else 0) ≤
      (Fintype.card G₀ : ENNReal)⁻¹ +
      (Fintype.card G₀ : ENNReal)⁻¹ * ∑ y : G₀, if y = 0 then 0 else
        ∑ rSig : M → F, uniformOracle M F rSig *
          ∑ rPop : G₁ → Fˣ, uniformOracle G₁ Fˣ rPop *
            ProbComp.eval (do
              let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
              return match out with
                | none => false
                | some w => decide (w = (sk : F) • y)) true := by
  let prog := compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none
  let s₀ : BLSPlantState M G₁ G₀ := ⟨fun _ => none, [], [], none, false⟩
  rw [runWith_blsTrackPlant_presample_y idx.val prog, Probability.PMF.tsum_bind_mul, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply]
  rw [← Finset.mul_sum]
  have hsum_y : ∑ y : G₀, ∑' p : Option M × BLSPlantState M G₁ G₀,
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx.val) prog s₀ p *
          (match p.1 with
          | none => 0
          | some m => if (∃ x, p.2.planted = some (m, x)) ∧ p.2.aborted = false then 1 else 0) ≤
      ∑ y : G₀, ((if y = 0 then (1 : ENNReal) else 0) +
        if y = 0 then 0 else ∑ rSig : M → F, uniformOracle M F rSig *
          ∑ rPop : G₁ → Fˣ, uniformOracle G₁ Fˣ rPop *
            ProbComp.eval (do
              let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
              return match out with | none => false | some w => decide (w = (sk : F) • y)) true) :=
    Finset.sum_le_sum fun y _ => le_trans
      (tsum_congr fun p => by
        dsimp only [prog, s₀]
        cases p.1 <;> simp [Option.map_eq_some_iff]).le
      (fixedStar_y_le (k := k) (q := q) (B := B) g₀ hg₀ pair g₁ hpair sk a H0 rStar idx y)
  refine (mul_le_mul_of_nonneg_left hsum_y zero_le).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), mul_add,
    mul_one]

omit [AddCommGroup G₀] [AddCommGroup G₁] in
private theorem goodSalt_fixedStar_eager_eq [Fintype G₀] [Nonempty G₀]
    [Fintype G₁] [DecidableEq G₁] [Fintype M] [DecidableEq M]
    (prog : ProbOracleComp (fun _ : PopQ M G₁ => G₀) (Option M)) :
    ((uniformOracle (M ⊕ G₁) G₀).bind fun h =>
      ProbComp.eval ((Option.isSome <$> prog).run fun q => pure (h (collapsePopQ q)))) true =
    ((ProbOracleComp.runWith (RandomOracle.answer (popDistReal M G₁ G₀))
      (Option.isSome <$> ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (spec := fun _ : M ⊕ G₁ => G₀) (collapsePopQ q)) prog)
      (fun _ => none)).map Prod.fst) true := by
  classical
  have hpop : popDistReal M G₁ G₀ = fun _ => PMF.uniformOfFintype G₀ :=
    funext fun x => by cases x <;> rfl
  rw [hpop, ← congrArg (fun ν : PMF Bool => ν true)
    (RandomOracle.uniform_interpret_prob_eq_lazy (Response := fun _ : M ⊕ G₁ => G₀) _)]
  refine congrArg (fun ν : PMF Bool => ν true) (congrArg (PMF.bind _) (funext fun h => ?_))
  rw [ProbOracleComp.interpret_pure_eq_eval_run]
  conv_rhs => rw [ProbOracleComp.run_map, ProbOracleComp.run_simulate]
  simp only [ProbOracleComp.run_query, ProbOracleComp.run_map]

/-- Single-`rStar` good-salt bound summing over uniform `y` and planting index `idx`. -/
public theorem goodSalt_blsPop_fixedStar_le [Fintype F] [DecidableEq F]
    [Fintype G₀] [Nonempty G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [DecidableEq Salt] [Fintype M] [DecidableEq M] [DecidableEq Gₜ]
    {k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ((uniformOracle (M ⊕ G₁) G₀).bind fun h =>
      ProbComp.eval ((Option.isSome <$>
        compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none).run
        fun q => pure (h (collapsePopQ q)))) true ≤
      (((q + 1) * (2 * T + 1) + k : ℕ) : ENNReal) / (Fintype.card G₀ : ENNReal) +
      (Fintype.card G₀ : ENNReal)⁻¹ * ∑ y : G₀, if y = 0 then 0 else
        ∑ rSig : M → F, uniformOracle M F rSig *
          ∑ rPop : G₁ → Fˣ, uniformOracle G₁ Fˣ rPop *
            ∑ idx : Fin ((q + 1) * (T + 1)),
              ProbComp.eval (do
                let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                  rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                return match out with
                  | none => false
                  | some w => decide (w = (sk : F) • y)) true := by
  let prog := compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none
  let progM := ProbOracleComp.simulate
    (fun q => ProbOracleComp.query (spec := fun _ : M ⊕ G₁ => G₀) (collapsePopQ q)) prog
  have hGcard : 1 < Fintype.card G₀ := by
    rw [← Fintype.card_of_bijective hg₀]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hpopCost : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (isInrCost (M := M) (G₁ := G₁))) (Option.isSome <$> progM)
      ((q + 1) * T + k) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr <| ProbOracleComp.isCostBounded_simulate
      (fun x => by
        cases x <;>
          exact (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [isInrCost, isPopQCost, collapsePopQ]))
      (isCostBounded_compile_pop pair g₁ k (sk : F) a H0 (rStar • g₀) hB q [] none)
  let s₀ : BLSPlantState M G₁ G₀ := ⟨fun _ => none, [], [], none, false⟩
  have hprob : ((ProbOracleComp.runWith (RandomOracle.answer (popDistNZ M G₁ G₀))
        (Option.isSome <$> progM) (fun _ => none)).map Prod.fst) true ≤
      ∑ idx : Fin ((q + 1) * (T + 1)),
        ∑' p : Option M × BLSPlantState M G₁ G₀,
          ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) idx.val) prog s₀ p *
            match p.1 with
            | none => 0
            | some m =>
              if (∃ x, p.2.planted = some (m, x)) ∧ p.2.aborted = false then 1 else 0 := by
    simp only [prog, progM, s₀, runWith_map, PMF.map_comp, Function.comp_def]
    refine (prob_compile_eq_sum_idx_le (k := k) (q := q) pair g₁ (sk : F) a H0
      (rStar • g₀) hB).trans_eq ?_
    refine Finset.sum_congr rfl fun _ _ => tsum_congr fun p => congrArg (_ * ·) ?_
    cases p.1 <;> simp [Option.map_eq_some_iff]
  rw [goodSalt_fixedStar_eager_eq prog]
  refine (runWith_answer_distReal_le_distNZ hGcard (Option.isSome <$> progM) hpopCost
    (fun _ => none)).trans ((add_le_add le_rfl hprob).trans ?_)
  have hsum := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) =>
    presample_y_idx_le (k := k) (q := q) (T := T) (B := B) g₀ hg₀ pair g₁ hpair sk a H0 rStar idx
  have hcard_idx : (((q + 1) * (T + 1) : ℕ) : ENNReal) / (Fintype.card G₀ : ENNReal) =
      ∑ _idx : Fin ((q + 1) * (T + 1)), (Fintype.card G₀ : ENNReal)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  rw [Finset.sum_add_distrib, ← hcard_idx, ← Finset.mul_sum, Finset.sum_comm] at hsum
  refine (add_le_add le_rfl hsum).trans_eq ?_
  have hadd : (((q + 1) * T + k : ℕ) : ENNReal) / (Fintype.card G₀ : ENNReal) +
      (((q + 1) * (T + 1) : ℕ) : ENNReal) / (Fintype.card G₀ : ENNReal) =
      (((q + 1) * (2 * T + 1) + k : ℕ) : ENNReal) / (Fintype.card G₀ : ENNReal) := by
    rw [← ENNReal.add_div]
    congr 1
    exact_mod_cast (by ring : (q + 1) * T + k + (q + 1) * (T + 1) = (q + 1) * (2 * T + 1) + k)
  rw [← add_assoc, hadd]
  congr 2
  refine Finset.sum_congr rfl fun y _ => by
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm

private theorem uniform_update_compile_eq [Fintype G₀] [Nonempty G₀]
    [Fintype G₁] [DecidableEq G₁] [DecidableEq Salt] [Fintype M] [DecidableEq M] [DecidableEq Gₜ]
    {k q : ℕ} (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : Fˣ) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) (rStar : F) :
    ((PMF.uniformOfFintype (M ⊕ G₁ → G₀)).map
        (Function.update · (.inr ((sk : F) • g₁)) (rStar • g₀))).bind (fun h =>
      ProbComp.eval ((blsMultiSigLoop true pair g₁ k (sk : F) a
        ((sk : F) • h (.inr ((sk : F) • g₁))) B q [] none).run
        fun x => pure (blsPlantSlice a H0 h x))) =
    (uniformOracle (M ⊕ G₁) G₀).bind fun h =>
      ProbComp.eval ((Option.isSome <$>
        compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none).run
        fun q => pure (h (collapsePopQ q))) := by
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun h => ?_)
  dsimp only [Function.comp_def]
  have hupd := run_compileBLSLoopOpt_eq pair g₁ k (sk : F) a H0
    (Function.update h (.inr ((sk : F) • g₁)) (rStar • g₀)) B q [] none
  rw [Function.update_self] at hupd
  rw [Function.update_self]
  refine hupd.symm.trans ?_
  have hno := queriesSatisfy_compile_no_pkStar pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none
  have hnoMap : ProbOracleComp.QueriesSatisfy (fun q => q ≠ .inr ((sk : F) • g₁))
      (Option.isSome <$> compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none) := by
    rw [map_eq_pure_bind]
    exact OracleComp.QueriesSatisfy.bind hno fun _ => OracleComp.QueriesSatisfy.pure _
  exact hnoMap.eval_run_congr fun q hq => by
    have hne : collapsePopQ q ≠ Sum.inr ((sk : F) • g₁) := by
      rcases q with ⟨_, _⟩ | pk
      · simp [collapsePopQ]
      · simpa [collapsePopQ] using hq
    simp [Function.update_of_ne hne]

private theorem toReal_nested_sum_eq {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (u1 : α → ENNReal) (u2 : β → ENNReal)
    (hu1 : ∀ a, u1 a ≠ ⊤) (hu2 : ∀ b, u2 b ≠ ⊤) (f : γ → α → β → δ → ENNReal)
    (hf : ∀ c a b d, f c a b d ≠ ⊤) :
    (∑ c : γ, ∑ a : α, u1 a * ∑ b : β, u2 b * ∑ d : δ, f c a b d).toReal =
      ∑ c : γ, ∑ a : α, (u1 a).toReal * ∑ b : β, (u2 b).toReal * ∑ d : δ, (f c a b d).toReal := by
  rw [ENNReal.toReal_sum fun _ _ => by finiteness]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [ENNReal.toReal_sum fun _ _ => by finiteness]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => by finiteness]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => by finiteness]

/-- **Single-Good-Salt Bound for Salted PoP-BLS (`T >= 1`).** On any good salt slice `a` with
uniform `H(a, .) : M + G1 -> G0`, bounds the `q`-signing-query multi-signature forgery probability
by `((q + 1) * (2 * T + 1) + k) / |G0|` plus the sum over `idx : Fin ((q + 1) * (T + 1))` of the
trapdoor-free co-CDH simulation probability `saltedBLSPoPSimLoop`. -/
public theorem goodSalt_blsPop_le_sim [Fintype F] [DecidableEq F]
    [Fintype G₀] [Nonempty G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [DecidableEq Salt] [Fintype M] [DecidableEq M] [DecidableEq Gₜ]
    {k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ h : M ⊕ G₁ → G₀, (uniformOracle (M ⊕ G₁) G₀ h).toReal *
        Pr[(blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • h (.inr ((sk : F) • g₁)))
          B q [] none).run fun x => pure (blsPlantSlice a H0 h x)] ≤
      (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
      (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, if y = 0 then (0 : ℝ) else
        (Fintype.card F : ℝ)⁻¹ * ∑ rStar : F,
          ∑ rSig : M → F, (uniformOracle M F rSig).toReal *
            ∑ rPop : G₁ → Fˣ, (uniformOracle G₁ Fˣ rPop).toReal *
              ∑ idx : Fin ((q + 1) * (T + 1)),
                Pr[do
                  let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                    rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                  return match out with
                    | none => false
                    | some w => decide (w = (sk : F) • y)] := by
  have hstar_le : ((uniformOracle (M ⊕ G₁) G₀).bind fun h =>
      ProbComp.eval ((blsMultiSigLoop true pair g₁ k (sk : F) a
        ((sk : F) • h (.inr ((sk : F) • g₁))) B q [] none).run
        fun x => pure (blsPlantSlice a H0 h x))) true ≤
      (((q + 1) * (2 * T + 1) + k : ℕ) : ENNReal) / (Fintype.card G₀ : ENNReal) +
      (Fintype.card G₀ : ENNReal)⁻¹ * ∑ y : G₀, if y = 0 then 0 else
        (Fintype.card F : ENNReal)⁻¹ * ∑ rStar : F,
          ∑ rSig : M → F, uniformOracle M F rSig *
            ∑ rPop : G₁ → Fˣ, uniformOracle G₁ Fˣ rPop *
              ∑ idx : Fin ((q + 1) * (T + 1)),
                ProbComp.eval (do
                  let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                    rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                  return match out with
                  | none => false
                  | some w => decide (w = (sk : F) • y)) true := by
    rw [show uniformOracle (M ⊕ G₁) G₀ = PMF.uniformOfFintype (M ⊕ G₁ → G₀) from rfl,
      ← Probability.PMF.uniformOfFintype_update (ι := M ⊕ G₁) (γ := G₀) (.inr ((sk : F) • g₁)),
      ← map_smul_eq_uniform hg₀, PMF.bind_map, PMF.bind_bind, PMF.bind_apply, tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply, Function.comp_def]
    rw [show ∑ rStar : F, (Fintype.card F : ENNReal)⁻¹ *
        (((PMF.uniformOfFintype (M ⊕ G₁ → G₀)).map
            (Function.update · (.inr ((sk : F) • g₁)) (rStar • g₀))).bind (fun h =>
          ProbComp.eval ((blsMultiSigLoop true pair g₁ k (sk : F) a
            ((sk : F) • h (.inr ((sk : F) • g₁))) B q [] none).run
            fun x => pure (blsPlantSlice a H0 h x)))) true =
        ∑ rStar : F, (Fintype.card F : ENNReal)⁻¹ *
          ((uniformOracle (M ⊕ G₁) G₀).bind fun h =>
            ProbComp.eval ((Option.isSome <$>
              compileBLSLoopOpt pair g₁ k (sk : F) a H0 (rStar • g₀) B q [] none).run
              fun q => pure (h (collapsePopQ q)))) true from
      Finset.sum_congr rfl fun rStar _ => congrArg _ (congrArg (fun ν : PMF Bool => ν true)
        (uniform_update_compile_eq g₀ pair g₁ sk a H0 B rStar)), ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun rStar _ =>
      goodSalt_blsPop_fixedStar_le (k := k) (q := q) g₀ hg₀ pair g₁ hpair sk a H0 rStar hB)
      zero_le).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
      ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero (α := F))
        (ENNReal.natCast_ne_top _), one_mul]
    congr 1
    rw [← Finset.mul_sum, mul_left_comm]
    exact congrArg _ (by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by by_cases hy : y = 0 <;> simp [hy])
  have hreal := ENNReal.toReal_mono (by finiteness) hstar_le
  rw [Probability.PMF.bind_apply_toReal] at hreal
  refine hreal.trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ => by finiteness]
  congr 2
  refine Finset.sum_congr rfl fun y _ => by
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [toReal_nested_sum_eq (uniformOracle M F) (uniformOracle G₁ Fˣ)
        (fun _ => PMF.apply_ne_top _ _) (fun _ => PMF.apply_ne_top _ _)
        (fun rStar rSig rPop idx => _) fun _ _ _ _ => PMF.apply_ne_top _ _]

end Finish

end Cslib.Crypto.AIROM.SaltedBLSPoP
