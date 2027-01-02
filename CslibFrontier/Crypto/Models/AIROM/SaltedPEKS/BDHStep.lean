/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHQueried
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Clean-Slice Union Target-Planting Step for Salted PEKS

Internal helper module proving the clean-slice union bound `hit_clean_slice_le_sum_sim` at the
`Game.succProbability` level.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

section CleanSliceStep

private theorem runWith_eagerList_map_fst {F W β : Type} [DecidableEq W] (α : W → F)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) β) :
    (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map Prod.fst =
      ProbComp.eval (prog.run (Sum.elim (fun w => pure (α w)) (fun w => pure (α w)))) := by
  let h1 : (W ⊕ W) → StateT Unit PMF F := fun q s => (PMF.pure (Sum.elim α α q)).map (·, s)
  have hunit := runWith_map_state (eagerListHandler α) h1 (fun _ => ()) (fun q st => by
    cases q with
    | inl w =>
      dsimp only [eagerListHandler, h1]
      cases st.cache w <;> simp [PMF.pure_map]
    | inr w =>
      dsimp only [eagerListHandler, h1]
      cases st.cache w <;> simp [PMF.pure_map]) prog ⟨fun _ => none, [], []⟩
  have hro := runWith_readOnly (fun (q : W ⊕ W) (_ : Unit) => PMF.pure (Sum.elim α α q)) prog ()
  have hproj := congrArg (PMF.map Prod.fst) (hunit.trans hro)
  simp only [PMF.map_comp, Function.comp_def] at hproj
  rw [show (fun x : β => x) = id from rfl, PMF.map_id] at hproj
  rw [hproj, OracleComp.evalWith_eq_interpret, interpret_pure_eq_eval_run]
  exact congrArg (fun f => ProbComp.eval (prog.run f)) (funext fun | .inl _ => rfl | .inr _ => rfl)

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

/-- Clean-salt hitting game averaged over `alpha <- uniformOracle W F` via `saltPlant`. -/
@[expose] public noncomputable def Internal.sliceHitGame
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (a : Salt) (sk r : Fˣ) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (q : ℕ) : Game :=
  (uniformOracle W F).bind fun α =>
    Internal.sliceHitAt pair g forbid sel q B a (sk : F) (r : F) (saltPlant a H0 g α v1 f2)

omit [Fintype F] [Fintype G₁] [Fintype Gₜ] [Fintype Salt] [Fintype W] in
private theorem hit_clean_slice_partition {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (α : W → F) :
    let N := (q + 2) * T
    let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
      none []
    ((ProbComp.eval (prog.run (Sum.elim (fun w => pure (α w)) (fun w => pure (α w))))).map
      fun p => match p.1 with
        | none => false
        | some wStar => decide ((r : F) • pair (α wStar • g) ((sk : F) • g) ∈ p.2)) true ≤
      ((ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
        | ((none, _), _) => false
        | ((some wStar, log2), ls) =>
          decide (ls.cache wStar = none ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2))
        true +
      ∑ k : Fin N,
        ((ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
          | ((none, _), _) => false
          | ((some wStar, log2), ls) =>
            decide (ls.roList[k.val]? = some wStar ∧
              (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) true := by
  intro N prog
  have hcost := isCostBounded_peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1
    f2 hB q [] none []
  rw [← runWith_eagerList_map_fst α prog, PMF.map_comp]
  simp only [PMF.map, PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine tsum_le_tsum fun ⟨⟨chal, log2⟩, ls⟩ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  by_cases hm : ((chal, log2), ls) ∈
      (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases chal with
    | none => simp
    | some wStar =>
      by_cases ht : (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2
      · by_cases hcw : ls.cache wStar = none
        · simp [hcw]
        · have hmem := runWith_eagerList_cache_mem α prog (some wStar, log2) ls hm wStar
            (Option.isSome_iff_ne_none.mpr hcw)
          have hno := (runWith_peksWProg_inv g ((sk : F) • g) ((r : F) • g) forbid sel hforbid a
            H0 α v1 f2 hB q [] none [] ⟨fun _ => none, [], []⟩ (some wStar) log2 ls
            (by simp) hm).2 wStar rfl
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (hmem.resolve_right hno)
          have hlen := runWith_eagerList_roList_le α hcost ⟨fun _ => none, [], []⟩
            (some wStar, log2) ls hm
          let k0 : Fin N := ⟨idx, lt_of_lt_of_le hidx (by simpa using hlen)⟩
          have hle1 : (1 : ℝ≥0∞) ≤ ∑ k : Fin N, PMF.pure (decide (ls.roList[k.val]? = some wStar ∧
              (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) true :=
            (show (PMF.pure (decide (ls.roList[k0.val]? = some wStar ∧
                (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) true : ℝ≥0∞) = 1 by
              simp only [k0, List.getElem?_eq_getElem hidx, hget, ht, and_self, decide_true,
                PMF.pure_apply_self]) ▸
            Finset.single_le_sum (f := fun k : Fin N =>
              (PMF.pure (decide (ls.roList[k.val]? = some wStar ∧
                (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) true : ℝ≥0∞))
              (fun _ _ => zero_le) (Finset.mem_univ k0)
          simpa only [Function.comp_def, ht, decide_true, PMF.pure_apply_self] using
            hle1.trans le_add_self
      · simp only [Function.comp_def, ht, and_false, decide_false, PMF.pure_apply,
          Bool.true_eq_false, ↓reduceIte]
        exact zero_le
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, zero_mul, zero_mul]

omit [Fintype G₁] [Fintype Gₜ] [Fintype Salt] in
/-- Clean-slice union bound summing over all `N + 1` candidate target indices `0, ..., N`. -/
public theorem hit_clean_slice_le_sum_sim {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (Internal.sliceHitGame pair g forbid sel a sk r H0 v1 f2 B q) : ℝ) ≤
      ∑ i : Fin ((q + 2) * T + 1),
        (Game.succProbability
          (Internal.simHitGame pair g forbid a sk r H0 v1 f2 B q i.val) : ℝ) := by
  let N := (q + 2) * T
  have hsum_enn : (Internal.sliceHitGame pair g forbid sel a sk r H0 v1 f2 B q) true ≤
      (Internal.hitUnqueriedGame pair g forbid sel a sk r H0 v1 f2 B q) true +
        ∑ k : Fin N, (Internal.hitKGame pair g forbid sel a sk r H0 v1 f2 B q k.val) true := by
    simp only [Internal.sliceHitGame, Internal.sliceHitAt, Internal.hitUnqueriedGame,
      Internal.hitKGame]
    have hrew := congrArg ((uniformOracle W F).bind ·) (funext fun α =>
      hit_saltPlant_eq_peksWProg pair g forbid sel a (sk : F) (r : F) q H0 α v1 f2 B)
    refine (congrArg (fun ν : PMF Bool => ν true) hrew).trans_le ?_
    simp only [PMF.bind_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine tsum_le_tsum fun α => ?_
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (hit_clean_slice_partition pair g forbid sel hforbid a sk r H0 v1 f2 hB α) zero_le
  have hsum_real :
      (Game.succProbability (Internal.sliceHitGame pair g forbid sel a sk r H0 v1 f2 B q) : ℝ) ≤
      (Game.succProbability
        (Internal.hitUnqueriedGame pair g forbid sel a sk r H0 v1 f2 B q) : ℝ) +
        ∑ k : Fin N,
          (Game.succProbability
            (Internal.hitKGame pair g forbid sel a sk r H0 v1 f2 B q k.val) : ℝ) := by
    simp only [Game.coe_succProbability]
    ennreal_to_real using hsum_enn
  rw [Fin.sum_univ_castSucc, add_comm]
  exact hsum_real.trans (add_le_add
    (hit_unqueried_le_sim pair g forbid sel a sk r H0 v1 f2 hB)
    (Finset.sum_le_sum fun k _ => hit_queried_k_le_sim pair g forbid sel hforbid a sk r H0 v1 f2
      hB k.val))

end CleanSliceStep

end Cslib.Crypto.AIROM.SaltedPEKS
