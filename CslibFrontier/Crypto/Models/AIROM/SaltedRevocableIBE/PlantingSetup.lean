/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.TargetGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Reprogram
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Fresh-Salt Group Factorization and Passive Tracker Definitions for Salted Revocable IBE

Internal proof module supplying the algebraic and stateful-oracle setup for the adaptive BDH
planting reduction:

* `revIbePatchGrpRaw`, `revIbePatchGrp`, and `toPMF_eq_bind_patchGrp`: factor a fresh salt `a`
  of `O.toPMF` into independent `(H0, tId, tEp)` tables when `k |-> k * g2` is bijective.
* `uniformOracle_bind_update`: single-point resampling invariance of `uniformOracle`.
* `eval_runState_le_of_good`: deterministic stateful-oracle projection inequality on good traces.
* `RevIbeTrackState`, `RevIbeTrackState.toPlant`, `revIbeTrackStep`, `revIbeTrackOracle`,
  `revIbeTrackPhase1`, `revIbeTrackPhase2`, `revIbeTrackExec`: passive tracker definitions.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Fresh-Salt Group-Table Factorization and Uniform Resampling -/

section PatchGrp

/-- Replace the `G2` components of `H0` at salt `a` on `.idHash` and `.epHash` with `gId` and
`gEp`, leaving all other salts, all `.padHash` entries, and all pad components unchanged. -/
@[expose] public def revIbePatchGrpRaw {Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
    [DecidableEq Salt] (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (gId : Id → G₂) (gEp : Id × Epoch → G₂) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen
  | (a', tag) =>
    if a' = a then
      match tag with
      | .idHash id => (gId id, (H0 (a, .idHash id)).2)
      | .epHash id ep => (gEp (id, ep), (H0 (a, .epHash id ep)).2)
      | .padHash id ep u k => H0 (a, .padHash id ep u k)
    else H0 (a', tag)

/-- Scalar-exponent version of `revIbePatchGrpRaw`, mapping `tId id |-> tId id * g2` and
`tEp (id, ep) |-> tEp (id, ep) * g2`. -/
@[expose] public def revIbePatchGrp {F Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
    [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt]
    (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen :=
  revIbePatchGrpRaw a H0 (fun id => tId id • g₂) (fun p => tEp p • g₂)

private def revIbeSwapGrpEquiv {Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ} [DecidableEq Salt]
    (a : Salt) :
    ((RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) × (Id → G₂) × (Id × Epoch → G₂)) ≃
    ((RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) × (Id → G₂) × (Id × Epoch → G₂)) where
  toFun := fun (H0, gId, gEp) =>
    (revIbePatchGrpRaw a H0 gId gEp,
      fun id => (H0 (a, .idHash id)).1,
      fun p => (H0 (a, .epHash p.1 p.2)).1)
  invFun := fun (H0, gId, gEp) =>
    (revIbePatchGrpRaw a H0 gId gEp,
      fun id => (H0 (a, .idHash id)).1,
      fun p => (H0 (a, .epHash p.1 p.2)).1)
  left_inv := by
    rintro ⟨H0, gId, gEp⟩
    refine Prod.ext (funext fun ⟨a', tag⟩ => ?_)
      (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_))
    · by_cases h : a' = a
      · subst h
        cases tag <;> simp [revIbePatchGrpRaw]
      · simp [revIbePatchGrpRaw, h]
    · simp [revIbePatchGrpRaw]
    · simp [revIbePatchGrpRaw]
  right_inv := by
    rintro ⟨H0, gId, gEp⟩
    refine Prod.ext (funext fun ⟨a', tag⟩ => ?_)
      (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_))
    · by_cases h : a' = a
      · subst h
        cases tag <;> simp [revIbePatchGrpRaw]
      · simp [revIbePatchGrpRaw, h]
    · simp [revIbePatchGrpRaw]
    · simp [revIbePatchGrpRaw]

private theorem toPMF_patchGrpRaw_eq {Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [Fintype G₁] [DecidableEq G₁]
    [Fintype G₂] [Nonempty G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (a : Salt) (hfresh : ∀ tag, (a, tag) ∉ O.fixed)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (gId : Id → G₂) (gEp : Id × Epoch → G₂) :
    O.toPMF (revIbePatchGrpRaw a H0 gId gEp) = O.toPMF H0 := by
  rw [O.toPMF_eq_pi, Probability.PMF.pi_apply, Probability.PMF.pi_apply]
  refine Finset.prod_congr rfl fun ⟨a', tag⟩ _ => ?_
  by_cases hmem : (a', tag) ∈ O.fixed
  · have hne : a' ≠ a := fun h => hfresh tag (h ▸ hmem)
    simp [hmem, revIbePatchGrpRaw, hne]
  · simp [hmem, PMF.uniformOfFintype_apply]

/-- Resampling the `G2` outputs of `.idHash` and `.epHash` on a fresh salt `a` preserves
`O.toPMF`. -/
public theorem toPMF_eq_bind_patchGrpRaw {Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [Fintype G₁] [DecidableEq G₁]
    [Fintype G₂] [Nonempty G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (a : Salt) (hfresh : ∀ tag, (a, tag) ∉ O.fixed) :
    O.toPMF = O.toPMF.bind fun H0 =>
      (uniformOracle Id G₂).bind fun gId =>
      (uniformOracle (Id × Epoch) G₂).bind fun gEp =>
        PMF.pure (revIbePatchGrpRaw a H0 gId gEp) := by
  classical
  ext H
  simp only [PMF.bind_apply, PMF.pure_apply, uniformOracle, PMF.uniformOfFintype_apply]
  symm
  simp_rw [← ENNReal.tsum_mul_left]
  trans (∑' z : (RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) ×
      (Id → G₂) × (Id × Epoch → G₂),
      O.toPMF z.1 * ((Fintype.card (Id → G₂) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Id × Epoch → G₂) : ℝ≥0∞)⁻¹ *
          if H = revIbePatchGrpRaw a z.1 z.2.1 z.2.2 then 1 else 0)))
  · symm
    rw [tsum_prod' (α := ℝ≥0∞)]
    refine tsum_congr fun H0 => ?_
    dsimp only
    convert tsum_prod' (α := ℝ≥0∞) (f := fun p : (Id → G₂) × (Id × Epoch → G₂) =>
      O.toPMF H0 * ((Fintype.card (Id → G₂) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Id × Epoch → G₂) : ℝ≥0∞)⁻¹ *
          if H = revIbePatchGrpRaw a H0 p.1 p.2 then 1 else 0)))
  rw [← (revIbeSwapGrpEquiv (G₁ := G₁) (Gₜ := Gₜ) (mLen := mLen) a).tsum_eq]
  trans (∑' z : (RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) ×
      (Id → G₂) × (Id × Epoch → G₂),
      if z.1 = H then
        O.toPMF H * ((Fintype.card (Id → G₂) : ℝ≥0∞)⁻¹ *
          (Fintype.card (Id × Epoch → G₂) : ℝ≥0∞)⁻¹)
      else 0)
  · refine tsum_congr fun ⟨H0, gId, gEp⟩ => ?_
    have hinv : revIbePatchGrpRaw a (revIbePatchGrpRaw a H0 gId gEp)
        (fun id => (H0 (a, .idHash id)).1) (fun p => (H0 (a, .epHash p.1 p.2)).1) = H0 :=
      congrArg Prod.fst ((revIbeSwapGrpEquiv a).left_inv (H0, gId, gEp))
    dsimp only [revIbeSwapGrpEquiv, Equiv.coe_fn_mk]
    rw [toPMF_patchGrpRaw_eq O a hfresh]
    by_cases hH : H0 = H
    · subst hH
      simp [hinv]
    · simp [hinv, hH, Ne.symm hH]
  · rw [tsum_prod', tsum_eq_single H]
    · simp only [↓reduceIte, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_prod, Nat.cast_mul]
      have h1 : (Fintype.card (Id → G₂) : ℝ≥0∞) * (Fintype.card (Id → G₂) : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
      have h2 : (Fintype.card (Id × Epoch → G₂) : ℝ≥0∞) *
          (Fintype.card (Id × Epoch → G₂) : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
      calc ((Fintype.card (Id → G₂) : ℝ≥0∞) * (Fintype.card (Id × Epoch → G₂) : ℝ≥0∞)) *
            (O.toPMF H * ((Fintype.card (Id → G₂) : ℝ≥0∞)⁻¹ *
              (Fintype.card (Id × Epoch → G₂) : ℝ≥0∞)⁻¹))
          = O.toPMF H * ((Fintype.card (Id → G₂) : ℝ≥0∞) * (Fintype.card (Id → G₂) : ℝ≥0∞)⁻¹) *
              ((Fintype.card (Id × Epoch → G₂) : ℝ≥0∞) *
                (Fintype.card (Id × Epoch → G₂) : ℝ≥0∞)⁻¹) := by ring
        _ = O.toPMF H := by rw [h1, h2, mul_one, mul_one]
    · intro H0 hne
      simp [hne]

/-- On any fresh salt `a`, `O.toPMF` factors as drawing `H0 <- O.toPMF` and independent uniform
scalar tables `tId : Id -> F`, `tEp : Id x Epoch -> F`, then patching salt `a`'s `.idHash` and
`.epHash` group entries to `t * g2`. -/
public theorem toPMF_eq_bind_patchGrp {F Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen P : ℕ}
    [Field F] [Fintype F]
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (g₂ : G₂) (hg₂ : Function.Bijective fun k : F => k • g₂)
    (a : Salt) (hfresh : ∀ tag, (a, tag) ∉ O.fixed) :
    O.toPMF = O.toPMF.bind fun H0 =>
      (uniformOracle Id F).bind fun tId =>
      (uniformOracle (Id × Epoch) F).bind fun tEp =>
        PMF.pure (revIbePatchGrp g₂ a H0 tId tEp) := by
  have : Nonempty G₂ := ⟨0⟩
  let e : F ≃ G₂ := Equiv.ofBijective (fun k : F => k • g₂) hg₂
  have hid : uniformOracle Id G₂ = (uniformOracle Id F).map (fun tId id => tId id • g₂) := by
    have hf : ⇑(Equiv.piCongrRight fun _ : Id => e) = fun tId id => tId id • g₂ := rfl
    simpa [uniformOracle, hf] using
      (Probability.PMF.uniformOfFintype_map_equiv (Equiv.piCongrRight fun _ : Id => e)).symm
  have hep : uniformOracle (Id × Epoch) G₂ =
      (uniformOracle (Id × Epoch) F).map (fun tEp p => tEp p • g₂) := by
    have hf : ⇑(Equiv.piCongrRight fun _ : Id × Epoch => e) = fun tEp p => tEp p • g₂ := rfl
    simpa [uniformOracle, hf] using
      (Probability.PMF.uniformOfFintype_map_equiv
        (Equiv.piCongrRight fun _ : Id × Epoch => e)).symm
  conv_lhs => rw [toPMF_eq_bind_patchGrpRaw O a hfresh, hid, hep]
  refine congrArg (PMF.bind O.toPMF) (funext fun H0 => ?_)
  simp only [PMF.bind_map, revIbePatchGrp]
  rfl

/-- Resampling a single coordinate `k0` of `uniformOracle K F` with an independent uniform draw
`c <- F` preserves `uniformOracle K F`. -/
public theorem uniformOracle_bind_update {K F : Type} [Fintype K] [DecidableEq K]
    [Fintype F] [Nonempty F] (k₀ : K) :
    (PMF.uniformOfFintype F).bind (fun c =>
      (uniformOracle K F).map (fun t => Function.update t k₀ c)) = uniformOracle K F := by
  classical
  let sw : (F × (K → F)) ≃ (F × (K → F)) :=
    { toFun := fun (c, t) => (t k₀, Function.update t k₀ c)
      invFun := fun (c, t) => (t k₀, Function.update t k₀ c)
      left_inv := fun ⟨c, t⟩ => Prod.ext (by simp) (funext fun x => by
        by_cases hx : x = k₀ <;> simp [Function.update, hx])
      right_inv := fun ⟨c, t⟩ => Prod.ext (by simp) (funext fun x => by
        by_cases hx : x = k₀ <;> simp [Function.update, hx]) }
  ext t'
  simp only [PMF.bind_apply, PMF.map_apply, uniformOracle, PMF.uniformOfFintype_apply]
  simp_rw [← ENNReal.tsum_mul_left]
  trans (∑' p : F × (K → F), (Fintype.card F : ℝ≥0∞)⁻¹ *
      if t' = Function.update p.2 k₀ p.1 then (Fintype.card (K → F) : ℝ≥0∞)⁻¹ else 0)
  · symm
    exact tsum_prod'
  rw [← sw.tsum_eq]
  trans (∑' p : F × (K → F), if p.2 = t' then
      (Fintype.card F : ℝ≥0∞)⁻¹ * (Fintype.card (K → F) : ℝ≥0∞)⁻¹ else 0)
  · refine tsum_congr fun ⟨c, t⟩ => ?_
    have hinv : Function.update (Function.update t k₀ c) k₀ (t k₀) = t :=
      congrArg Prod.snd (sw.left_inv (c, t))
    dsimp only [sw, Equiv.coe_fn_mk]
    by_cases h : t = t'
    · subst h
      simp [hinv]
    · simp [hinv, h, Ne.symm h]
  · rw [tsum_prod', tsum_comm, tsum_eq_single t']
    · simp only [↓reduceIte, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc]
      have hcancel : (Fintype.card F : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
      rw [hcancel, one_mul]
    · intro t hne
      simp [hne]

end PatchGrp

/-! ### Deterministic Stateful-Oracle Projection Inequality -/

section DetProjection

/-- Evaluating a pure deterministic logging oracle from initial log `l` prepends `l` to the log
from `runLog`. -/
public theorem eval_runState_log_eq_append {Q R α : Type} (H : Q → R)
    (l : List (Q × R)) (A : ProbOracleComp (fun _ : Q => R) α) :
    ProbComp.eval ((A.runState fun q log => (fun r => (r, log ++ [(q, r)])) <$> pure (H q)).run l) =
      (ProbComp.eval (A.runLog (fun x => pure (H x)))).map (fun z => (z.1, l ++ z.2)) := by
  symm
  rw [ProbOracleComp.runLog, eval_runState, eval_runState]
  have h := ProbOracleComp.runWith_map_state
    (oracle := fun q log => ProbComp.eval ((fun r => (r, log ++ [(q, r)])) <$> pure (H q)))
    (oracle' := fun q log => ProbComp.eval ((fun r => (r, log ++ [(q, r)])) <$> pure (H q)))
    (represent := fun log => l ++ log)
    (fun q s => by simp [List.append_assoc]) A []
  simpa using h

/-- Backward propagation of a state predicate across a deterministic stateful oracle run. -/
public theorem good_of_mem_support_runWith_det {Q R α σ : Type}
    (O : Q → σ → R × σ) (Good : σ → Prop)
    (hback : ∀ q s, Good (O q s).2 → Good s) :
    ∀ (A : ProbOracleComp (fun _ : Q => R) α) (s : σ) (z : α × σ),
      z ∈ (ProbOracleComp.runWith (fun q u => PMF.pure (O q u)) A s).support →
      Good z.2 → Good s := by
  intro A
  induction A using ProbOracleComp.induction with
  | pure a =>
    intro s z hz hg
    simp only [runWith_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact hg
  | sample_bind n cont ih =>
    intro s z hz hg
    rw [runWith_sample_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨u, _, hz'⟩
    exact ih u s z hz' hg
  | query_bind q cont ih =>
    intro s z hz hg
    simp only [runWith_bind, runWith_query, PMF.pure_bind] at hz
    exact hback q s (ih (O q s).1 (O q s).2 z hz hg)

/-- Expectation-level projection bound for deterministic stateful oracle handlers: if `Good`
propagates backward across every query of `O1`, `proj` intertwines `O1` with `O2` on every query
whose post-state is `Good`, and `P1 (a, t) <= if Good t then P2 (a, proj t) else 0`, then the
expectation of `P1` under `O1` is bounded by the expectation of `P2` under `O2`. -/
public theorem tsum_eval_runState_le_of_good {Q R α σ₁ σ₂ : Type}
    (O₁ : Q → σ₁ → R × σ₁) (O₂ : Q → σ₂ → R × σ₂)
    (Good : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hback : ∀ q s, Good (O₁ q s).2 → Good s)
    (hagree : ∀ q s, Good (O₁ q s).2 →
      (O₁ q s).1 = (O₂ q (proj s)).1 ∧ proj (O₁ q s).2 = (O₂ q (proj s)).2)
    (P₁ : α × σ₁ → ℝ≥0∞) (P₂ : α × σ₂ → ℝ≥0∞)
    (hP_good : ∀ a t, Good t → P₁ (a, t) ≤ P₂ (a, proj t))
    (hP_bad : ∀ a t, ¬ Good t → P₁ (a, t) = 0) :
    ∀ (A : ProbOracleComp (fun _ : Q => R) α) (s : σ₁),
      (∑' z : α × σ₁, ProbComp.eval ((A.runState fun q u => pure (O₁ q u)).run s) z * P₁ z) ≤
        ∑' w : α × σ₂, ProbComp.eval ((A.runState fun q u => pure (O₂ q u)).run (proj s)) w *
          P₂ w := by
  intro A
  simp_rw [eval_runState, ProbComp.eval_pure]
  induction A using ProbOracleComp.induction with
  | pure a =>
    intro s
    simp only [runWith_pure, PMF.pure_apply]
    rw [tsum_eq_single (a, s) (fun z hz => by simp [hz]),
      tsum_eq_single (a, proj s) (fun w hw => by simp [hw])]
    simp only [↓reduceIte, one_mul]
    by_cases hg : Good s
    · exact hP_good a s hg
    · rw [hP_bad a s hg]
      exact zero_le
  | sample_bind n cont ih =>
    intro s
    simp only [runWith_sample_bind, PMF.bind_apply]
    simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
    conv_lhs => rw [tsum_comm]
    conv_rhs => rw [tsum_comm]
    refine tsum_le_tsum fun u => ?_
    simp_rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (ih u s) zero_le
  | query_bind q cont ih =>
    intro s
    simp only [runWith_bind, runWith_query, PMF.pure_bind]
    by_cases hpost : Good (O₁ q s).2
    · obtain ⟨hr, hs⟩ := hagree q s hpost
      rw [← hr, ← hs]
      exact ih (O₁ q s).1 (O₁ q s).2
    · have hzero : ∀ z : α × σ₁,
          ProbOracleComp.runWith (fun q u => PMF.pure (O₁ q u)) (cont (O₁ q s).1) (O₁ q s).2 z *
            P₁ z = 0 := by
        rintro ⟨a, t⟩
        by_cases hmem : (a, t) ∈
            (ProbOracleComp.runWith (fun q u => PMF.pure (O₁ q u)) (cont (O₁ q s).1)
              (O₁ q s).2).support
        · have hng : ¬ Good t := fun hg =>
            hpost (good_of_mem_support_runWith_det O₁ Good hback (cont (O₁ q s).1) (O₁ q s).2
              (a, t) hmem hg)
          simp [hP_bad a t hng]
        · rw [PMF.mem_support_iff, not_not] at hmem
          simp [hmem]
      simp [hzero]

end DetProjection

/-! ### Passive Tracking State, Oracle, and Loops -/

section TrackerDefs

/-- Passive tracking state mirroring `RevIbePlantState` without depending on `targetIdx`:
`roOrder` records the exact ordered list of fresh adversary RO queries in the planted tag family.
-/
public structure RevIbeTrackState (Id Epoch G₁ Gₜ : Type) where
  /-- Targets seen on the planted hash family (either RO or key oracle). -/
  seen : List (Id ⊕ (Id × Epoch))
  /-- Fresh adversary RO queries on the planted hash family, in query order. -/
  roOrder : List (Id ⊕ (Id × Epoch))
  /-- Salt-`a` `.padHash` queries `(id, ep, eph, shared)` made by the adversary. -/
  padLog : List (Id × Epoch × G₁ × Gₜ)
  deriving DecidableEq

/-- Project a passive `RevIbeTrackState` to a `RevIbePlantState` for a given `targetIdx`. -/
@[expose] public def RevIbeTrackState.toPlant {Id Epoch G₁ Gₜ : Type} (targetIdx : ℕ)
    (tr : RevIbeTrackState Id Epoch G₁ Gₜ) : RevIbePlantState Id Epoch G₁ Gₜ :=
  { seen := tr.seen
    roCount := tr.roOrder.length
    planted := tr.roOrder[targetIdx]?
    padLog := tr.padLog }

/-- Single-query passive tracker update on the planted hash family. -/
@[expose] public def revIbeTrackStep {Id Epoch G₁ Gₜ : Type}
    [DecidableEq Id] [DecidableEq Epoch]
    (key : Id ⊕ (Id × Epoch)) (tr : RevIbeTrackState Id Epoch G₁ Gₜ) :
    RevIbeTrackState Id Epoch G₁ Gₜ :=
  if key ∈ tr.seen then tr
  else { tr with seen := key :: tr.seen, roOrder := tr.roOrder ++ [key] }

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

/-- Deterministic passive tracking oracle whose reply on every query `q` equals
`revIbePatchGrp g2 a H0 tId tEp q` while recording `seen`, `roOrder`, and `padLog`. -/
@[expose] public def revIbeTrackOracle (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeTrackState Id Epoch G₁ Gₜ →
      RevIbeRange G₂ mLen × RevIbeTrackState Id Epoch G₁ Gₜ :=
  fun q tr =>
    let ans := revIbePatchGrp g₂ a H0 tId tEp q
    match q with
    | (a', tag) =>
      if a' ≠ a then (ans, tr)
      else
        match tag with
        | .padHash id ep u k =>
          (ans, { tr with padLog := (id, ep, u, k) :: tr.padLog })
        | .idHash id =>
          (ans, if mode then revIbeTrackStep (.inl id) tr else tr)
        | .epHash id ep =>
          (ans, if mode then tr else revIbeTrackStep (.inr (id, ep)) tr)

/-- Passive Phase 1 tracking loop mirroring `revIbeBdhSimPhase1` without aborting. -/
@[expose] public def revIbeTrackPhase1 (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ℕ → List Id → List (Id × Epoch) → List (Id × Epoch) →
      Option State → RevIbeReply G₁ G₂ mLen → RevIbeTrackState Id Epoch G₁ Gₜ →
      ProbComp (RevIbePhase1Out Id Epoch State Req × RevIbeTrackState Id Epoch G₁ Gₜ)
  | rem, skLog, kuLog, revLog, st, rep, tr => do
    let (act, tr') ←
      (ProbOracleComp.runState (B ⟨a, pk₁, st, rep⟩)
        (fun q u => pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u))).run tr
    match act with
    | .guess b => return (.halt b, tr')
    | .challenge id ep req st' =>
      if id ∈ skLog ∧ (id, ep) ∈ kuLog then return (.halt false, tr')
      else return (.challenged id ep req st' skLog kuLog revLog, tr')
    | .extract id st' =>
      match rem with
      | 0 => return (.halt false, tr')
      | rem' + 1 =>
        let tr'' := if mode then { tr' with seen := .inl id :: tr'.seen } else tr'
        revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
          rem' (id :: skLog) kuLog revLog (some st') (.extracted (some (tId id • pk₂))) tr''
    | .keyUpdate id ep st' =>
      match rem with
      | 0 => return (.halt false, tr')
      | rem' + 1 =>
        if revIbeIsRevoked revLog id ep then
          revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
            rem' skLog kuLog revLog (some st') (.keyUpdated none) tr'
        else
          let tr'' := if !mode then { tr' with seen := .inr (id, ep) :: tr'.seen } else tr'
          revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
            rem' skLog ((id, ep) :: kuLog) revLog (some st')
            (.keyUpdated (some (tEp (id, ep) • pk₂))) tr''
    | .revoke id ep st' =>
      match rem with
      | 0 => return (.halt false, tr')
      | rem' + 1 =>
        revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
          rem' skLog kuLog ((id, ep) :: revLog) (some st') .revoked tr'

/-- Passive Phase 2 tracking loop returning final `(skLog2, kuLog2, tr2)` without aborting. -/
@[expose] public def revIbeTrackPhase2 (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (chalId : Id) (chalEp : Epoch)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ℕ → List Id → List (Id × Epoch) → List (Id × Epoch) →
      Option State → RevIbeReply G₁ G₂ mLen → RevIbeTrackState Id Epoch G₁ Gₜ →
      ProbComp (List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ)
  | rem, skLog, kuLog, revLog, st, rep, tr => do
    let (act, tr') ←
      (ProbOracleComp.runState (B ⟨a, pk₁, st, rep⟩)
        (fun q u => pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u))).run tr
    match act with
    | .guess _ | .challenge _ _ _ _ => return (skLog, kuLog, tr')
    | .extract id st' =>
      match rem with
      | 0 => return (skLog, kuLog, tr')
      | rem' + 1 =>
        if id = chalId ∧ (chalId, chalEp) ∈ kuLog then
          revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem' skLog kuLog revLog (some st') (.extracted none) tr'
        else
          let tr'' := if mode then { tr' with seen := .inl id :: tr'.seen } else tr'
          revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem' (id :: skLog) kuLog revLog (some st') (.extracted (some (tId id • pk₂))) tr''
    | .keyUpdate id ep st' =>
      match rem with
      | 0 => return (skLog, kuLog, tr')
      | rem' + 1 =>
        if revIbeIsRevoked revLog id ep ∨ (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog) then
          revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem' skLog kuLog revLog (some st') (.keyUpdated none) tr'
        else
          let tr'' := if !mode then { tr' with seen := .inr (id, ep) :: tr'.seen } else tr'
          revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem' skLog ((id, ep) :: kuLog) revLog (some st')
            (.keyUpdated (some (tEp (id, ep) • pk₂))) tr''
    | .revoke id ep st' =>
      match rem with
      | 0 => return (skLog, kuLog, tr')
      | rem' + 1 =>
        revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
          rem' skLog kuLog ((id, ep) :: revLog) (some st') .revoked tr'

/-- Complete passive tracker execution returning `some (id, ep, skLog2, kuLog2, tr2)` on an
admissible challenge and `none` if Phase 1 halts without an admissible challenge. -/
@[expose] public noncomputable def revIbeTrackExec (mode : Bool) (g₂ : G₂)
    (pk₁ : G₁) (pk₂ : G₂) (uStar : G₁) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbComp (Option (Id × Epoch × List Id × List (Id × Epoch) ×
      RevIbeTrackState Id Epoch G₁ Gₜ)) := do
  match ← revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
      q₁ [] [] [] none .init ⟨[], [], []⟩ with
  | (.halt _, _) => return none
  | (.challenged id ep _ st' skLog kuLog revLog, tr₁) =>
    let uPad ← $ᵗ BitString mLen
    let (skLog₂, kuLog₂, tr₂) ← revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp id ep B
      q₂ skLog kuLog revLog (some st') (.challenged ⟨uStar, uPad⟩) tr₁
    return some (id, ep, skLog₂, kuLog₂, tr₂)

end TrackerDefs

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
