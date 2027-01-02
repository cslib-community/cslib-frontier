/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Games
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `BF-ROM` Confirmation and Disavowal Soundness

Proves unconditional `(P, T)`-`BF-ROM` soundness bounds for the salted Chaum-Pedersen confirmation
and disavowal protocols against a malicious confirmer knowing `skC` (who may adaptively choose
`pkS`, `m`, `sig`, and the proof):

* `bfrom_saltedConfirmerConfirmSound_le`: `P / |Salt| + (T + 1) / |F|`.
* `bfrom_saltedConfirmerDisavowSound_le`: `P / |Salt| + (T + 1) / |F|`.

Both theorems reduce an unfixed salt's `.confirm` / `.disavow` challenge slice to a private
uniform-oracle unique-bad-challenge bound `(T + 1) / |R|`. Concrete `AI-ROM`, pure-ROM
(`S = 0`), and asymptotic `Negligible` lifts plus negative witnesses live in
`CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.SoundnessBounds`.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerConfirmSound_le`: unconditional
  `(P, T)`-`BF-ROM` confirmation soundness bound.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerDisavowSound_le`: unconditional
  `(P, T)`-`BF-ROM` disavowal soundness bound.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Challenge-Slice Resampling and Reduction to Empty-Oracle Unique-Bad Bound -/

section SliceReduction

private theorem cylinderAcc_unique_bad_le {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] (bad : D → R → Prop)
    (huniq : ∀ d r₁ r₂, bad d r₁ → bad d r₂ → r₁ = r₂)
    {B : ProbOracleComp (fun _ : D => R) D} {T : ℕ} (hB : B.IsQueryBounded T) :
    ∀ (J : Finset D) (z : D → R), (∀ x ∈ J, ¬ bad x (z x)) →
      cylinderAcc (uniformOracle D R) J z (B >>= fun x => ProbOracleComp.query x >>= fun r =>
          pure (@decide (bad x r) (Classical.propDecidable _))) ≤
        (((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  classical
  let O₀ : BitFixingOracle D R 0 := ⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩
  rw [← BitFixingOracle.toPMF_empty_eq_uniformOracle (P := 0) (fun _ : D => Classical.arbitrary R)]
  let chk (x : D) : ProbOracleComp (fun _ : D => R) Bool :=
    ProbOracleComp.query x >>= fun r => pure (@decide (bad x r) (Classical.propDecidable _))
  change ∀ J z, (∀ x ∈ J, ¬ bad x (z x)) → cylinderAcc O₀.toPMF J z (B >>= chk) ≤ _
  induction hB with
  | pure x n =>
    intro J z hz
    rw [pure_bind]
    by_cases hx : x ∈ J
    · rw [show chk x = OracleComp.query (Sum.inr x) >>= _ from rfl,
        cylinderAcc_query_inr_mem O₀.toPMF z hx, decide_eq_false (hz x hx), cylinderAcc_pure_false]
      positivity
    · rw [show chk x = OracleComp.query (Sum.inr x) >>= fun r =>
          if bad x r then pure true else pure false from
        congrArg (_ >>= ·) (funext fun r => by by_cases h : bad x r <;> simp [h])]
      refine (cylinderAcc_query_inr_hit_le (n := 0) (z := z) O₀ (Finset.disjoint_empty_right J)
        (Finset.notMem_empty x) hx (bad x) (huniq x) (fun _ => pure false) fun _ _ => by
          rw [cylinderAcc_pure_false]
          positivity).trans ?_
      gcongr
      exact Nat.zero_le n
  | liftBind q cont m _ ih =>
    intro J z hz
    cases q with
    | inl k =>
      simpa only [Sum.elim_inl, add_zero, bind_assoc] using
        cylinderAcc_query_inl_le O₀.toPMF J z k _ fun i => ih i J z hz
    | inr d =>
      simp only [Sum.elim_inr, bind_assoc]
      by_cases hd : d ∈ J
      · rw [cylinderAcc_query_inr_mem O₀.toPMF z hd]
        refine (ih (z d) J z hz).trans ?_
        gcongr
        exact Nat.le_succ m
      · refine (Finset.sum_le_sum fun H _ => ?_).trans
          (cylinderAcc_query_inr_hit_le (n := m + 1) (z := z) O₀ (Finset.disjoint_empty_right J)
            (Finset.notMem_empty d) hd (bad d) (huniq d) (fun r => cont r >>= chk) fun r hr => ?_)
        · split_ifs with hJ
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [prob_run_query_inr, prob_run_query_inr]
            by_cases hbd : bad d (H d)
            · rw [ite_eq_left hbd, run_pure, ProbComp.eval_pure, PMF.pure_apply_self,
                ENNReal.toReal_one]
              exact Probability.PMF.toReal_apply_le_one _ _
            · simp [hbd]
          · exact le_rfl
        · rw [← Finset.card_insert_of_notMem hd]
          exact ih r (insert d J) (Function.update z d r) fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | huJ
            · simpa using hr
            · simpa [Function.update_of_ne (ne_of_mem_of_not_mem huJ hd)] using hz u huJ

private theorem bfrom_empty_unique_bad_le {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (bad : D → R → Prop)
    (huniq : ∀ d r₁ r₂, bad d r₁ → bad d r₂ → r₁ = r₂)
    {B : ProbOracleComp (fun _ : D => R) D} {T : ℕ} (hB : B.IsQueryBounded T) :
    Pr[evalAgainstOracle (uniformOracle D R) (do
      let x ← B
      let r ← ProbOracleComp.query x
      return @decide (bad x r) (Classical.propDecidable _))] ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  classical
  simpa only [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one] using
    cylinderAcc_unique_bad_le bad huniq hB ∅ (fun _ => Classical.arbitrary R)
      (fun _ hx => (Finset.notMem_empty _ hx).elim)

private noncomputable def patchSub {Salt Tag G₀ F Sub : Type} [DecidableEq Salt]
    (e : Sub → Tag) (a : Salt) (H0 : Salt × Tag → G₀ × F) (hSub : Sub → F) :
    Salt × Tag → G₀ × F :=
  open scoped Classical in
  fun (a', t) =>
    if a' = a then ((H0 (a, t)).1, Function.extend e hSub (fun t' => (H0 (a, t')).2) t)
    else H0 (a', t)

private theorem sum_toReal_patchSub {Salt Tag G₀ F Sub : Type} [Fintype Salt] [DecidableEq Salt]
    [Fintype Tag] [DecidableEq Tag] [Fintype G₀] [Nonempty G₀] [Fintype F] [Nonempty F]
    [Fintype Sub] [DecidableEq Sub] {P : ℕ} (O : BitFixingOracle (Salt × Tag) (G₀ × F) P)
    {e : Sub → Tag} (he : Function.Injective e) (a : Salt) (ha : a ∉ O.fixed.image Prod.fst)
    (φ : (Salt × Tag → G₀ × F) → ℝ) :
    ∑ H, (O.toPMF H).toReal * φ H = ∑ H0, (O.toPMF H0).toReal *
      ∑ hSub, (uniformOracle Sub F hSub).toReal * φ (patchSub e a H0 hSub) := by
  classical
  have ho (H0 : Salt × Tag → G₀ × F) (hSub : Sub → F) :
      O.toPMF (patchSub e a H0 hSub) = O.toPMF H0 := by
    simp only [BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply]
    refine Finset.prod_congr rfl fun ⟨a', t⟩ _ => ?_
    by_cases hd : (a', t) ∈ O.fixed
    · simp [hd, patchSub, show a' ≠ a from fun h => ha (Finset.mem_image.mpr ⟨(a', t), hd, h⟩)]
    · simp [hd, PMF.uniformOfFintype_apply]
  let swap : (Salt × Tag → G₀ × F) × (Sub → F) → (Salt × Tag → G₀ × F) × (Sub → F) :=
    fun (H0, hSub) => (patchSub e a H0 hSub, fun x => (H0 (a, e x)).2)
  have hinv : Function.Involutive swap := fun (H0, hSub) => Prod.ext (funext fun ⟨a', t⟩ => by
    by_cases h1 : a' = a
    · subst h1
      by_cases h2 : ∃ x, e x = t
      · obtain ⟨x, rfl⟩ := h2
        simp [swap, patchSub, he.extend_apply]
      · simp [swap, patchSub, Function.extend_apply' _ _ _ h2]
    · simp [swap, patchSub, h1]) (funext fun x => by simp [swap, patchSub, he.extend_apply])
  symm
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv hinv.toPerm _ (fun p =>
      (O.toPMF p.1).toReal * ((uniformOracle Sub F p.2).toReal * φ p.1)) fun p => by
    simp [swap, ho, uniformOracle, PMF.uniformOfFintype_apply], Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private noncomputable def subRoHandler {Salt Tag G₀ F Sub : Type} [DecidableEq Salt]
    (e : Sub → Tag) (a : Salt) (H0 : Salt × Tag → G₀ × F) :
    Salt × Tag → ProbOracleComp (fun _ : Sub => F) (G₀ × F) :=
  open scoped Classical in
  fun (a', t) =>
    if a' = a then
      if h : ∃ x : Sub, e x = t then
        ProbOracleComp.query h.choose >>= fun c => pure ((H0 (a, t)).1, c)
      else pure (H0 (a, t))
    else pure (H0 (a', t))

private theorem isQueryBounded_subRoHandler {Salt Tag G₀ F Sub : Type} [DecidableEq Salt]
    (e : Sub → Tag) (a : Salt) (H0 : Salt × Tag → G₀ × F) (q : Salt × Tag) :
    (subRoHandler e a H0 q).IsQueryBounded 1 := by
  classical
  rcases q with ⟨a', t⟩
  unfold subRoHandler
  dsimp only
  split_ifs
  · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  · exact .pure _ 1
  · exact .pure _ 1

private theorem eval_run_simulate_subRoHandler {Salt Tag G₀ F Sub α : Type} [DecidableEq Salt]
    {e : Sub → Tag} (he : Function.Injective e) (a : Salt) (H0 : Salt × Tag → G₀ × F)
    (hSub : Sub → F) (p : ProbOracleComp (fun _ : Salt × Tag => G₀ × F) α) :
    ProbComp.eval ((p.simulate (subRoHandler e a H0)).run fun x => pure (hSub x)) =
      ProbComp.eval (p.run fun q => pure (patchSub e a H0 hSub q)) := by
  classical
  rw [run_simulate]
  refine congrArg ProbComp.eval (congrArg (p.run ·) (funext fun ⟨a', t⟩ => ?_))
  unfold subRoHandler patchSub
  dsimp only
  split_ifs with h1 h2
  · subst h1
    obtain ⟨x, rfl⟩ := h2
    simp [run_query, he.extend_apply, he (⟨x, rfl⟩ : ∃ x' : Sub, e x' = e x).choose_spec]
  · subst h1
    simp [run_pure, Function.extend_apply' _ _ _ h2]
  · simp [run_pure]

private theorem good_salt_unique_bad_le {Salt Tag G₀ F Sub Out : Type} [Fintype Salt]
    [DecidableEq Salt] [Fintype Tag] [DecidableEq Tag] [Fintype G₀] [Nonempty G₀] [Fintype F]
    [Nonempty F] [Finite Sub] {P T : ℕ} (O : BitFixingOracle (Salt × Tag) (G₀ × F) P)
    (e : Sub → Tag) (he : Function.Injective e) (a : Salt) (ha : a ∉ O.fixed.image Prod.fst)
    (B : ProbOracleComp (fun _ : Salt × Tag => G₀ × F) Out) (hB : B.IsQueryBounded T)
    (toSub : Out → Sub) (check : (Salt × Tag → G₀ × F) → Out → Bool)
    (bad : (Salt × Tag → G₀ × F) → Sub → F → Prop)
    (huniq : ∀ H0 s c₁ c₂, bad H0 s c₁ → bad H0 s c₂ → c₁ = c₂)
    (himp : ∀ H0 hSub out, check (patchSub e a H0 hSub) out = true →
      bad H0 (toSub out) (hSub (toSub out))) :
    ∑ H, (O.toPMF H).toReal * Pr[(B >>= fun out => pure (check H out)).run fun q => pure (H q)] ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have : Fintype Sub := Fintype.ofFinite Sub
  rw [sum_toReal_patchSub O he a ha]
  refine Probability.PMF.sum_mul_le _ _ _ fun H0 => ?_
  let B' := B.simulate (subRoHandler e a H0) >>= fun out => pure (toSub out)
  have hle := bfrom_empty_unique_bad_le (bad H0) (huniq H0) (B := B')
    (((hB.simulate (isQueryBounded_subRoHandler e a H0)).bind (m := 0) fun out =>
      .pure (toSub out) 0).mono (Nat.add_zero T).le)
  rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal] at hle
  refine (Finset.sum_le_sum fun hSub _ => mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) ENNReal.toReal_nonneg).trans hle
  simp only [B', bind_assoc, pure_bind, run_bind, run_query, run_pure, ProbComp.eval_bind,
    eval_run_simulate_subRoHandler he, PMF.bind_apply]
  refine tsum_le_tsum fun out => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hc : check (patchSub e a H0 hSub) out = true
  · simp [hc, himp H0 hSub out hc, ProbComp.eval_pure]
  · simp [Bool.eq_false_iff.mpr hc, ProbComp.eval_pure]

private theorem bfrom_sound_salt_split {Salt Tag G₀ F Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Tag] [DecidableEq Tag]
    [Fintype G₀] [Nonempty G₀] [Fintype F] [Nonempty F] {P T : ℕ}
    (O : BitFixingOracle (Salt × Tag) (G₀ × F) P)
    (B : ConfirmerSoundChallenge Salt F → ProbOracleComp (fun _ : Salt × Tag => G₀ × F) Out)
    (check : Salt → F → (Salt × Tag → G₀ × F) → Out → Bool)
    (hgood : ∀ a, a ∉ O.fixed.image Prod.fst → ∀ skC,
      ∑ H, (O.toPMF H).toReal *
          Pr[(B ⟨a, skC⟩ >>= fun out => pure (check a skC H out)).run fun q => pure (H q)] ≤
        ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ skC : F,
        ∑ H, (O.toPMF H).toReal *
          Pr[(B ⟨a, skC⟩ >>= fun out => pure (check a skC H out)).run fun q => pure (H q)] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  have hsalt (a : Salt) : (Fintype.card F : ℝ)⁻¹ * ∑ skC : F, ∑ H, (O.toPMF H).toReal *
        Pr[(B ⟨a, skC⟩ >>= fun out => pure (check a skC H out)).run fun q => pure (H q)] ≤
      (if a ∈ badSalts then (1 : ℝ) else 0) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have h1 : (Fintype.card F : ℝ)⁻¹ * ∑ skC : F, ∑ H, (O.toPMF H).toReal *
          Pr[(B ⟨a, skC⟩ >>= fun out => pure (check a skC H out)).run fun q => pure (H q)] ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skC _ =>
          Probability.PMF.sum_mul_le _ _ _ fun H => Probability.PMF.toReal_apply_le_one _ _)
          (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hFne]
      linarith [show (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skC _ => hgood a ha skC)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hFne,
        one_mul]
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hsalt a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  gcongr

end SliceReduction

/-! ### Unconditional `BF-ROM` Soundness Theorems -/

section BFROM

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [Module F G₀] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem bfrom_sound_exp_eq_avg {Out : Type} {P : ℕ}
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerSoundChallenge Salt F →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Out)
    (tagOf : Salt → F → Out → ConfirmerRoTag G₀ G₁ Gₜ M) (msgOf : Out → M)
    (pred : Salt → F → Out → G₀ → F → Bool) :
    (Game.succProbability (bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let skC ← ProbOracleComp.sample ($ᵗ F)
      let out ← B' ⟨a, skC⟩
      let hOut ← ProbOracleComp.query (a, ConfirmerRoTag.msg (msgOf out))
      let cOut ← ProbOracleComp.query (a, tagOf a skC out)
      return pred a skC out hOut.1 cOut.2) B) : ℝ) =
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ skC : F,
      ∑ H, (O.toPMF H).toReal *
        Pr[(B ⟨a, skC⟩ >>= fun out =>
          pure (pred a skC out (H (a, .msg (msgOf out))).1 (H (a, tagOf a skC out)).2)).run
          fun q => pure (H q)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun skC _ =>
    Finset.sum_congr rfl fun H _ => ?_)
  simp only [run_query, run_pure, pure_bind]
  ring

/-- **Unconditional `BF-ROM` Confirmation Soundness.** Against any `P`-bit-fixing oracle `O`, any
`T`-query malicious confirmer (knowing `skC`) produces an accepting confirmation proof for an
invalid signature with probability at most `P / |Salt| + (T + 1) / |F|`. -/
public theorem bfrom_saltedConfirmerConfirmSound_le {P T : ℕ} {g₀ : G₀} (hg₀ : g₀ ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmSoundOnline Salt G₀ G₁ Gₜ M F) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedConfirmerConfirmSoundExp g₀ pair g₁) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  have he : Function.Injective (ConfirmerRoTag.confirm (G₀ := G₀) (G₁ := G₁) (Gₜ := Gₜ) (M := M)) :=
    fun _ _ h => by
      cases h
      rfl
  refine (bfrom_sound_exp_eq_avg O B
    (fun _ skC out => ConfirmerRoTag.confirm
      ⟨out.pkS, skC • g₀, out.msg, out.sig.ephem, out.sig.masked, out.proof.commG, out.proof.commT⟩)
    (fun out => out.msg)
    (fun a skC out h c =>
      decide (out.sig.salt = a ∧ skC • confirmerPairU pair g₁ out.sig ≠
          pair out.sig.masked g₁ - pair h out.pkS ∧
        out.proof.resp • g₀ = out.proof.commG + c • (skC • g₀) ∧
        out.proof.resp • confirmerPairU pair g₁ out.sig =
          out.proof.commT + c • (pair out.sig.masked g₁ - pair h out.pkS)))).trans_le ?_
  refine bfrom_sound_salt_split O B _ fun a ha skC =>
    good_salt_unique_bad_le O ConfirmerRoTag.confirm he a ha (B ⟨a, skC⟩) (hB ⟨a, skC⟩)
      (fun out => ⟨out.pkS, skC • g₀, out.msg, out.sig.ephem, out.sig.masked,
        out.proof.commG, out.proof.commT⟩) _
      (fun H0 inp c =>
        let uT := pair inp.ephem g₁
        let wT := pair inp.masked g₁ - pair (H0 (a, .msg inp.msg)).1 inp.pkS
        skC • uT ≠ wT ∧ ∃ z : F, z • g₀ = inp.commG + c • (skC • g₀) ∧ z • uT = inp.commT + c • wT)
      (fun _ _ _ _ ⟨hne, _, h1g, h1t⟩ ⟨_, _, h2g, h2t⟩ =>
        confirm_unique_challenge hg₀ hne h1g h1t h2g h2t)
      (fun H0 hSub out hc => by
        simp only [decide_eq_true_eq, patchSub, ↓reduceIte, he.extend_apply] at hc
        obtain ⟨-, hne, h1, h2⟩ := hc
        exact ⟨hne, out.proof.resp, h1, h2⟩)

/-- **Unconditional `BF-ROM` Disavowal Soundness.** Against any `P`-bit-fixing oracle `O`, any
`T`-query malicious confirmer (knowing `skC`) produces an accepting disavowal proof for a valid
signature with probability at most `P / |Salt| + (T + 1) / |F|`. -/
public theorem bfrom_saltedConfirmerDisavowSound_le {P T : ℕ} {g₀ : G₀} (hg₀ : g₀ ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : DisavowSoundOnline Salt G₀ G₁ Gₜ M F) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedConfirmerDisavowSoundExp g₀ pair g₁) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  have he : Function.Injective (ConfirmerRoTag.disavow (G₀ := G₀) (G₁ := G₁) (Gₜ := Gₜ) (M := M)) :=
    fun _ _ h => by
      cases h
      rfl
  refine (bfrom_sound_exp_eq_avg O B
    (fun _ skC out => ConfirmerRoTag.disavow
      ⟨out.pkS, skC • g₀, out.msg, out.sig.ephem, out.sig.masked, out.proof.diff,
        out.proof.commG, out.proof.commT⟩)
    (fun out => out.msg)
    (fun a skC out h c =>
      decide (out.sig.salt = a ∧ skC • confirmerPairU pair g₁ out.sig =
          pair out.sig.masked g₁ - pair h out.pkS ∧ out.proof.diff ≠ 0 ∧
        out.proof.respB • g₀ - out.proof.respA • (skC • g₀) = out.proof.commG ∧
        out.proof.respB • confirmerPairU pair g₁ out.sig -
          out.proof.respA • (pair out.sig.masked g₁ - pair h out.pkS) =
          out.proof.commT + c • out.proof.diff))).trans_le ?_
  refine bfrom_sound_salt_split O B _ fun a ha skC =>
    good_salt_unique_bad_le O ConfirmerRoTag.disavow he a ha (B ⟨a, skC⟩) (hB ⟨a, skC⟩)
      (fun out => ⟨out.pkS, skC • g₀, out.msg, out.sig.ephem, out.sig.masked,
        out.proof.diff, out.proof.commG, out.proof.commT⟩) _
      (fun H0 inp c =>
        let uT := pair inp.ephem g₁
        let wT := pair inp.masked g₁ - pair (H0 (a, .msg inp.msg)).1 inp.pkS
        skC • uT = wT ∧ inp.diff ≠ 0 ∧ ∃ zA zB : F,
          zB • g₀ - zA • (skC • g₀) = inp.commG ∧ zB • uT - zA • wT = inp.commT + c • inp.diff)
      (fun _ _ _ _ ⟨hv, hd, _, _, h1g, h1t⟩ ⟨_, _, _, _, h2g, h2t⟩ =>
        disavow_unique_challenge hg₀ hv hd h1g h1t h2g h2t)
      (fun H0 hSub out hc => by
        simp only [decide_eq_true_eq, patchSub, ↓reduceIte, he.extend_apply] at hc
        obtain ⟨-, hv, hd, h1, h2⟩ := hc
        exact ⟨hv, hd, out.proof.respA, out.proof.respB, h1, h2⟩)

end BFROM

end Cslib.Crypto.AIROM.SaltedConfirmerSig
