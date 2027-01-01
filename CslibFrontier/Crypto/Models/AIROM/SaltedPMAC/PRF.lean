/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Composition
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PRF Security Bounds for Salted Random-Oracle PMAC

This module proves adaptive `q`-query PRF distinguishing bounds for bounded-length salted
random-oracle PMAC `H(a, Sum.inr (k, xor_i H(a, Sum.inl (k, i, msg_i))))` in both `(P, T)`-
`BF-ROM` and `(S, T)`-`AI-ROM`, together with a balanced square-root bound and an asymptotic
`Negligible` corollary.

## Main results

* `Cslib.Crypto.AIROM.SaltedPMAC.bfrom_saltedPmacPRF_le`: unconditional `(P, T)`-`BF-ROM` PRF
  bound `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / 2 ^ m` for all
  `P, q, T, m, L : Nat`.
* `Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacPRF_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacPRF_le_sqrt`: balanced square-root `AI-ROM` bound
  valid for all `S, q, T, m, L : Nat` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedPMAC.negligible_airom_saltedPmacPRF`: asymptotic `Negligible` PRF
  security for polynomially bounded `(q, T, L)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n <= |K n|`, and `n <= m n`.
-/

namespace Cslib.Crypto.AIROM.SaltedPMAC

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Key-Hit Decoupling and `BF-ROM` PRF Bound -/

section BFROM

variable {Salt K State : Type} {m L : ℕ}

private def pmacEquiv :
    Salt × K × ((BitString m × Fin L) ⊕ BitString m) ≃ PMACDomain Salt K m L where
  toFun
    | (a, k, .inl (b, i)) => (a, .inl (k, i, b))
    | (a, k, .inr d) => (a, .inr (k, d))
  invFun
    | (a, .inl (k, i, b)) => (a, k, .inl (b, i))
    | (a, .inr (k, d)) => (a, k, .inr d)
  left_inv := by rintro ⟨_, _, ⟨_, _⟩ | _⟩ <;> rfl
  right_inv := by rintro ⟨_, ⟨_, _, _⟩ | ⟨_, _⟩⟩ <;> rfl

private abbrev pmacSliceF (f : (BitString m × Fin L) ⊕ BitString m → BitString m)
    (msg : PMACMsg m L) : BitString m :=
  f (.inr (UHF.xorHash (fun p => f (.inl p)) msg))

private abbrev pmacSliceSpec (Salt K : Type) (m L : ℕ) :=
  fun _ : Salt × K × ((BitString m × Fin L) ⊕ BitString m) => BitString m

private abbrev pmacSim {α : Type}
    (p : ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) α) :
    ProbOracleComp (pmacSliceSpec Salt K m L) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query (pmacEquiv.symm q)) p

private theorem toPMF_toReal_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (H : D → R) :
    (O.toPMF H).toReal = if ∀ x ∈ O.fixed, H x = O.vals x then
      1 / (Fintype.card R : ℝ) ^ (O.fixedᶜ : Finset D).card else 0 := by
  have hzero {G : D → R} (hG : ¬ ∀ x ∈ O.fixed, G x = O.vals x) : O.toPMF G = 0 :=
    not_not.mp ((PMF.mem_support_iff _ _).not.mp (mt (O.mem_support_toPMF_iff G).mp hG))
  by_cases hH : ∀ x ∈ O.fixed, H x = O.vals x
  · have hcyl := O.toPMF_cylinder_toReal (disjoint_compl_left (a := O.fixed)) H
    have heq : O.toPMF.toOuterMeasure {G | ∀ x ∈ O.fixedᶜ, G x = H x} = O.toPMF H := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_single H]
      · simp
      · exact fun G hne => Set.indicator_apply_eq_zero.mpr fun hG => hzero fun hf =>
          hne <| funext fun x => if hx : x ∈ O.fixed then (hf x hx).trans (hH x hx).symm
            else hG x (Finset.mem_compl.mpr hx)
    rw [ite_eq_left hH, show (O.toPMF H).toReal =
      (O.toPMF.toOuterMeasure {G | ∀ x ∈ O.fixedᶜ, G x = H x}).toReal from congrArg _ heq.symm]
    exact hcyl
  · simp [hH, hzero hH]

private theorem saltedPmacEval_plant [DecidableEq Salt] [DecidableEq K] (a : Salt) (k : K)
    (H : Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m)
    (f : (BitString m × Fin L) ⊕ BitString m → BitString m) (msg : PMACMsg m L) :
    saltedPmacEval (fun x => plantOracle a k H f (pmacEquiv.symm x)) a k msg =
      pmacSliceF f msg := by
  unfold saltedPmacEval pmacDigest pmacSliceF UHF.xorHash
  simp [pmacEquiv, plantOracle]

private noncomputable def hitPmacLoop [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m)
    (f : (BitString m × Fin L) ⊕ BitString m → BitString m) (a : Salt) (k : K)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ℕ → Option (State × BitString m) → ProbComp Bool
  | 0, st => evalFlag H a k false (pmacSim (B (a, st))) fun _ => pure false
  | r' + 1, st =>
    evalFlag H a k false (pmacSim (B (a, st))) fun resp =>
      match resp with
      | .inr _ => pure false
      | .inl p => hitPmacLoop H f a k B r' (some (p.2, pmacSliceF f p.1))

private theorem abs_pmacReal_plant_sub_blind_le [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m)
    (f : (BitString m × Fin L) ⊕ BitString m → BitString m) (a : Salt) (k : K)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      |Pr[(saltedPmacRealLoop a k B r st).run
          fun x => pure (plantOracle a k H f (pmacEquiv.symm x))] -
        Pr[(pmacLoop a (fun msg => pure (pmacSliceF f msg)) B r st).run
          fun x => pure (H (pmacEquiv.symm x))]| ≤ Pr[hitPmacLoop H f a k B r st]
  | 0, st => by
    let c : (PMACMsg m L × State) ⊕ Bool → ProbOracleComp (pmacSliceSpec Salt K m L) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have hrun (G : _ → BitString m) g : (pmacLoop a g B 0 st).run
        (fun x => pure (G (pmacEquiv.symm x))) =
        (pmacSim (B (a, st)) >>= c).run (fun x => pure (G x)) := by
      rw [pmacLoop, run_bind, run_bind, run_simulate]
      exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp [c, run_pure])
    rw [saltedPmacRealLoop, hrun, hrun, hitPmacLoop]
    exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c, run_pure]
  | r' + 1, st => by
    let c₁ : (PMACMsg m L × State) ⊕ Bool → ProbOracleComp (pmacSliceSpec Salt K m L) Bool
      | .inr b => pure b
      | .inl p => pmacSim (saltedPmacEvalM a k p.1 >>= fun t =>
          saltedPmacRealLoop a k B r' (some (p.2, t)))
    let c₂ : (PMACMsg m L × State) ⊕ Bool → ProbOracleComp (pmacSliceSpec Salt K m L) Bool
      | .inr b => pure b
      | .inl p => pmacSim (pmacLoop a (fun msg => pure (pmacSliceF f msg)) B r'
          (some (p.2, pmacSliceF f p.1)))
    rw [show (saltedPmacRealLoop a k B (r' + 1) st).run
          (fun x => pure (plantOracle a k H f (pmacEquiv.symm x))) =
        (pmacSim (B (a, st)) >>= c₁).run (fun x => pure (plantOracle a k H f x)) by
      rw [saltedPmacRealLoop, pmacLoop, run_bind, run_bind, run_simulate]
      exact congrArg (_ >>= ·) (funext fun resp => by
        cases resp <;> simp [c₁, pmacSim, run_pure, run_simulate, saltedPmacRealLoop]),
      show (pmacLoop a (fun msg => pure (pmacSliceF f msg)) B (r' + 1) st).run
          (fun x => pure (H (pmacEquiv.symm x))) =
        (pmacSim (B (a, st)) >>= c₂).run (fun x => pure (H x)) by
      rw [pmacLoop, run_bind, run_bind, run_simulate]
      exact congrArg (_ >>= ·) (funext fun resp => by
        cases resp <;> simp [c₂, pmacSim, run_pure, pure_bind, run_simulate]), hitPmacLoop]
    refine abs_plant_step_le H f a k c₁ c₂ _ fun
      | .inr _ => by simp [c₁, c₂, run_pure]
      | .inl p => by
        simpa only [c₁, c₂, pmacSim, run_simulate, run_query, run_bind, run_saltedPmacEvalM_pure,
          saltedPmacEval_plant, pure_bind] using
          abs_pmacReal_plant_sub_blind_le H f a k B r' (some (p.2, pmacSliceF f p.1))

private theorem sum_hitPmacLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (H : Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m)
    (f : (BitString m × Fin L) ⊕ BitString m → BitString m) (a : Salt)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      ∑ k : K, Pr[hitPmacLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    simpa [hitPmacLoop] using
      sum_evalFlag_le H a ((hB (a, st)).simulate fun q => .query (pmacEquiv.symm q))
        (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, st => by
    refine (sum_evalFlag_le H a ((hB (a, st)).simulate fun q => .query (pmacEquiv.symm q))
      (fun k => fun
        | .inr _ => pure false
        | .inl p => hitPmacLoop H f a k B r' (some (p.2, pmacSliceF f p.1)))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun
        | .inr _ => (Finset.sum_eq_zero fun _ _ => by simp).trans_le (by positivity)
        | .inl p => sum_hitPmacLoop_le H f a hB r' (some (p.2, pmacSliceF f p.1))).trans_eq ?_
    push_cast
    ring

private noncomputable def compileLoop (H₀ : PMACDomain Salt K m L → BitString m) (a : Salt)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ℕ → Option (State × BitString m) → ProbOracleComp (fun _ : PMACMsg m L => BitString m) Bool
  | r, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H₀ x)) with
    | Sum.inr b => return b
    | Sum.inl (msg, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query msg
        compileLoop H₀ a B r' (some (st', t))

private theorem compileLoop_spec (H₀ : PMACDomain Salt K m L → BitString m) (a : Salt)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (compileLoop H₀ a B r st).IsQueryBounded r ∧
      ∀ g : PMACMsg m L → BitString m,
        ProbComp.eval ((pmacLoop a (fun msg => pure (g msg)) B r st).run fun x => pure (H₀ x)) =
          ProbComp.eval ((compileLoop H₀ a B r st).run fun msg => pure (g msg))
  | r, st => by
    unfold pmacLoop compileLoop
    refine ⟨((IsQueryBounded.sample _).bind (m := r) fun resp => ?_).mono (by simp), fun g => ?_⟩
    · match resp, r with
      | .inr b, _ => exact .pure b _
      | .inl _, 0 => exact .pure false 0
      | .inl p, r' + 1 => exact ((IsQueryBounded.query p.1).bind (m := r') fun t =>
          (compileLoop_spec H₀ a B r' (some (p.2, t))).1).mono (Nat.add_comm 1 r').le
    · simp only [run_bind, run_sample, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun resp => by
        match resp, r with
        | .inr _, _ | .inl _, 0 => rfl
        | .inl p, r' + 1 => simpa using (compileLoop_spec H₀ a B r' (some (p.2, g p.1))).2 g)

private theorem uniformOracle_sum_split {ε : Type}
    (g : ((BitString m × Fin L) ⊕ BitString m → BitString m) → PMF ε) :
    (uniformOracle ((BitString m × Fin L) ⊕ BitString m) (BitString m)).bind g =
      (uniformOracle (BitString m × Fin L) (BitString m)).bind fun fIn =>
        (uniformOracle (BitString m) (BitString m)).bind fun fOut => g (Sum.elim fIn fOut) := by
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.sumArrowEquivProdArrow (BitString m × Fin L) (BitString m) (BitString m)).symm,
    PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

private theorem bfrom_pmac_adv_eq
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {P q : ℕ}
    (O : BitFixingOracle (PMACDomain Salt K m L) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    open scoped Classical in
    let O' : BitFixingOracle (Salt × K × ((BitString m × Fin L) ⊕ BitString m)) (BitString m) P :=
      ⟨O.fixed.map pmacEquiv.symm.toEmbedding, by simpa using O.card_le, O.vals ∘ pmacEquiv⟩
    let _ : Fintype (Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m) :=
      Pi.instFintype
    (Game.advantage (bfromGame O (saltedPmacRealExp q) B)
      (bfromGame O (saltedPmacRandExp q) B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H', (O'.toPMF H').toReal *
          (Pr[(saltedPmacRealLoop a k B q none).run fun x => pure (H' (pmacEquiv.symm x))] -
            Pr[(uniformOracle (PMACMsg m L) (BitString m)).bind fun rf =>
              ProbComp.eval ((saltedPmacRandLoop a rf B q none).run
                fun x => pure (H' (pmacEquiv.symm x)))])| := by
  classical
  intro O' _
  have hsumO (g : (PMACDomain Salt K m L → BitString m) → ℝ) :
      ∑ H, (O.toPMF H).toReal * g H = ∑ H', (O'.toPMF H').toReal * g (H' ∘ pmacEquiv.symm) :=
    (Fintype.sum_equiv (Equiv.arrowCongr pmacEquiv (Equiv.refl (BitString m))) _ _ fun H' => by
      have hcard : Fintype.card (Salt × K × ((BitString m × Fin L) ⊕ BitString m)) -
          O'.fixed.card = Fintype.card (PMACDomain Salt K m L) - O.fixed.card := by
        simp [O', Fintype.card_congr pmacEquiv]
      rw [toPMF_toReal_eq, toPMF_toReal_eq]
      simp only [Finset.card_compl, hcard, Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_symm,
        Equiv.refl_apply, Function.comp_apply]
      exact congrArg (· * _) <| if_congr
        ⟨fun h x hx => by simpa [O'] using h (pmacEquiv.symm x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩),
         fun h x hx => by
           obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
           simpa [O'] using h y hy⟩ rfl rfl).symm
  have heval {Y : Type} [Fintype Y] [Nonempty Y] (loop : Salt → Y → _) :
      (Game.succProbability (evalAgainstOracle O.toPMF
        (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
          ProbOracleComp.sample ($ᵗ Y) >>= fun y => loop a y)) : ℝ) =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y,
          ∑ H', (O'.toPMF H').toReal *
            Pr[(loop a y).run fun x => pure (H' (pmacEquiv.symm x))] := by
    rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal, hsumO]
    simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun H' _ => by
        dsimp only [Function.comp_apply]
        ring))
  rw [Game.coe_advantage, bfromGame_eq, bfromGame_eq, saltedPmacRealExp, saltedPmacRandExp,
    heval (fun a k => saltedPmacRealLoop a k B q none),
    heval (fun a rf => saltedPmacRandLoop a rf B q none), ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg abs (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
  rw [show (Fintype.card (PMACMsg m L → BitString m) : ℝ)⁻¹ * ∑ rf, ∑ H', (O'.toPMF H').toReal *
        Pr[(saltedPmacRandLoop a rf B q none).run fun x => pure (H' (pmacEquiv.symm x))] =
      (Fintype.card K : ℝ)⁻¹ * ∑ _k : K, ∑ H', (O'.toPMF H').toReal *
        Pr[(uniformOracle (PMACMsg m L) (BitString m)).bind fun rf =>
          ProbComp.eval ((saltedPmacRandLoop a rf B q none).run
            fun x => pure (H' (pmacEquiv.symm x)))] by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun H' _ => ?_
    rw [Finset.mul_sum, Probability.PMF.bind_apply_toReal, uniformOracle,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]

/-- **BF-ROM Salted RO PMAC PRF Bound.** Holds unconditionally for all `P, q, T, m, L : Nat`
(including `P = 0`, `q = 0`, `T = 0`, `m = 0`, and `L = 0`). -/
public theorem bfrom_saltedPmacPRF_le
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {P q T : ℕ} (O : BitFixingOracle (PMACDomain Salt K m L) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    open scoped Classical in
    (Game.advantage (bfromGame O (saltedPmacRealExp q) B)
      (bfromGame O (saltedPmacRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (2 : ℝ) ^ m := by
  classical
  let O' : BitFixingOracle (Salt × K × ((BitString m × Fin L) ⊕ BitString m)) (BitString m) P :=
    ⟨O.fixed.map pmacEquiv.symm.toEmbedding, by simpa using O.card_le, O.vals ∘ pmacEquiv⟩
  rw [bfrom_pmac_adv_eq O B]
  convert bfrom_slice_avg_le O'
    (fun a k H' => Pr[(saltedPmacRealLoop a k B q none).run fun x => pure (H' (pmacEquiv.symm x))])
    (fun a H' f => Pr[(pmacLoop a (fun msg => pure (pmacSliceF f msg)) B q none).run
      fun x => pure (H' (pmacEquiv.symm x))])
    (fun a k H' f => Pr[hitPmacLoop H' f a k B q none])
    (fun a H' => Pr[(uniformOracle (PMACMsg m L) (BitString m)).bind fun rf =>
      ProbComp.eval ((saltedPmacRandLoop a rf B q none).run fun x => pure (H' (pmacEquiv.symm x)))])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H' f => abs_pmacReal_plant_sub_blind_le H' f a k B q none)
    (fun a H' f => sum_hitPmacLoop_le H' f a hB q none)
    (err := (q.choose 2 : ℝ) / (2 : ℝ) ^ m) fun a H' => ?_
  have hspec := compileLoop_spec (H' ∘ pmacEquiv.symm) a B q none
  have hsp := uniformOracle_sum_split (m := m) (L := L) (fun f =>
    ProbComp.eval ((compileLoop (H' ∘ pmacEquiv.symm) a B q none).run
      fun msg => pure (pmacSliceF f msg)))
  simp only [pmacSliceF, Sum.elim_inl, Sum.elim_inr] at hsp
  rw [show ∑ f, (uniformOracle ((BitString m × Fin L) ⊕ BitString m) (BitString m) f).toReal *
        Pr[(pmacLoop a (fun msg => pure (pmacSliceF f msg)) B q none).run
          fun x => pure (H' (pmacEquiv.symm x))] =
        (Game.succProbability ((uniformOracle (BitString m × Fin L) (BitString m)).bind fun fIn =>
          (uniformOracle (BitString m) (BitString m)).bind fun fOut =>
            ProbComp.eval ((compileLoop (H' ∘ pmacEquiv.symm) a B q none).run
              fun msg => pure (fOut (UHF.xorHash fIn msg)))) : ℝ) by
      rw [Game.coe_succProbability, ← hsp, Probability.PMF.bind_apply_toReal]
      exact Finset.sum_congr rfl fun f _ => congrArg
        ((uniformOracle ((BitString m × Fin L) ⊕ BitString m) (BitString m) f).toReal * ·)
        (congrArg (fun μ => (μ true).toReal) (hspec.2 (pmacSliceF f))),
    show Pr[(uniformOracle (PMACMsg m L) (BitString m)).bind fun rf =>
          ProbComp.eval ((saltedPmacRandLoop a rf B q none).run
            fun x => pure (H' (pmacEquiv.symm x)))] =
        (Game.succProbability ((uniformOracle (PMACMsg m L) (BitString m)).bind fun rf =>
          ProbComp.eval ((compileLoop (H' ∘ pmacEquiv.symm) a B q none).run
            fun msg => pure (rf msg))) : ℝ) from
      congrArg (fun μ => (μ true).toReal) (congrArg (PMF.bind _) (funext fun rf => hspec.2 rf)),
    ← Game.coe_advantage]
  exact advantage_compose_xorHash_le _ hspec.1

end BFROM

/-! ### `AI-ROM` and Asymptotic PRF Bounds -/

section AIROM

variable {Salt K State : Type} {m L : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]

/-- **AI-ROM Salted RO PMAC PRF Bound.** Valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_saltedPmacPRF_le {S q T P : ℕ}
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m)) ((PMACMsg m L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPmacRealGame q A) (saltedPmacRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (2 : ℝ) ^ m) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  open scoped Classical in
  airom_to_bfrom_distinguish_exp_of_le (saltedPmacRealExp q) (saltedPmacRandExp q)
    (fun _ hB => isQueryBounded_saltedPmacRealExp hB)
    (fun _ hB => (isQueryBounded_saltedPmacRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedPmacPRF_le O (A.online σ) (hA.online_bounded σ)

/-- **Balanced Square-Root `AI-ROM` Salted RO PMAC PRF Bound.** Valid for all
`S, q, T, m, L : Nat` and `0 < slack`. -/
public theorem airom_saltedPmacPRF_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m)) ((PMACMsg m L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q * (L + 1) : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedPmacRealGame q A) (saltedPmacRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (2 : ℝ) ^ m + (2 : ℝ) ^ (-slack) := by
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedPmacRealGame q A) (saltedPmacRandGame q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (q.choose 2 : ℝ) / (2 : ℝ) ^ m)
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_saltedPmacPRF_le (q := q) (P := P) A hA hP hslack
      have harg :
          Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ)) / (P : ℝ) := by
        ring
      rw [harg] at hp
      linarith
  linarith

end AIROM

private theorem prf_asymp_step {S q T m L Scard Kcard n : ℕ} {adv : ℝ}
    (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard) (hm : n ≤ m)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) /
          ((Scard : ℝ) * (Kcard : ℝ))) +
      1 / ((Scard : ℝ) * (Kcard : ℝ)) + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (q.choose 2 : ℝ) / (2 : ℝ) ^ m + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ)) +
      ((1 + (q + 1) * T + q * q : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left _ hS_pos)
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) *
        (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by linarith [Real.log_two_lt_one]
  have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht1 : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have ht2 : (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hK
  have hch : q.choose 2 ≤ q * q := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have hm_pow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have ht3 : (q.choose 2 : ℝ) / (2 : ℝ) ^ m ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hm_pow)
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  linarith [show 1 / (2 : ℝ) ^ n + (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n =
      ((1 + (q + 1) * T + q * q : ℕ) : ℝ) / (2 : ℝ) ^ n by
    push_cast
    ring]

/-- **Asymptotic `AI-ROM` Salted RO PMAC PRF Security.** Requires no separate lower bound on
`|Salt n|` beyond `Nonempty (Salt n)`; accepts `S n = 0` with `Salt n = Unit` as well as canonical
`Salt n = K n = BitString n`, `m n = n`, `S n <= 2 ^ n`. -/
public theorem negligible_airom_saltedPmacPRF
    {Salt K State : ℕ → Type} {m L S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (PMACDomain (Salt n) (K n) (m n) (L n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × BitString (m n))) ((PMACMsg (m n) (L n) × State n) ⊕ Bool))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedPmacRealGame (q n) (A n))
      (saltedPmacRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n * (L n + 1)
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + q n * q n
  have hpoly1 : PolynomiallyBounded poly1 :=
    ((hq.add (.const 1)).mul hT).add (hq.mul (hL.add (.const 1)))
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedPmacRealGame (q n) (A n))
        (saltedPmacRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hm, hA] with n hKn hmn hAn
    exact prf_asymp_step Fintype.card_pos hKn hmn
      (airom_saltedPmacPRF_le_sqrt (q := q n) (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedPMAC
