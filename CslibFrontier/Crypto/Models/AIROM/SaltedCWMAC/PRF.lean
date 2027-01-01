/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Defs
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Composition
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PRF Security Bounds for Salted Carter-Wegman-Shoup MAC

This module proves adaptive `q`-query PRF distinguishing bounds for the salted Carter-Wegman-Shoup
universal-hash-then-RO MAC over any `eps`-almost-universal (hence any `eps`-AXU) hash family
`h : KH -> M -> Digest` in both `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`, together with a junk-free
`S = 0` pure-ROM corollary, a balanced square-root bound, and a sharp `Filter.Eventually`
`Negligible` lift.

## Main results

* `Cslib.Crypto.AIROM.SaltedCWMAC.airomGame_zero_eq_bfrom_empty`: identifies any `S = 0` `AI-ROM`
  game with the corresponding empty-oracle `BF-ROM` game.
* `Cslib.Crypto.AIROM.SaltedCWMAC.bfrom_saltedCwmacPRF_le`: unconditional `(P, T)`-`BF-ROM` PRF
  bound `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 * eps` for all `P, q, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le_pure`: junk-free `S = 0` pure-ROM bound
  `((q + 1) * T) / |K| + q.choose 2 * eps` with no `P` or `slack` parameters.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le_sqrt`: balanced square-root `AI-ROM`
  bound valid for all `S, q, T : Nat` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.negligible_airom_saltedCwmacPRF`: asymptotic `Negligible` PRF
  security under sharp positive sufficient hypotheses on `q`, `T`, `S / (|Salt| * |K|)`, `|K|⁻¹`,
  and `eps`.
-/

namespace Cslib.Crypto.AIROM.SaltedCWMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Every `S = 0` `AI-ROM` game coincides with running the online algorithm on the empty advice
string against the empty `0`-bit-fixing oracle. -/
public theorem airomGame_zero_eq_bfrom_empty {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R]
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R 0 γ α) (d : R) :
    airomGame exp A = bfromGame (⟨∅, le_rfl, fun _ => d⟩ : BitFixingOracle D R 0) exp
      (A.online fun i => Fin.elim0 i) := by
  unfold airomGame bfromGame evalAgainstOracle
  rw [SaltedSIV.toPMF_emptyOracle d]
  refine congrArg ((uniformOracle D R).bind ·) (funext fun H => ?_)
  have hσ : A.preprocess H = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
  rw [hσ]

/-! ### Key-Hit Decoupling and `BF-ROM` PRF Bound -/

section BFROM

variable {Salt K KH M Digest Tag State : Type}

/-- Inject the `(a, k)`-slice `Unit + Digest` into `CwmacDomain Salt K Digest`. -/
public def cwmacEmb (a : Salt) (k : K) : Unit ⊕ Digest → CwmacDomain Salt K Digest
  | Sum.inl () => (a, Sum.inl k)
  | Sum.inr d => (a, Sum.inr (k, d))

/-- `cwmacEmb a k` is injective. -/
public theorem cwmacEmb_injective (a : Salt) (k : K) :
    Function.Injective (cwmacEmb (Digest := Digest) a k) := by
  rintro (⟨⟩ | d₁) (⟨⟩ | d₂) h <;> cases h <;> rfl

/-- Evaluate `MAC` from a detached `(a, k)`-slice table `f : Unit + Digest -> KH x Tag`. -/
private def cwmacSliceEval (h : KH → M → Digest) (f : Unit ⊕ Digest → CwmacRange KH Tag)
    (m : M) : Tag :=
  (f (Sum.inr (h (f (Sum.inl ())).1 m))).2

private theorem eval_realLoop_extend_eq_pure (h : KH → M → Digest) (a : Salt) (k : K)
    (H₀ : CwmacDomain Salt K Digest → CwmacRange KH Tag)
    (f : Unit ⊕ Digest → CwmacRange KH Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      let H := Function.extend (cwmacEmb a k) f H₀
      ProbComp.eval ((saltedCwmacRealLoop h a k B r st).run fun x => pure (H x)) =
        ProbComp.eval ((cwmacLoop a (fun m => pure (cwmacSliceEval h f m)) B r st).run
          fun x => pure (H x))
  | 0, _ => by rw [saltedCwmacRealLoop, cwmacLoop, cwmacLoop]
  | r' + 1, st => by
    have hf := (cwmacEmb_injective (Digest := Digest) a k).extend_apply f H₀
    have h1 : Function.extend (cwmacEmb a k) f H₀ (a, Sum.inl k) = f (Sum.inl ()) :=
      hf (Sum.inl ())
    have h2 : ∀ d, Function.extend (cwmacEmb a k) f H₀ (a, Sum.inr (k, d)) = f (Sum.inr d) :=
      fun d => hf (Sum.inr d)
    dsimp only
    rw [saltedCwmacRealLoop, cwmacLoop, cwmacLoop]
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      simpa [saltedCwmacRealLoop, cwmacQueryM, cwmacSliceEval, run_bind, run_query, run_pure,
        h1, h2] using
        eval_realLoop_extend_eq_pure h a k H₀ f B r' (some (p.2, cwmacSliceEval h f p.1))

private noncomputable def compileLoop (H₀ : CwmacDomain Salt K Digest → CwmacRange KH Tag)
    (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ℕ → Option (State × Tag) → ProbOracleComp (fun _ : M => Tag) Bool
  | r, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H₀ x)) with
    | Sum.inr b => return b
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query m
        compileLoop H₀ a B r' (some (st', t))

private theorem compileLoop_spec (H₀ : CwmacDomain Salt K Digest → CwmacRange KH Tag) (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (compileLoop H₀ a B r st).IsQueryBounded r ∧
      ∀ g : M → Tag,
        ProbComp.eval ((cwmacLoop a (fun m => pure (g m)) B r st).run fun x => pure (H₀ x)) =
          ProbComp.eval ((compileLoop H₀ a B r st).run fun m => pure (g m))
  | r, st => by
    unfold cwmacLoop compileLoop
    refine ⟨((IsQueryBounded.sample _).bind (m := r) fun resp => ?_).mono (by simp), fun g => ?_⟩
    · match resp, r with
      | .inr b, _ => exact .pure b _
      | .inl _, 0 => exact .pure false 0
      | .inl p, r' + 1 =>
        exact ((IsQueryBounded.query p.1).bind (m := r') fun t =>
          (compileLoop_spec H₀ a B r' (some (p.2, t))).1).mono (Nat.add_comm 1 r').le
    · simp only [run_bind, run_sample, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      match resp, r with
      | .inr _, _ => rfl
      | .inl _, 0 => rfl
      | .inl p, r' + 1 => simpa using (compileLoop_spec H₀ a B r' (some (p.2, g p.1))).2 g

private theorem adv_cwmac_extend_pw_le [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (H₀ : CwmacDomain Salt K Digest → CwmacRange KH Tag)
    (f : Unit ⊕ Digest → CwmacRange KH Tag)
    (prog : ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool) :
    let bad (x : CwmacDomain Salt K Digest) (_ : CwmacRange KH Tag) : Bool :=
      decide (cwmacSaltOf x = a ∧ cwmacKeyOf x = k)
    (Game.advantage
      (ProbComp.eval (prog.run fun x => pure (Function.extend (cwmacEmb a k) f H₀ x)))
      (ProbComp.eval (prog.run fun x => pure (H₀ x))) : ℝ≥0∞) ≤
      ((ProbComp.eval (prog.runLog fun x => pure (H₀ x))).map
        fun z => z.2.any fun p => bad p.1 p.2) true := by
  intro bad
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun x => PMF.pure (H₀ x))
    (fun x => PMF.pure (Function.extend (cwmacEmb a k) f H₀ x)) bad fun x _ hx => by
      rw [Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => by
        cases y <;> subst hy <;> simp [cwmacEmb, cwmacSaltOf, cwmacKeyOf, bad] at hx]).closeTo_run
    prog false).map Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun x => PMF.pure (H₀ x)) = fun x => ProbComp.eval (pure (H₀ x)) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun x => pure (H₀ x)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

private theorem avg_adv_cwmac_extend_le [Fintype K] [Nonempty K] {q T : ℕ}
    (h : KH → M → Digest) (a : Salt) (H₀ : CwmacDomain Salt K Digest → CwmacRange KH Tag)
    (f : Unit ⊕ Digest → CwmacRange KH Tag)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∑ k : K, (PMF.uniformOfFintype K) k *
      (Game.advantage
        (ProbComp.eval ((saltedCwmacRealLoop h a k B q none).run
          fun x => pure (Function.extend (cwmacEmb a k) f H₀ x)))
        (ProbComp.eval ((cwmacLoop a (fun m => pure (cwmacSliceEval h f m)) B q none).run
          fun x => pure (H₀ x))) : ℝ≥0∞)) ≤
      (((q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
  classical
  let prog := cwmacLoop a (fun m => pure (cwmacSliceEval h f m)) B q none
  have hq : prog.IsQueryBounded ((q + 1) * T) := by
    simpa using isQueryBounded_cwmacLoop (cf := 0) a (fun _ => .pure _ 0) hB q none
  have hpt : ∀ k, _ ≤ _ := fun k => eval_realLoop_extend_eq_pure h a k H₀ f B q none ▸
    adv_cwmac_extend_pw_le a k H₀ f prog
  refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) zero_le).trans ?_
  rw [← (tsum_fintype _ : (∑' k : K, _) = _), ← PMF.bind_apply]
  refine (Probability.PMF.bind_uniformOfFintype_map_true_le
    (ProbComp.eval (prog.runLog fun x => pure (H₀ x))) _ _ fun z hz =>
    (MeasureTheory.measure_mono fun k hk => by
      obtain ⟨p, hp, ha, hk'⟩ :
          ∃ p ∈ z.2, cwmacSaltOf p.1 = a ∧ cwmacKeyOf p.1 = k := by simpa using hk
      exact List.mem_filterMap.mpr ⟨p, hp, by simp [ha, hk']⟩).trans
    ((Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le
      (z.2.filterMap fun p => if cwmacSaltOf p.1 = a then some (cwmacKeyOf p.1) else none)).trans
      (mul_le_mul_left (Nat.cast_le.mpr
        ((List.length_filterMap_le ..).trans (hq.length_runLog_le _ z hz))) _))).trans_eq
    (by simp [div_eq_mul_inv])

private def cwmacSliceEquiv :
    ((KH × (Digest → Tag)) × (Tag × (Digest → KH))) ≃
      ((Unit ⊕ Digest) → CwmacRange KH Tag) where
  toFun
    | ((kh, fOut), (t0, fRest)), Sum.inl () => (kh, t0)
    | ((_, fOut), (_, fRest)), Sum.inr d => (fRest d, fOut d)
  invFun f :=
    (((f (Sum.inl ())).1, fun d => (f (Sum.inr d)).2),
     ((f (Sum.inl ())).2, fun d => (f (Sum.inr d)).1))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv f := funext fun s => by
    cases s with
    | inl u =>
      cases u
      rfl
    | inr _ => rfl

private theorem avg_decouple_salt_le {P q T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
    [Fintype Tag] [Nonempty Tag]
    (h : KH → M → Digest) (O : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) P)
    (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    Game.advantage
      ((PMF.uniformOfFintype K).bind fun k => O.toPMF.bind fun H =>
        ProbComp.eval ((saltedCwmacRealLoop h a k B q none).run fun x => pure (H x)))
      (O.toPMF.bind fun H₀ => (uniformOracle (Unit ⊕ Digest) (CwmacRange KH Tag)).bind fun f =>
        ProbComp.eval ((cwmacLoop a (fun m => pure (cwmacSliceEval h f m)) B q none).run
          fun x => pure (H₀ x))) ≤
      (((O.fixed.filter fun x => cwmacSaltOf x = a).image cwmacKeyOf).card : ℝ≥0) /
          Fintype.card K +
        (((q + 1) * T : ℕ) : ℝ≥0) / Fintype.card K := by
  let badKeys := (O.fixed.filter fun x => cwmacSaltOf x = a).image cwmacKeyOf
  let μ := O.toPMF.bind fun H₀ =>
    (uniformOracle (Unit ⊕ Digest) (CwmacRange KH Tag)).map (H₀, ·)
  let g0 (p : (CwmacDomain Salt K Digest → CwmacRange KH Tag) ×
      (Unit ⊕ Digest → CwmacRange KH Tag)) k : Game := ProbComp.eval
    ((saltedCwmacRealLoop h a k B q none).run
      fun x => pure (Function.extend (cwmacEmb a k) p.2 p.1 x))
  let g1p (p : (CwmacDomain Salt K Digest → CwmacRange KH Tag) ×
      (Unit ⊕ Digest → CwmacRange KH Tag)) : Game := ProbComp.eval
    ((cwmacLoop a (fun m => pure (cwmacSliceEval h p.2 m)) B q none).run fun x => pure (p.1 x))
  have hfree : ∀ k ∉ badKeys, ∀ r, cwmacEmb a k r ∉ O.fixed := fun k hk r hr =>
    hk (Finset.mem_image.mpr ⟨cwmacEmb a k r,
      Finset.mem_filter.mpr ⟨hr, by rcases r with ⟨⟩ | _ <;> rfl⟩,
      by rcases r with ⟨⟩ | _ <;> rfl⟩)
  simp only [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_natCast,
    ENNReal.coe_div (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card K : ℝ≥0) ≠ 0)]
  rw [← PMF.bind_const (PMF.uniformOfFintype K) (O.toPMF.bind _)]
  refine ((Game.coe_advantage_bind_le_tsum _ _ _).trans_eq (tsum_fintype _)).trans ?_
  rw [← Finset.sum_sdiff (Finset.subset_univ badKeys), add_comm]
  refine add_le_add ((Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)) zero_le).trans_eq
      (by simp [badKeys, PMF.uniformOfFintype_apply, div_eq_mul_inv])) ?_
  refine (Finset.sum_le_sum (g := fun k => (PMF.uniformOfFintype K) k *
      ∑ p, μ p * (Game.advantage (g0 p k) (g1p p) : ℝ≥0∞)) fun k hk =>
    mul_le_mul_of_nonneg_left (by
      rw [← O.toPMF_bind_bind_extend (cwmacEmb_injective a k) (hfree k (Finset.mem_sdiff.mp hk).2)]
      simpa only [μ, pmf_norm] using
        (Game.coe_advantage_bind_le_tsum μ (g0 · k) g1p).trans_eq (tsum_fintype _)) zero_le).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le).trans ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun p _ => by
    simp_rw [mul_left_comm ((PMF.uniformOfFintype K) _) (μ p), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (avg_adv_cwmac_extend_le h a p.1 p.2 hB) zero_le).trans_eq
    (by rw [← Finset.sum_mul, (tsum_fintype μ).symm.trans μ.tsum_coe, one_mul])

private theorem uniformOracle_cwmac_split [Fintype KH] [Nonempty KH]
    [Fintype Digest] [DecidableEq Digest] [Fintype Tag] [Nonempty Tag] {α : Type}
    (g : KH → (Digest → Tag) → PMF α) :
    (uniformOracle (Unit ⊕ Digest) (CwmacRange KH Tag)).bind
      (fun f => g (f (Sum.inl ())).1 (fun d => (f (Sum.inr d)).2)) =
      (PMF.uniformOfFintype KH).bind fun kh =>
        (uniformOracle Digest Tag).bind fun fOut => g kh fOut := by
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv cwmacSliceEquiv, PMF.bind_map,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  change (PMF.uniformOfFintype KH).bind (fun kh =>
    (PMF.uniformOfFintype (Digest → Tag)).bind fun fOut =>
      (PMF.uniformOfFintype (Tag × (Digest → KH))).bind fun _ => g kh fOut) = _
  simp_rw [PMF.bind_const]
  rfl

/-- **BF-ROM Salted Carter-Wegman-Shoup MAC PRF Bound.** Holds unconditionally for all
`P, q, T : Nat` (including `P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`, and `eps = 0`) and any
`eps`-almost-universal hash family `h` (including any `eps`-AXU family via
`IsDeltaUniversalHash.isUniversalHash`). -/
public theorem bfrom_saltedCwmacPRF_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    {P q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (O : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCwmacRealExp h q) B)
      (bfromGame O (saltedCwmacRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) * (ε : ℝ) := by
  let gHyb : Game := (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H₀ =>
    (uniformOracle (Unit ⊕ Digest) (CwmacRange KH Tag)).bind fun f =>
      ProbComp.eval ((cwmacLoop a (fun m => pure (cwmacSliceEval h f m)) B q none).run
        fun x => pure (H₀ x))
  refine (NNReal.coe_le_coe.mpr (Game.advantage_triangle _ gHyb _)).trans ?_
  rw [NNReal.coe_add]
  refine add_le_add ?_ ?_
  · rw [show bfromGame O (saltedCwmacRealExp h q) B = (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype K).bind fun k => O.toPMF.bind fun H =>
          ProbComp.eval ((saltedCwmacRealLoop h a k B q none).run fun x => pure (H x)) by
      simp only [saltedCwmacRealExp, bfromGame, evalAgainstOracle, run_bind, run_sample,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      exact (PMF.bind_comm ..).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm ..))]
    refine (NNReal.coe_le_coe.mpr ((Game.advantage_bind_uniformOfFintype_le_avg _ _).trans
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
        avg_decouple_salt_le (q := q) h O a B hB) zero_le))).trans ?_
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, add_div, div_div, mul_comm (Fintype.card K : ℝ),
      mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := Salt))]
    gcongr
    exact_mod_cast ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm).trans O.card_le
  · rw [show bfromGame O (saltedCwmacRandExp q) B = (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H₀ => (uniformOracle M Tag).bind fun rf =>
          ProbComp.eval ((saltedCwmacRandLoop a rf B q none).run fun x => pure (H₀ x)) by
      simp only [saltedCwmacRandExp, bfromGame, evalAgainstOracle, uniformOracle, run_bind,
        run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact PMF.bind_comm ..]
    refine Game.advantage_bind_le (PMF.uniformOfFintype Salt) _ _ fun a =>
      Game.advantage_bind_le O.toPMF _ _ fun H₀ => ?_
    dsimp only [cwmacSliceEval]
    rw [uniformOracle_cwmac_split (g := fun kh fOut =>
      ProbComp.eval ((cwmacLoop a (fun m => pure (fOut (h kh m))) B q none).run
        fun x => pure (H₀ x)))]
    have hspec := compileLoop_spec H₀ a B q none
    simp_rw [saltedCwmacRandLoop, hspec.2]
    exact advantage_compose_uhf_le (PMF.uniformOfFintype KH) h hh _ hspec.1

end BFROM

/-! ### `AI-ROM`, Pure-ROM, and Asymptotic PRF Bounds -/

section AIROM

variable {Salt K KH M Digest Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]

/-- **AI-ROM Salted Carter-Wegman-Shoup MAC PRF Bound.** Valid for all `P >= 1` and `slack > 0`. -/
public theorem airom_saltedCwmacPRF_le {S q T P : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCwmacRealGame h q A) (saltedCwmacRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) * (ε : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedCwmacRealExp h q) (saltedCwmacRandExp q)
    (fun _ hB => isQueryBounded_saltedCwmacRealExp h hB)
    (fun _ hB => (isQueryBounded_saltedCwmacRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedCwmacPRF_le h hh O (A.online σ) (hA.online_bounded σ)

/-- **Pure-ROM (`S = 0`) Salted Carter-Wegman-Shoup MAC PRF Corollary.** Junk-free bound with no
presampling budget `P` or `slack`. -/
public theorem airom_saltedCwmacPRF_le_pure {q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) 0
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedCwmacRealGame h q A) (saltedCwmacRandGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q.choose 2 : ℝ) * (ε : ℝ) := by
  let d : CwmacRange KH Tag := Classical.choice inferInstance
  rw [saltedCwmacRealGame, saltedCwmacRandGame,
    airomGame_zero_eq_bfrom_empty _ A d, airomGame_zero_eq_bfrom_empty _ A d]
  have hb := bfrom_saltedCwmacPRF_le (q := q) h hh
    (⟨∅, le_rfl, fun _ => d⟩ : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) 0)
    (A.online fun i => Fin.elim0 i) (hA.online_bounded _)
  simpa only [Nat.cast_zero, zero_div, zero_add] using hb

/-- **Balanced Square-Root `AI-ROM` Salted Carter-Wegman-Shoup MAC PRF Bound.** Valid for all
`S, q, T : Nat` and `slack > 0`. -/
public theorem airom_saltedCwmacPRF_le_sqrt {S q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + 2 * q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedCwmacRealGame h q A) (saltedCwmacRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) * (ε : ℝ) + (2 : ℝ) ^ (-slack) := by
  have hb := airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedCwmacRealGame h q A) (saltedCwmacRandGame q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q.choose 2 : ℝ) * (ε : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_saltedCwmacPRF_le (q := q) (P := P) h hh A hA hP hslack
      have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ)) / (P : ℝ) := by ring
      rw [harg] at hp
      linarith
  linarith

end AIROM

private theorem cwmac_prf_asymp_step {S q T Scard Kcard n : ℕ} {ε adv : ℝ}
    (hS_pos : 0 < Scard) (hK_pos : 0 < Kcard) (hε : 0 ≤ ε)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          ((Scard : ℝ) * (Kcard : ℝ))) +
      1 / ((Scard : ℝ) * (Kcard : ℝ)) + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (q.choose 2 : ℝ) * ε + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) * (Kcard : ℝ)⁻¹) * (((q + 1) * T + 2 * q : ℕ) : ℝ)) +
      ((1 + (q + 1) * T : ℕ) : ℝ) * (Kcard : ℝ)⁻¹ +
      ((q * q : ℕ) : ℝ) * ε + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hScard_ge : (1 : ℝ) ≤ (Scard : ℝ) := by exact_mod_cast hS_pos
  have hSK_ge : (Kcard : ℝ) ≤ (Scard : ℝ) * (Kcard : ℝ) :=
    le_mul_of_one_le_left (by positivity) hScard_ge
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) * (Kcard : ℝ)⁻¹) *
        (((q + 1) * T + 2 * q : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul, ← one_div,
      mul_one_div]
    gcongr
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht1 : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ (Kcard : ℝ)⁻¹ := by
    rw [← one_div]
    gcongr
  have hch : q.choose 2 ≤ q * q := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : (q.choose 2 : ℝ) * ε ≤ ((q * q : ℕ) : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hch) hε
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  have hlin : (Kcard : ℝ)⁻¹ + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) =
      ((1 + (q + 1) * T : ℕ) : ℝ) * (Kcard : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    push_cast
    ring
  linarith

/-- **Asymptotic `AI-ROM` Salted Carter-Wegman-Shoup MAC PRF Security.** Sharp lift requiring only
`PolynomiallyBounded q`, `PolynomiallyBounded T`, `Negligible (S n / (|Salt n| * |K n|))`,
`Negligible (|K n|⁻¹)`, eventual `eps n`-universality of `h n`, `Negligible eps`, and eventual
`T n`-query boundedness of `A n`. -/
public theorem negligible_airom_saltedCwmacPRF
    {Salt K KH M Digest Tag State : ℕ → Type} {S q T : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (KH n)] [∀ n, Nonempty (KH n)]
    [∀ n, Fintype (Digest n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]
    (h : ∀ n, KH n → M n → Digest n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : Negligible (fun n => (Fintype.card (K n) : ℝ≥0)⁻¹))
    (hε_univ : ∀ᶠ n in Filter.atTop,
      IsUniversalHash (PMF.uniformOfFintype (KH n)) (h n) (ε n))
    (hε_neg : Negligible ε)
    (A : ∀ n, AIROMAdversary (CwmacDomain (Salt n) (K n) (Digest n)) (CwmacRange (KH n) (Tag n))
      (S n) (Salt n × Option (State n × Tag n)) ((M n × State n) ⊕ Bool))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCwmacRealGame (h n) (q n) (A n))
      (saltedCwmacRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + 2 * q n
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n
  let poly3 : ℕ → ℕ := fun n => q n * q n
  have hpoly1 : PolynomiallyBounded poly1 :=
    ((hq.add (.const 1)).mul hT).add ((PolynomiallyBounded.const 2).mul hq)
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)
  have hpoly3 : PolynomiallyBounded poly3 := hq.mul hq
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedCwmacRealGame (h n) (q n) (A n))
        (saltedCwmacRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) * (Fintype.card (K n) : ℝ)⁻¹) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) * (Fintype.card (K n) : ℝ)⁻¹ +
        (poly3 n : ℝ) * (ε n : ℝ) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hε_univ, hA] with n hεn hAn
    exact cwmac_prf_asymp_step Fintype.card_pos Fintype.card_pos (NNReal.coe_nonneg (ε n))
      (airom_saltedCwmacPRF_le_sqrt (q := q n) (h n) hεn (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedCWMAC
