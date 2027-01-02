/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith

/-!
# Unconditional Zero-RO-Query `BF-ROM` Unforgeability Bound for Salted Anonymous Credentials

Proves the unconditional concrete `(P, 0)`-`BF-ROM` unforgeability bound
`P / |Salt| + 1 / |F|` for adaptive `q`-issuance-query `SaltedAnonCred` forgers making zero
random-oracle queries per round (`T = 0`), valid for all `P`, `q`, and `|Salt|` with no
computational hardness assumption.

Also exports the reusable `BF-ROM` salt-slice resampling lemma
`abs_evalAgainstOracle_sub_resampleSaltSlice_le`, which decouples the `a`-slice of any salted
oracle experiment from a `P`-bit-fixing oracle `O` at additive cost at most `P / |Salt|`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.resampleSaltSlice`: resamples the `a`-slice of a salted
  oracle program from an independent uniform slice `s <- $t (Q -> Out)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.abs_evalAgainstOracle_sub_resampleSaltSlice_le`: concrete
  `P / |Salt|` salt-slice resampling gap in `BF-ROM`.
* `Cslib.Crypto.AIROM.SaltedAnonCred.bfrom_anonCredForge_zero_le`: unconditional `(P, 0)`-`BF-ROM`
  bound `P / |Salt| + 1 / |F|` for all `P`, `q`, and `|Salt|`.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

/-! ### Reusable `BF-ROM` Salt-Slice Resampling -/

section SaltResample

/-- Resample the `a`-slice of a salted oracle program `prog a` from an independent uniform slice
`s : Q -> Out`, forwarding all off-slice queries `(a', q)` (`a' != a`) to the ambient oracle. -/
@[expose] public noncomputable def resampleSaltSlice {Salt Q Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Q] [DecidableEq Q] [Fintype Out] [Nonempty Out]
    (prog : Salt → ProbOracleComp (fun _ : Salt × Q => Out) Bool) :
    ProbOracleComp (fun _ : Salt × Q => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let s ← ProbOracleComp.sample ($ᵗ (Q → Out))
  (prog a).simulate fun (a', q) =>
    if a' = a then pure (s q) else ProbOracleComp.query (a', q)

/-- Simulating the `a`-slice of `p` with a fixed table `s` against off-slice oracle `H0` matches
running `p` against `Function.extend (fun q => (a, q)) s H0`. -/
public theorem run_simulate_saltSlice {Salt Q Out : Type} [DecidableEq Salt]
    (a : Salt) (s : Q → Out) (H₀ : Salt × Q → Out)
    (p : ProbOracleComp (fun _ : Salt × Q => Out) Bool) :
    (p.simulate fun (a', q) => if a' = a then pure (s q) else ProbOracleComp.query (a', q)).run
        (fun x => pure (H₀ x)) =
      p.run (fun x => pure (Function.extend (fun q : Q => (a, q)) s H₀ x)) := by
  have hfun : (fun x : Salt × Q =>
        ((if x.1 = a then pure (s x.2)
          else ProbOracleComp.query (spec := fun _ : Salt × Q => Out) x) :
          ProbOracleComp (fun _ : Salt × Q => Out) Out).run fun y => pure (H₀ y)) =
      fun x => pure (Function.extend (fun q : Q => (a, q)) s H₀ x) := by
    funext ⟨a', q⟩
    by_cases ha : a' = a
    · subst ha
      simp [(Prod.mk_right_injective a').extend_apply]
    · have hnot : ¬ ∃ q' : Q, (a, q') = (a', q) := fun ⟨_, hq⟩ => ha (congrArg Prod.fst hq).symm
      simp [ha, Function.extend_apply' _ _ _ hnot]
  rw [run_simulate, hfun]

/-- **Generic `BF-ROM` Salt-Slice Resampling Bound.** Replacing the `a`-slice of a `P`-bit-fixing
oracle `O` by an independent uniform slice shifts the acceptance probability of any salted oracle
program `prog` by at most `P / |Salt|`. -/
public theorem abs_evalAgainstOracle_sub_resampleSaltSlice_le {Salt Q Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Q] [DecidableEq Q] [Fintype Out] [Nonempty Out] {P : ℕ}
    (O : BitFixingOracle (Salt × Q) Out P)
    (prog : Salt → ProbOracleComp (fun _ : Salt × Q => Out) Bool) :
    |(Game.succProbability (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        prog a)) : ℝ) -
      (Game.succProbability (evalAgainstOracle O.toPMF (resampleSaltSlice prog)) : ℝ)| ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  let body (a : Salt) (H : Salt × Q → Out) : PMF Bool :=
    ProbComp.eval ((prog a).run fun x => pure (H x))
  let p₁ (a : Salt) : PMF Bool := O.toPMF.bind (body a)
  let p₂ (a : Salt) : PMF Bool :=
    O.toPMF.bind fun H₀ => (uniformOracle Q Out).bind fun s =>
      body a (Function.extend (fun q => (a, q)) s H₀)
  have h1 : evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        prog a) = (PMF.uniformOfFintype Salt).bind p₁ := by
    simp only [evalAgainstOracle, p₁, body, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    exact PMF.bind_comm _ _ _
  have h2 : evalAgainstOracle O.toPMF (resampleSaltSlice prog) =
      (PMF.uniformOfFintype Salt).bind p₂ := by
    simp only [evalAgainstOracle, resampleSaltSlice, p₂, body, run_bind, run_sample,
      run_simulate_saltSlice, ProbComp.eval_bind, ProbComp.eval_uniform, uniformOracle]
    exact PMF.bind_comm _ _ _
  have hSalt_nn : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [Game.coe_succProbability, Game.coe_succProbability, h1, h2,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hSalt_nn,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hSalt_nn
  calc ∑ a : Salt, |(p₁ a true).toReal - (p₂ a true).toReal|
      ≤ ∑ a : Salt, if a ∈ O.fixed.image Prod.fst then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ O.fixed.image Prod.fst
        · rw [ite_eq_left ha]
          exact abs_sub_le_iff.mpr
            ⟨by linarith [ENNReal.toReal_nonneg (a := p₂ a true),
                Probability.PMF.toReal_apply_le_one (p₁ a) true],
             by linarith [ENNReal.toReal_nonneg (a := p₁ a true),
                Probability.PMF.toReal_apply_le_one (p₂ a) true]⟩
        · have hfree : ∀ q : Q, (a, q) ∉ O.fixed := fun q hq =>
            ha (Finset.mem_image.mpr ⟨(a, q), hq, rfl⟩)
          have heq : p₂ a = p₁ a :=
            O.toPMF_bind_bind_extend (Prod.mk_right_injective a) hfree (body a)
          simp [ha, heq]
    _ = ((O.fixed.image Prod.fst).card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (P : ℝ) := by exact_mod_cast Finset.card_image_le.trans O.card_le

end SaltResample

/-! ### Unconditional Zero-RO-Query Unforgeability Bound -/

section ZeroQuery

private def splitSliceEquiv {F G₀ Gₜ Attr Ctx : Type} [Zero G₀] :
    (AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F) ≃
      ((Attr → AnonCredOut G₀ F) × (ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)) ×
        (ShowCommit Attr G₀ Gₜ Ctx → F) where
  toFun s := ((fun attr => s (.issue attr), fun inp => (s (.showChal inp)).elem),
    fun inp => (s (.showChal inp)).chal)
  invFun
    | ((hIss, hPad), hFs), .issue attr => hIss attr
    | ((hIss, hPad), hFs), .showChal inp => ⟨hPad inp, hFs inp⟩
  left_inv s := by
    funext q
    cases q <;> rfl
  right_inv
    | ((_, _), _) => rfl

private noncomputable def spliceFs {F G₀ Gₜ Salt Attr Ctx : Type} [Zero G₀] (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → AnonCredOut G₀ F) (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (hFs : ShowCommit Attr G₀ Gₜ Ctx → F) :
    Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F :=
  Function.extend (fun q => (a, q))
    (splitSliceEquiv.symm ((hIss, hPad), hFs)) H₀

/-- A zero-RO-query `ProbOracleComp` executes identically under any two oracle handlers. -/
public theorem run_of_isQueryBounded_zero {D R α : Type}
    (H₁ H₂ : D → ProbComp R) {p : ProbOracleComp (fun _ : D => R) α}
    (hp : p.IsQueryBounded 0) : p.run H₁ = p.run H₂ := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    have hcont : ∀ i : Fin (n + 1), (cont i).IsQueryBounded 0 :=
      (OracleComp.IsCostBounded.liftBind_iff.mp hp).2
    change (ProbComp.unifFin n >>= fun x => (cont x).run H₁) =
      (ProbComp.unifFin n >>= fun x => (cont x).run H₂)
    exact congrArg (ProbComp.unifFin n >>= ·) (funext fun x => ih x (hcont x))
  | query_bind q cont _ =>
    have hcost := (OracleComp.IsCostBounded.liftBind_iff.mp hp).1
    simp at hcost

/-- **Single-Challenge Special-Soundness Bound.** For any fixed presentation `pf` and base `h`, at
most one challenge `c : F` can make `anonCredVerifyCheck` accept, so a uniform challenge accepts
with probability at most `1 / |F|`. -/
public theorem prob_anonCredVerifyCheck_uniform_le {F G₀ G₁ Gₜ : Type} [Field F] [Fintype F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (pk : IssuerPK G₁) (h : G₀) (pf : ShowProof G₀ Gₜ F) :
    (Game.succProbability (ProbComp.eval (do
        let c ← $ᵗ F
        return anonCredVerifyCheck pair g₁ pk h c pf)) : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hle : ((PMF.uniformOfFintype F).bind fun c =>
      PMF.pure (anonCredVerifyCheck pair g₁ pk h c pf)) true ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
    by_cases hsig : pf.sig1 = 0
    · simp [anonCredVerifyCheck, hsig]
    · by_cases hex : ∃ c₀ : F, anonCredVerifyCheck pair g₁ pk h c₀ pf = true
      · obtain ⟨c₀, hc₀⟩ := hex
        have huniq : ∀ c : F, anonCredVerifyCheck pair g₁ pk h c pf = true → c = c₀ := by
          intro c hc
          obtain ⟨_, h1, _⟩ := of_decide_eq_true hc
          obtain ⟨_, h2, _⟩ := of_decide_eq_true hc₀
          have hsub : (c - c₀) • pf.sig1 = 0 := by
            rw [sub_smul, add_left_cancel (h1.symm.trans h2), sub_self]
          exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp (fun hs0 => False.elim (hsig hs0))
        refine (Probability.PMF.bind_apply_mono_on_support _
            (g := fun c => PMF.pure (decide (c = c₀))) true fun c _ => ?_).trans_eq ?_
        · by_cases htc : anonCredVerifyCheck pair g₁ pk h c pf = true
          · simp [huniq c htc, hc₀]
          · simp [Bool.eq_false_iff.mpr htc]
        · simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply]
          rw [tsum_eq_single c₀ (fun c hc => by simp [hc])]
          simp
      · have hfalse : ∀ c : F, anonCredVerifyCheck pair g₁ pk h c pf = false := fun c =>
          Bool.eq_false_iff.mpr fun hc => hex ⟨c, hc⟩
        simp [hfalse]
  rw [Game.coe_succProbability, one_div]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  exact (ENNReal.toReal_mono (by simp) hle).trans_eq
    (by rw [ENNReal.toReal_inv, ENNReal.toReal_natCast])

private theorem apply_true_le_card_inv_of_succProb {F : Type} [Fintype F] [Nonempty F]
    {μ : PMF Bool} (h : (Game.succProbability μ : ℝ) ≤ 1 / (Fintype.card F : ℝ)) :
    μ true ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [Game.coe_succProbability, one_div] at h
  have hof := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast] at hof

section ZeroSlice

variable {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]

private theorem eval_forgeLoop_zero_ro_le
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F) (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → AnonCredOut G₀ F) (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    {B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (r : ℕ) (log : List Attr) (st : Option (State × G₀)),
      ((uniformOracle (ShowCommit Attr G₀ Gₜ Ctx) F).bind fun hFs =>
        ProbComp.eval ((anonCredForgeLoop pair g₁ sk a B r log st).run fun x =>
          pure (spliceFs a H₀ hIss hPad hFs x))) true ≤ (Fintype.card F : ℝ≥0∞)⁻¹
  | r, log, st => by
    let Hconst := spliceFs a H₀ hIss hPad (fun _ => 0)
    have hstep (hFs : ShowCommit Attr G₀ Gₜ Ctx → F) :
        ProbComp.eval ((anonCredForgeLoop pair g₁ sk a B r log st).run fun x =>
          pure (spliceFs a H₀ hIss hPad hFs x)) =
        (ProbComp.eval ((B ⟨sk.pkOf g₁, a, st⟩).run fun x => pure (Hconst x))).bind fun resp =>
          match resp with
          | .forge attr ctx pf =>
            if attr ∈ log then PMF.pure false
            else PMF.pure (anonCredVerifyCheck pair g₁ (sk.pkOf g₁) (hIss attr).elem.val
              (hFs (pf.commitOf attr ctx)) pf)
          | .issue attr u st' =>
            match r with
            | 0 => PMF.pure false
            | r' + 1 =>
              ProbComp.eval ((anonCredForgeLoop pair g₁ sk a B r' (attr :: log)
                (some (st', ((sk.skX : F) + u * sk.skY) • (hIss attr).elem.val))).run fun x =>
                  pure (spliceFs a H₀ hIss hPad hFs x)) := by
      rw [anonCredForgeLoop, run_bind,
        run_of_isQueryBounded_zero _ (fun x => pure (Hconst x)) (hB _), ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      cases resp with
      | forge attr ctx pf =>
        by_cases hmem : attr ∈ log
        · simp [hmem]
        · simp [hmem, spliceFs, (Prod.mk_right_injective a).extend_apply, splitSliceEquiv]
      | issue attr u st' =>
        cases r with
        | zero => simp
        | succ r' => simp [spliceFs, (Prod.mk_right_injective a).extend_apply, splitSliceEquiv]
    simp_rw [hstep]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun resp _ => ?_
    cases resp with
    | forge attr ctx pf =>
      by_cases hmem : attr ∈ log
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        rw [uniformOracle, Probability.PMF.bind_uniformOfFintype_pi_eval (pf.commitOf attr ctx)
          (fun c => PMF.pure (anonCredVerifyCheck pair g₁ (sk.pkOf g₁) (hIss attr).elem.val c pf))]
        simpa only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] using
          apply_true_le_card_inv_of_succProb
            (prob_anonCredVerifyCheck_uniform_le pair g₁ (sk.pkOf g₁) (hIss attr).elem.val pf)
    | issue attr u st' =>
      cases r with
      | zero => simp
      | succ r' =>
        exact eval_forgeLoop_zero_ro_le pair g₁ sk a H₀ hIss hPad hB r' (attr :: log)
          (some (st', ((sk.skX : F) + u * sk.skY) • (hIss attr).elem.val))

/-- **Single-Salt Uniform-Slice Zero-RO-Query Bound.** For any fixed base oracle `H₀` and salt `a`,
resampling the `a`-slice uniformly yields forging probability at most `1 / |F|` for every
zero-RO-query adaptive `q`-issuance forger `B`. -/
public theorem prob_uniformSlice_anonCredForge_le [DecidableEq F] [Nontrivial G₀]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (a : Salt) (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    {B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (ProbComp.eval (do
        let s ← $ᵗ (AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
        let sk ← $ᵗ (IssuerSK F)
        (anonCredForgeLoop pair g₁ sk a B q [] none).run fun x =>
          pure (Function.extend (fun q => (a, q)) s H₀ x))) : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by
  have hall : ((uniformOracle (AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F)).bind fun s =>
      (PMF.uniformOfFintype (IssuerSK F)).bind fun sk =>
        ProbComp.eval ((anonCredForgeLoop pair g₁ sk a B q [] none).run fun x =>
          pure (Function.extend (fun q => (a, q)) s H₀ x))) true ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv splitSliceEquiv.symm,
      PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    refine Probability.PMF.bind_apply_le_on_support _ fun ⟨hIss, hPad⟩ _ => ?_
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun sk _ => ?_
    simpa only [spliceFs, uniformOracle] using
      eval_forgeLoop_zero_ro_le pair g₁ sk a H₀ hIss hPad hB q [] none
  rw [Game.coe_succProbability, one_div]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  exact (ENNReal.toReal_mono (by simp) hall).trans_eq
    (by rw [ENNReal.toReal_inv, ENNReal.toReal_natCast])

end ZeroSlice

/-- Commuting the independent salt and issuer-key draws in `bfromGame O (anonCredForgeExp ...)`. -/
public theorem bfrom_anonCredForge_eq_swap {F G₀ G₁ Gₜ Salt Attr Ctx State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    bfromGame O (anonCredForgeExp pair g₁ q) B =
      evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let sk ← ProbOracleComp.sample ($ᵗ (IssuerSK F))
        anonCredForgeLoop pair g₁ sk a B q [] none) := by
  simp only [bfromGame, evalAgainstOracle, anonCredForgeExp, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  exact congrArg (PMF.bind O.toPMF) (funext fun _ => PMF.bind_comm _ _ _)

/-- **Unconditional Zero-RO-Query `BF-ROM` Unforgeability Bound.** Against any `P`-bit-fixing
oracle `O`, every adaptive `q`-issuance-query forger `B` making zero random-oracle queries per
round wins `anonCredForgeExp` with probability at most `P / |Salt| + 1 / |F|`, with no
computational hardness assumption. Valid for all `P`, `q`, and `|Salt|`. -/
public theorem bfrom_anonCredForge_zero_le
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {P q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
    {B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (anonCredForgeExp pair g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ) := by
  let prog (a : Salt) :
      ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F) Bool := do
    let sk ← ProbOracleComp.sample ($ᵗ (IssuerSK F))
    anonCredForgeLoop pair g₁ sk a B q [] none
  have hdiff := (le_abs_self _).trans (abs_evalAgainstOracle_sub_resampleSaltSlice_le O prog)
  rw [← bfrom_anonCredForge_eq_swap pair g₁ q O B] at hdiff
  have hres_le : (Game.succProbability (evalAgainstOracle O.toPMF (resampleSaltSlice prog)) : ℝ) ≤
      1 / (Fintype.card F : ℝ) := by
    have hall : evalAgainstOracle O.toPMF (resampleSaltSlice prog) true ≤
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
      simp only [evalAgainstOracle, resampleSaltSlice, prog, run_bind, run_sample,
        run_simulate_saltSlice, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact Probability.PMF.bind_apply_le_on_support _ fun H₀ _ =>
        Probability.PMF.bind_apply_le_on_support _ fun a _ => by
          simpa only [ProbComp.eval_bind, ProbComp.eval_uniform] using
            apply_true_le_card_inv_of_succProb
              (prob_uniformSlice_anonCredForge_le pair g₁ q a H₀ hB)
    rw [Game.coe_succProbability, one_div]
    refine (ENNReal.toReal_mono (by simp) hall).trans_eq ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  linarith

end ZeroQuery

end Cslib.Crypto.AIROM.SaltedAnonCred
