/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CircularCorrelationRobust
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete distinguishing attacks on circular correlation robustness

Formalizes explicit finite-domain and word-level distinguishing attacks against circular correlation
robustness (`Cslib.Crypto.Garbling.CCR` and `Cslib.Crypto.CircularCorrelationRobust`):

## Scope

* Original concrete attack constructions and advantage/sharpness characterizations on finite
  `Garbling.CCR` instances and word-level `CircularCorrelationRobust` families.
* Contains no concrete runtime- or machine-size-bounded computational security transfer theorems.
* At level `k = 0`, `twoQuerySepXorDistinguisher` returns `pure false` so it stays `IsTweakUnique`
  for all `k : ℕ`, while at every `k ≥ 1` it makes two tweak-unique queries to distinguish
  `xorWordHash` with exact advantage `1 / 2`.

## Main definitions

* `Cslib.Crypto.Garbling.CCR.smallKeyAttack`: 1-query tweak-unique distinguisher against any hash
  evaluated with a key space `Key`.
* `Cslib.Crypto.Garbling.CCR.sepAttack`: 2-query tweak-unique distinguisher against any separable
  hash `fun x t => f x + g t` using two distinct tweaks `t₀ ≠ t₁`.
* `Cslib.Crypto.Garbling.CCR.repeatTweakAttack`: 2-query non-tweak-unique distinguisher querying
  `(x₀, t₀, false)` and `(x₀, t₀, true)` against any hash `H`.
* `Cslib.Crypto.xorWordHash`: polynomial-time word hash `List.zipWith xor label (tweak ++ [false,
  false])`.
* `Cslib.Crypto.twoQuerySepXorDistinguisher`: uniform strict oracle-PPT 2-query distinguisher
  (returning `pure false` at `k = 0` and tweak-unique for all `k : ℕ`) breaking XOR-separable
  word hashes at every level `k ≥ 1`.

## Main results

* `Cslib.Crypto.Garbling.CCR.isQueryBounded_smallKeyAttack`,
  `Cslib.Crypto.Garbling.CCR.isTweakUnique_smallKeyAttack`,
  `Cslib.Crypto.Garbling.CCR.advantage_smallKeyAttack_ge`: concrete `1 - |Key| / |M|` lower
  bound for 1-query tweak-unique attacks on small-key CCR instances.
* `Cslib.Crypto.Garbling.CCR.isQueryBounded_sepAttack`,
  `Cslib.Crypto.Garbling.CCR.isTweakUnique_sepAttack`,
  `Cslib.Crypto.Garbling.CCR.advantage_sepAttack_eq`: exact `1 - 1 / |M|` advantage for 2-query
  tweak-unique attacks on separable hashes `fun x t => f x + g t`.
* `Cslib.Crypto.Garbling.CCR.isQueryBounded_repeatTweakAttack`,
  `Cslib.Crypto.Garbling.CCR.advantage_repeatTweakAttack_eq`: exact advantage `1 / 2` for every
  hash when tweak uniqueness is dropped.
* `Cslib.Crypto.computableInPolyTime_xorWordHash`,
  `Cslib.Crypto.isQueryBounded_twoQuerySepXorDistinguisher`,
  `Cslib.Crypto.isOraclePPT_twoQuerySepXorDistinguisher`,
  `Cslib.Crypto.isTweakUnique_twoQuerySepXorDistinguisher`,
  `Cslib.Crypto.advantage_twoQuerySepXorDistinguisher_eq`,
  `Cslib.Crypto.not_circularCorrelationRobust_xorWordHash`: concrete advantage `1 / 2` and
  asymptotic refutation of `xorWordHash`.

## References

* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015], §4.1, Definition 1.
* [C. Guo, J. Katz, X. Wang, Y. Yu, *Efficient and Secure Multiparty Computation from Fixed-Key
  Block Ciphers*][GuoKatzWangYu2020].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Garbling
open scoped ENNReal NNReal

private def finTwoEquiv (α : Type) : (Fin 2 → α) ≃ α × α where
  toFun v := (v 0, v 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv v := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

private theorem nnreal_one_sub_half : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
  apply NNReal.eq
  rw [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) / 2 ≤ 1)]
  norm_num

private theorem succProbability_uniformOfFintype_pair_bool_xor_eq {α β : Type}
    [Fintype α] [Nonempty α] [Finite β] [Nonempty β] (e : α ≃ β × Bool) (target : Bool) :
    Game.succProbability ((PMF.uniformOfFintype (Fin 2 → α)).map fun v =>
        (xor (e (v 0)).2 (e (v 1)).2 == target)) = (1 : ℝ≥0) / 2 := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let eqv2 : (Fin 2 → α) ≃ (β × Bool) × (β × Bool) :=
    (finTwoEquiv α).trans (Equiv.prodCongr e e)
  have hprob : ((PMF.uniformOfFintype (Fin 2 → α)).map fun v =>
      (xor (e (v 0)).2 (e (v 1)).2 == target)) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Probability.PMF.uniformOfFintype_map_equiv eqv2.symm, PMF.map_comp,
      ← Probability.PMF.uniformOfFintype_prod, PMF.map, Function.comp_def, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    refine Probability.PMF.bind_apply_of_forall _ fun p₁ => ?_
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    refine Probability.PMF.bind_apply_of_forall _ fun x₂ => ?_
    have hxor : ∀ b₂ : Bool,
        (xor (e (eqv2.symm (p₁, (x₂, b₂)) 0)).2 (e (eqv2.symm (p₁, (x₂, b₂)) 1)).2 == target) =
          decide (xor p₁.2 target = b₂) := fun b₂ => by
      simp only [eqv2, finTwoEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply,
        ↓reduceIte, Fin.isValue, Fin.reduceEq]
      cases p₁.2 <;> cases b₂ <;> cases target <;> decide
    simp_rw [Function.comp_def, hxor]
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using
      Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (xor p₁.2 target)
  rw [Game.succProbability, hprob, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  norm_num

namespace Garbling.CCR

/-- 1-query tweak-unique distinguisher against small-key CCR instances: queries `(x₀, t₀, false)`
and checks whether the answer lies in `{H (x₀ + δ k) t₀ | k : Key}`. -/
noncomputable def smallKeyAttack {Key L T M : Type} [Add L] [Fintype Key] [DecidableEq M]
    (H : L → T → M) (δ : Key → L) (x₀ : L) (t₀ : T) : Adversary L T M :=
  show ProbOracleComp (fun _ : Query L T => M) Bool from do
    let ans ← ProbOracleComp.query (spec := fun _ : Query L T => M) ⟨x₀, t₀, false⟩
    return decide (ans ∈ Finset.image (fun k => H (x₀ + δ k) t₀) Finset.univ)

theorem isQueryBounded_smallKeyAttack {Key L T M : Type} [Add L] [Fintype Key] [DecidableEq M]
    (H : L → T → M) (δ : Key → L) (x₀ : L) (t₀ : T) :
    (smallKeyAttack H δ x₀ t₀).IsQueryBounded 1 := by
  unfold smallKeyAttack
  exact OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.query _)
    fun _ _ => OracleComp.IsCostBounded.pure _ 0

theorem isTweakUnique_smallKeyAttack {Key L T M : Type} [Add L] [Fintype Key] [DecidableEq T]
    [DecidableEq M] (H : L → T → M) (δ : Key → L) (x₀ : L) (t₀ : T) :
    IsTweakUnique (smallKeyAttack H δ x₀ t₀) := fun t => by
  unfold smallKeyAttack
  refine (OracleComp.IsCostBounded.bind_on_support
    (ProbOracleComp.isCostBounded_query (spec := fun _ : Query L T => M) _ ⟨x₀, t₀, false⟩)
    (m := 0) fun _ _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  by_cases ht : t₀ = t <;> simp [ht]

/-- **Small-key concrete CCR lower bound**: `smallKeyAttack` achieves advantage at least
`1 - |Key| / |M|` using 1 tweak-unique query. -/
theorem advantage_smallKeyAttack_ge {Key L T M : Type} [AddCommGroup L] [AddCommGroup M]
    [Fintype Key] [Nonempty Key] [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
    [Fintype M] [Nonempty M] [DecidableEq M]
    (H : L → T → M) (δ : Key → L) (δ' : Key → M) (x₀ : L) (t₀ : T) :
    1 - (Fintype.card Key : ℝ≥0) / (Fintype.card M : ℝ≥0) ≤
      advantage H δ δ' (smallKeyAttack H δ x₀ t₀) := by
  classical
  let S : Finset M := Finset.image (fun k => H (x₀ + δ k) t₀) Finset.univ
  have hreal : ProbComp.eval (PRF.realExperiment (keyed H δ δ') (smallKeyAttack H δ x₀ t₀)) =
      PMF.pure true := by
    have hp : ∀ k : Key, decide (keyed H δ δ' k ⟨x₀, t₀, false⟩ ∈
        Finset.image (fun k => H (x₀ + δ k) t₀) Finset.univ) = true := fun k => by
      simp only [keyed, oracle_apply, bitOffset_false, add_zero, Finset.mem_image,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨k, rfl⟩
    simp only [PRF.realExperiment, smallKeyAttack, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    simp_rw [hp, PMF.bind_const]
  have hideal : ProbComp.eval (PRF.idealExperiment (smallKeyAttack H δ x₀ t₀)) =
      (PMF.uniformOfFintype M).map fun ans => decide (ans ∈ S) := by
    let e : Fin 1 ↪ Query L T := ⟨fun _ => ⟨x₀, t₀, false⟩, fun i j _ => Subsingleton.elim i j⟩
    have hmap : (PMF.uniformOfFintype (Query L T → M)).map
        (fun f => decide (f ⟨x₀, t₀, false⟩ ∈ S)) =
        (PMF.uniformOfFintype M).map fun ans => decide (ans ∈ S) := by
      rw [show (fun f : Query L T → M => decide (f ⟨x₀, t₀, false⟩ ∈ S)) =
          ((fun ans : M => decide (ans ∈ S)) ∘ ⇑(Equiv.funUnique (Fin 1) M)) ∘
            (fun f i => f (e i)) from rfl,
        ← PMF.map_comp, Probability.PMF.uniformOfFintype_pi_map_comp_embedding, ← PMF.map_comp,
        Probability.PMF.uniformOfFintype_map_equiv]
    rw [PRF.idealExperiment, smallKeyAttack]
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    exact hmap
  have hid_le : Game.succProbability
      (ProbComp.eval (PRF.idealExperiment (smallKeyAttack H δ x₀ t₀))) ≤
      (Fintype.card Key : ℝ≥0) / (Fintype.card M : ℝ≥0) := by
    have hprob : ((PMF.uniformOfFintype M).map fun ans => decide (ans ∈ S)) true =
        ((Finset.univ.filter (· ∈ (S : Set M))).card : ℝ≥0∞) * (Fintype.card M : ℝ≥0∞)⁻¹ := by
      rw [PMF.map, Function.comp_def, Probability.PMF.bind_pure_decide_apply_true,
        Probability.PMF.toOuterMeasure_uniformOfFintype]
      simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    rw [Game.succProbability, hideal, hprob, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ≥0)).mpr ?_) zero_le
    have hfilt : Finset.univ.filter (· ∈ (S : Set M)) = S := by
      ext a
      simp
    rw [hfilt]
    exact (Finset.card_image_le (f := fun k => H (x₀ + δ k) t₀) (s := Finset.univ)).trans_eq
      Finset.card_univ
  rw [advantage, PRF.advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hid_le 1

/-- 2-query tweak-unique distinguisher against any separable hash `H x t = f x + g t`: queries
`(x₀, t₀, false)` and `(x₀, t₁, false)` on distinct tweaks `t₀ ≠ t₁` and checks
`a₀ - a₁ = g t₀ - g t₁`. -/
noncomputable def sepAttack {L T M : Type} [Sub M] [DecidableEq M]
    (g : T → M) (x₀ : L) (t₀ t₁ : T) : Adversary L T M :=
  show ProbOracleComp (fun _ : Query L T => M) Bool from do
    let a₀ ← ProbOracleComp.query (spec := fun _ : Query L T => M) ⟨x₀, t₀, false⟩
    let a₁ ← ProbOracleComp.query (spec := fun _ : Query L T => M) ⟨x₀, t₁, false⟩
    return decide (a₀ - a₁ = g t₀ - g t₁)

theorem isQueryBounded_sepAttack {L T M : Type} [Sub M] [DecidableEq M]
    (g : T → M) (x₀ : L) (t₀ t₁ : T) :
    (sepAttack g x₀ t₀ t₁).IsQueryBounded 2 := by
  unfold sepAttack
  exact OracleComp.IsCostBounded.bind_on_support
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Query L T => M) ⟨x₀, t₀, false⟩)
    (m := 1) fun _ _ => OracleComp.IsCostBounded.bind_on_support
      (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Query L T => M) ⟨x₀, t₁, false⟩)
      (m := 0) fun _ _ => OracleComp.IsCostBounded.pure _ 0

theorem isTweakUnique_sepAttack {L T M : Type} [Sub M] [DecidableEq T] [DecidableEq M]
    (g : T → M) (x₀ : L) {t₀ t₁ : T} (hne : t₀ ≠ t₁) :
    IsTweakUnique (sepAttack g x₀ t₀ t₁) := fun t => by
  unfold sepAttack
  let c : Query L T → ℕ := fun q => if q.tweak = t then 1 else 0
  refine (OracleComp.IsCostBounded.bind_on_support
    (ProbOracleComp.isCostBounded_query (spec := fun _ : Query L T => M) c ⟨x₀, t₀, false⟩)
    (m := c ⟨x₀, t₁, false⟩) fun _ _ => OracleComp.IsCostBounded.bind_on_support
      (ProbOracleComp.isCostBounded_query (spec := fun _ : Query L T => M) c ⟨x₀, t₁, false⟩)
      (m := 0) fun _ _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  by_cases h0 : t₀ = t <;> by_cases h1 : t₁ = t
  · exact False.elim (hne (h0.trans h1.symm))
  · simp [c, h0, h1]
  · simp [c, h0, h1]
  · simp [c, h0, h1]

/-- **Separable-hash concrete CCR advantage**: for any `H x t = f x + g t` and any distinct tweaks
`t₀ ≠ t₁`, the 2-query tweak-unique `sepAttack` achieves exact advantage `1 - 1 / |M|`. -/
theorem advantage_sepAttack_eq {Key L T M : Type} [AddCommGroup L] [AddCommGroup M]
    [Fintype Key] [Nonempty Key] [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
    [Fintype M] [Nonempty M] [DecidableEq M]
    (f : L → M) (g : T → M) (δ : Key → L) (δ' : Key → M) (x₀ : L) {t₀ t₁ : T}
    (hne : t₀ ≠ t₁) :
    advantage (fun x t => f x + g t) δ δ' (sepAttack g x₀ t₀ t₁) =
      1 - (1 : ℝ≥0) / (Fintype.card M : ℝ≥0) := by
  classical
  have hreal : ProbComp.eval (PRF.realExperiment (keyed (fun x t => f x + g t) δ δ')
      (sepAttack g x₀ t₀ t₁)) = PMF.pure true := by
    have hp : ∀ k : Key, decide
        (keyed (fun x t => f x + g t) δ δ' k ⟨x₀, t₀, false⟩ -
          keyed (fun x t => f x + g t) δ δ' k ⟨x₀, t₁, false⟩ = g t₀ - g t₁) = true := fun k => by
      simp only [keyed, oracle_apply, bitOffset_false, add_zero, decide_eq_true_eq]
      abel
    simp only [PRF.realExperiment, sepAttack, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
    simp_rw [hp, PMF.bind_const]
  let e : Fin 2 ↪ Query L T :=
    ⟨fun i => if i = 0 then ⟨x₀, t₀, false⟩ else ⟨x₀, t₁, false⟩, fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hne (congrArg Query.tweak hij))
      · exact False.elim (hne (congrArg Query.tweak hij).symm)
      · rfl⟩
  have hideal : Game.succProbability (ProbComp.eval (PRF.idealExperiment (sepAttack g x₀ t₀ t₁))) =
      (1 : ℝ≥0) / (Fintype.card M : ℝ≥0) := by
    have h0 : e 0 = ⟨x₀, t₀, false⟩ := rfl
    have h1 : e 1 = ⟨x₀, t₁, false⟩ := rfl
    have hprob : ((PMF.uniformOfFintype (Fin 2 → M)).map
        fun v => decide (v 0 - v 1 = g t₀ - g t₁)) true = (Fintype.card M : ℝ≥0∞)⁻¹ := by
      rw [← Probability.PMF.uniformOfFintype_map_equiv (finTwoEquiv M).symm,
        PMF.map_comp, ← Probability.PMF.uniformOfFintype_prod, PMF.map, Function.comp_def,
        PMF.bind_bind]
      have hcomm (b : M) : ((PMF.uniformOfFintype M).bind fun a : M =>
          PMF.pure (decide (a - b = g t₀ - g t₁))) true = (Fintype.card M : ℝ≥0∞)⁻¹ := by
        simpa only [sub_eq_iff_eq_add, eq_comm] using
          Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (g t₀ - g t₁ + b)
      simp only [Function.comp_def, finTwoEquiv, Equiv.coe_fn_symm_mk, Fin.isValue, ↓reduceIte,
        Fin.reduceEq]
      simp_rw [PMF.bind_map]
      rw [PMF.bind_comm]
      exact Probability.PMF.bind_apply_of_forall _ hcomm
    have heval : ProbComp.eval (PRF.idealExperiment (sepAttack g x₀ t₀ t₁)) =
        (PMF.uniformOfFintype (Fin 2 → M)).map fun v => decide (v 0 - v 1 = g t₀ - g t₁) := by
      rw [← Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := M) e, PMF.map_comp]
      simp only [PRF.idealExperiment, sepAttack, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, Function.comp_def, h0, h1]
      rfl
    rw [Game.succProbability, heval, hprob, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast,
      one_div]
  rw [advantage, PRF.advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    hideal]

/-- 2-query non-tweak-unique distinguisher querying `(x₀, t₀, false)` and `(x₀, t₀, true)` and
testing whether the colour bit of `ans₁ - ans₀` is `true` (`oracle_true_sub_oracle_false`). -/
noncomputable def repeatTweakAttack {L T K : Type} (x₀ : L) (t₀ : T) :
    Adversary L T (K × Bool) :=
  show ProbOracleComp (fun _ : Query L T => K × Bool) Bool from do
    let a₀ ← ProbOracleComp.query (spec := fun _ : Query L T => K × Bool) ⟨x₀, t₀, false⟩
    let a₁ ← ProbOracleComp.query (spec := fun _ : Query L T => K × Bool) ⟨x₀, t₀, true⟩
    return (xor a₀.2 a₁.2)

theorem isQueryBounded_repeatTweakAttack {L T K : Type} (x₀ : L) (t₀ : T) :
    (repeatTweakAttack (K := K) x₀ t₀).IsQueryBounded 2 := by
  unfold repeatTweakAttack
  exact OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.query _) (m := 1)
    fun _ _ => OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.query _)
      (m := 0) fun _ _ => OracleComp.IsCostBounded.pure _ 0

/-- **Necessity of tweak uniqueness**: for every hash `H` with output offset `(δ' k).2 = true`,
dropping `IsTweakUnique` enables a 2-query attack (`repeatTweakAttack`) with exact advantage
`1 / 2`. -/
theorem advantage_repeatTweakAttack_eq {Key L T K : Type} [AddCommGroup L] [AddCommGroup K]
    [Fintype Key] [Nonempty Key] [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
    [Fintype K] [Nonempty K] (H : L → T → K × Bool) (δ : Key → L) (δ' : Key → K × Bool)
    (hcol : ∀ k, (δ' k).2 = true) (x₀ : L) (t₀ : T) :
    advantage H δ δ' (repeatTweakAttack x₀ t₀) = (1 : ℝ≥0) / 2 := by
  classical
  have hreal : ProbComp.eval (PRF.realExperiment (keyed H δ δ')
      (repeatTweakAttack (K := K) x₀ t₀)) = PMF.pure true := by
    have hsub_bool : ∀ a b : Bool, a - b = xor a b := by decide
    have hp : ∀ k : Key, xor (keyed H δ δ' k ⟨x₀, t₀, false⟩).2
        (keyed H δ δ' k ⟨x₀, t₀, true⟩).2 = true := fun k => by
      have hsub := congrArg Prod.snd (oracle_true_sub_oracle_false H (δ k) (δ' k) x₀ t₀)
      simp only [keyed] at hsub ⊢
      rw [Prod.snd_sub, hsub_bool, hcol k] at hsub
      cases h1 : (oracle H (δ k) (δ' k) ⟨x₀, t₀, true⟩).2 <;>
        cases h0 : (oracle H (δ k) (δ' k) ⟨x₀, t₀, false⟩).2 <;> simp_all
    simp only [PRF.realExperiment, repeatTweakAttack, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    simp_rw [hp, PMF.bind_const]
  let e : Fin 2 ↪ Query L T :=
    ⟨fun i => if i = 0 then ⟨x₀, t₀, false⟩ else ⟨x₀, t₀, true⟩, fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have hideal : Game.succProbability (ProbComp.eval
      (PRF.idealExperiment (repeatTweakAttack (K := K) x₀ t₀))) = (1 : ℝ≥0) / 2 := by
    have h0 : e 0 = ⟨x₀, t₀, false⟩ := rfl
    have h1 : e 1 = ⟨x₀, t₀, true⟩ := rfl
    have heval : ProbComp.eval (PRF.idealExperiment (repeatTweakAttack (K := K) x₀ t₀)) =
        (PMF.uniformOfFintype (Fin 2 → K × Bool)).map fun v =>
          (xor (v 0).2 (v 1).2 == true) := by
      rw [← Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := K × Bool) e, PMF.map_comp]
      simp only [PRF.idealExperiment, repeatTweakAttack, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, Function.comp_def, h0, h1, beq_true]
      rfl
    rw [heval]
    exact succProbability_uniformOfFintype_pair_bool_xor_eq (Equiv.refl (K × Bool)) true
  rw [advantage, PRF.advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    hideal]
  exact nnreal_one_sub_half

end Garbling.CCR

/-- Separable polynomial-time word hash `xorWordHash label tweak = label ⊕ (tweak ++ [false,
false])`: fast to compute in polynomial time, yet linearly separable in label and tweak. -/
@[expose] def xorWordHash (label tweak : List Bool) : List Bool :=
  List.zipWith xor label (tweak ++ [false, false])

theorem computableInPolyTime_xorWordHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorWordHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold xorWordHash
  polytime

/-- Uniform strict oracle-PPT 2-query distinguisher: returns `pure false` at `k = 0`, and at
`k ≥ 1` queries `((0, false), 0, false)` and `((0, false), t₁, false)` where
`t₁ i = decide (i.val = 0)` (distinct tweaks), comparing bit `0` of each reply against
`expectedDiff k`. -/
noncomputable def twoQuerySepXorDistinguisher (expectedDiff : ℕ → Bool) : OracleDistinguisher :=
  fun k _ =>
    if k = 0 then pure false
    else do
      let r₀ ← List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), List.replicate (2 * k + 3) false)
      let r₁ ← List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), List.replicate (k + 2) false ++ [true] ++ List.replicate k false)
      return (xor (r₀.headD false) (r₁.headD false) == expectedDiff k)

theorem isQueryBounded_twoQuerySepXorDistinguisher (expectedDiff : ℕ → Bool) (k : ℕ) :
    (twoQuerySepXorDistinguisher expectedDiff k []).IsQueryBounded 2 := by
  unfold twoQuerySepXorDistinguisher
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]
    exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  · simp only [hk0, ↓reduceIte]
    refine OracleComp.IsCostBounded.bind_on_support ?_ (n := 1) (m := 1) fun _ _ =>
      OracleComp.IsCostBounded.bind_on_support ?_ (n := 1) (m := 0) fun _ _ =>
        OracleComp.IsCostBounded.pure _ 0
    · simpa only [OracleComp.isCostBounded_map_iff] using
        ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), List.replicate (2 * k + 3) false)
    · simpa only [OracleComp.isCostBounded_map_iff] using
        ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), List.replicate (k + 2) false ++ [true] ++ List.replicate k false)

theorem isOraclePPT_twoQuerySepXorDistinguisher {expectedDiff : ℕ → Bool}
    (hexp : ComputableInPolyTime expectedDiff encUnary encBool) :
    IsOraclePPT encBool (twoQuerySepXorDistinguisher expectedDiff) := by
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.1 = 0))
      (encProd encUnary encBits) encBool := by polytime
  have hyes : IsOraclePPTOn (encProd encUnary encBits) encBool (fun _ => pure false) :=
    (ComputableInPolyTime.const (α := ℕ × List Bool) false).isOraclePPTOn (Operation := Unit)
  have hreq₀ : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate (2 * p.1 + 3) false)
      (encProd encUnary encBits) encBits := by polytime
  have hreq₁ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        List.replicate (p.1.1 + 2) false ++ [true] ++ List.replicate p.1.1 false)
      (encProd (encProd encUnary encBits) encBits) encBits := by polytime
  have hq₀ := IsOraclePPTOn.query_take (Operation := Unit) () hreq₀ (ComputableInPolyTime.const 1)
  have hq₁ := IsOraclePPTOn.query_take (Operation := Unit) () hreq₁ (ComputableInPolyTime.const 1)
  have hout : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        xor (p.1.2.headD false) (p.2.headD false) == expectedDiff p.1.1.1)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool := by
    have he : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => expectedDiff p.1.1.1)
        (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool :=
      hexp.comp (by polytime)
    polytime
  have hno : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBool
      (fun p : ℕ × List Bool => do
        let r₀ ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), List.replicate (2 * p.1 + 3) false)
        let r₁ ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), List.replicate (p.1 + 2) false ++ [true] ++ List.replicate p.1 false)
        return (xor (r₀.headD false) (r₁.headD false) == expectedDiff p.1)) :=
    hq₀.bind_with (hq₁.bind_with hout.isOraclePPTOn)
  refine (IsOraclePPTOn.cond hcond hyes hno).congr fun p _ _ _ => ?_
  by_cases hk0 : p.1 = 0
  · simp only [twoQuerySepXorDistinguisher, hk0, decide_true, ↓reduceIte]
  · simp only [twoQuerySepXorDistinguisher, hk0, decide_false, Bool.false_eq_true, ↓reduceIte]

private def ccrZeroQuery (k : ℕ) : CCR.Query (BitString (k + 1) × Bool) (BitString k) :=
  ⟨(0, false), 0, false⟩

private def ccrTweakBitZeroQuery (k : ℕ) :
    CCR.Query (BitString (k + 1) × Bool) (BitString k) :=
  ⟨(0, false), fun i => decide (i.val = 0), false⟩

private theorem encodeQuery_ccrZeroQuery (k : ℕ) :
    (CCR.codec k).encodeQuery (ccrZeroQuery k) = ((), List.replicate (2 * k + 3) false) := by
  have hzero (n : ℕ) : List.ofFn (0 : BitString n) = List.replicate n false := by
    rw [← List.ofFn_const]
    rfl
  simp only [CCR.codec, ccrZeroQuery, labelBits_apply, hzero, Prod.mk.injEq, true_and]
  rw [show [false] = List.replicate 1 false from rfl]
  simp only [← List.replicate_add]
  congr 1
  omega

private theorem encodeQuery_ccrTweakBitZeroQuery {k : ℕ} (hk : 1 ≤ k) :
    (CCR.codec k).encodeQuery (ccrTweakBitZeroQuery k) =
      ((), List.replicate (k + 2) false ++ [true] ++ List.replicate k false) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hzero (n : ℕ) : List.ofFn (0 : BitString n) = List.replicate n false := by
    rw [← List.ofFn_const]
    rfl
  have hvec : List.ofFn (fun i : Fin (m + 1) => decide (i.val = 0)) =
      [true] ++ List.replicate m false := by
    rw [List.ofFn_succ]
    simp [← List.ofFn_const]
  simp only [CCR.codec, ccrTweakBitZeroQuery, labelBits_apply, hzero, hvec, Prod.mk.injEq,
    true_and]
  have hl1 : List.replicate (m + 1 + 1) false ++ [false] = List.replicate (m + 1 + 2) false := by
    rw [show [false] = List.replicate 1 false from rfl, ← List.replicate_add]
  have hr1 : List.replicate m false ++ [false] = List.replicate (m + 1) false := by
    rw [show [false] = List.replicate 1 false from rfl, ← List.replicate_add]
  rw [hl1, List.append_assoc, hr1]
  simp only [List.append_assoc, List.singleton_append]

private theorem ccrZeroQuery_tweak_ne {k : ℕ} (hk : 1 ≤ k) :
    (ccrZeroQuery k).tweak ≠ (ccrTweakBitZeroQuery k).tweak := fun h => by
  have := congrFun h ⟨0, hk⟩
  simp [ccrZeroQuery, ccrTweakBitZeroQuery] at this

/-- `twoQuerySepXorDistinguisher` asks `0` queries at `k = 0` and two distinct tweaks at every
level `k ≥ 1`, so it is unconditionally `CCR.IsTweakUnique` for all `k : ℕ`. -/
theorem isTweakUnique_twoQuerySepXorDistinguisher (expectedDiff : ℕ → Bool) (k : ℕ) :
    CCR.IsTweakUnique ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k [])) := by
  intro t
  by_cases hk0 : k = 0
  · subst hk0
    simpa only [twoQuerySepXorDistinguisher, ↓reduceIte, OracleCodec.adapt_pure] using
      (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    let req₀ := List.replicate (2 * k + 3) false
    let req₁ := List.replicate (k + 2) false ++ [true] ++ List.replicate k false
    have hd₀ : (CCR.codec k).decodeQuery ((), req₀) = some (ccrZeroQuery k) := by
      rw [← encodeQuery_ccrZeroQuery k]
      exact (CCR.codec k).decodeQuery_encodeQuery _
    have hd₁ : (CCR.codec k).decodeQuery ((), req₁) = some (ccrTweakBitZeroQuery k) := by
      rw [← encodeQuery_ccrTweakBitZeroQuery hk]
      exact (CCR.codec k).decodeQuery_encodeQuery _
    let wordCost : Unit × List Bool → ℕ := fun p =>
      match (CCR.codec k).decodeQuery p with
      | some q => if q.tweak = t then 1 else 0
      | none => 0
    refine (CCR.codec k).isCostBounded_adapt (wordCost := wordCost) (fun q => ?_) ?_
    · simp only [wordCost, (CCR.codec k).decodeQuery_encodeQuery]
      exact le_rfl
    · have hsum : wordCost ((), req₀) + wordCost ((), req₁) ≤ 1 := by
        simp only [wordCost, hd₀, hd₁]
        by_cases a0 : (ccrZeroQuery k).tweak = t <;>
          by_cases a1 : (ccrTweakBitZeroQuery k).tweak = t
        · exact False.elim (ccrZeroQuery_tweak_ne hk (a0.trans a1.symm))
        · simp [a0, a1]
        · simp [a0, a1]
        · simp [a0, a1]
      simp only [twoQuerySepXorDistinguisher, hk0, ↓reduceIte]
      refine (OracleComp.IsCostBounded.bind_on_support
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.isCostBounded_query wordCost ((), req₀)))
        (m := wordCost ((), req₁)) fun _ _ =>
          OracleComp.IsCostBounded.bind_on_support
            ((OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.isCostBounded_query wordCost ((), req₁)))
            (m := 0) fun _ _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
      simpa only [Nat.add_zero] using hsum

private theorem headD_encodeReply_ccr {k : ℕ}
    (q : CCR.Query (BitString (k + 1) × Bool) (BitString k))
    (label : BitString (k + 1) × Bool) :
    (List.take 1 ((CCR.codec k).encodeReply q label)).headD false = label.1 0 := by
  rcases label with ⟨key, colour⟩
  simp [CCR.codec, labelCodec, List.ofFn_succ]

/-- **Separable XOR word-hash concrete lower bound**: at every level `k ≥ 1` where
`(CCR.atLevel hash k y 0).1 0 ^^ (CCR.atLevel hash k y t₁).1 0 = expectedDiff k` for every label
`y`, `twoQuerySepXorDistinguisher expectedDiff` achieves exact advantage `1 / 2`. -/
theorem advantage_twoQuerySepXorDistinguisher_eq {hash : List Bool → List Bool → List Bool}
    {expectedDiff : ℕ → Bool} {k : ℕ} (hk : 1 ≤ k)
    (hdiff : ∀ y : BitString (k + 1) × Bool,
      xor ((CCR.atLevel hash k y (0 : BitString k)).1 0)
          ((CCR.atLevel hash k y fun i : Fin k => decide (i.val = 0)).1 0) = expectedDiff k) :
    CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k [])) =
      (1 : ℝ≥0) / 2 := by
  classical
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hd₀ : (CCR.codec k).decodeQuery ((), List.replicate (2 * k + 3) false) =
      some (ccrZeroQuery k) := by
    rw [← encodeQuery_ccrZeroQuery k]
    exact (CCR.codec k).decodeQuery_encodeQuery _
  have hd₁ : (CCR.codec k).decodeQuery
      ((), List.replicate (k + 2) false ++ [true] ++ List.replicate k false) =
      some (ccrTweakBitZeroQuery k) := by
    rw [← encodeQuery_ccrTweakBitZeroQuery hk]
    exact (CCR.codec k).decodeQuery_encodeQuery _
  have hreal : ProbComp.eval (PRF.realExperiment
      (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
      ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k []))) =
      PMF.pure true := by
    simp only [PRF.realExperiment, OracleCodec.run_adapt, twoQuerySepXorDistinguisher, hk0,
      ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
      OracleCodec.wordOracle, hd₀, hd₁, map_pure, pure_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, headD_encodeReply_ccr, CCR.keyed, CCR.oracle_apply,
      ccrZeroQuery, ccrTweakBitZeroQuery, bitOffset_false, add_zero]
    have hp (R : BitString (k + 1)) :
        (xor ((CCR.atLevel hash k ((0, false) + CCR.offset R) 0).1 0)
            ((CCR.atLevel hash k ((0, false) + CCR.offset R)
              fun i : Fin k => decide (i.val = 0)).1 0) ==
          expectedDiff k) = true := by
      simpa only [beq_iff_eq] using hdiff ((0, false) + CCR.offset R)
    simp_rw [hp, PMF.bind_const]
  let e : Fin 2 ↪ CCR.Query (BitString (k + 1) × Bool) (BitString k) :=
    ⟨fun i => if i = 0 then ccrZeroQuery k else ccrTweakBitZeroQuery k, fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (ccrZeroQuery_tweak_ne hk (congrArg CCR.Query.tweak hij))
      · exact False.elim (ccrZeroQuery_tweak_ne hk (congrArg CCR.Query.tweak hij.symm))
      · rfl⟩
  let eqv : (BitString (k + 1) × Bool) ≃ ((Fin k → Bool) × Bool) × Bool :=
    { toFun := fun ⟨key, colour⟩ => ((fun i => key i.succ, colour), key 0)
      invFun := fun ⟨⟨tail, colour⟩, b0⟩ => (Fin.cons b0 tail, colour)
      left_inv := fun ⟨_, _⟩ => Prod.ext (Fin.cons_self_tail _) rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have heval : ProbComp.eval (PRF.idealExperiment
      ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k []))) =
      (PMF.uniformOfFintype (Fin 2 → BitString (k + 1) × Bool)).map fun v =>
        (xor (eqv (v 0)).2 (eqv (v 1)).2 == expectedDiff k) := by
    rw [← Probability.PMF.uniformOfFintype_pi_map_comp_embedding
      (α := BitString (k + 1) × Bool) e, PMF.map_comp]
    simp only [PRF.idealExperiment, OracleCodec.run_adapt, twoQuerySepXorDistinguisher, hk0,
      ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
      OracleCodec.wordOracle, hd₀, hd₁, map_pure, pure_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, Function.comp_def,
      show e 0 = ccrZeroQuery k from rfl, show e 1 = ccrTweakBitZeroQuery k from rfl,
      headD_encodeReply_ccr, eqv]
    rfl
  rw [CCR.advantage, PRF.advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    heval, succProbability_uniformOfFintype_pair_bool_xor_eq eqv (expectedDiff k)]
  exact nnreal_one_sub_half

/-- **Non-vacuity / asymptotic refutation of `xorWordHash`**: `xorWordHash` is computable in
polynomial time, yet `twoQuerySepXorDistinguisher (fun _ => true)` is `IsOraclePPT` and
unconditionally `IsTweakUnique` for all `k : ℕ`, with advantage `1 / 2` at every level `k ≥ 1`,
refuting `CircularCorrelationRobust xorWordHash`. -/
theorem not_circularCorrelationRobust_xorWordHash :
    ¬ CircularCorrelationRobust xorWordHash := by
  intro hccr
  have hneg := hccr.negligible_advantage
    (isOraclePPT_twoQuerySepXorDistinguisher (ComputableInPolyTime.const true))
    (isTweakUnique_twoQuerySepXorDistinguisher (fun _ => true))
  have hhalf : ∀ k, 1 ≤ k →
      CCR.advantage (CCR.atLevel xorWordHash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (twoQuerySepXorDistinguisher (fun _ => true) k [])) =
        (1 : ℝ≥0) / 2 := fun k hk => by
    refine advantage_twoQuerySepXorDistinguisher_eq hk fun ⟨key, colour⟩ => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [CCR.atLevel, xorWordHash, labelOfWord, labelEquiv, labelBits_apply,
      Equiv.coe_fn_mk, Fin.init, Fin.castSucc_zero,
      BitString.ofList, List.getD_eq_getElem?_getD, Fin.val_zero]
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i : Fin (m + 1) => decide (i.val = 0)),
      List.ofFn_succ (f := (0 : BitString (m + 1)))]
    simp only [List.cons_append, List.zipWith_cons_cons, List.getElem?_cons_zero,
      Option.getD_some, Fin.val_zero, decide_true, Pi.zero_apply, Bool.bne_true]
    cases key 0 <;> rfl
  exact not_negligible_of_eventually_ge (by norm_num : ((1 : ℝ≥0) / 2) ≠ 0)
    (Filter.eventually_atTop.mpr ⟨1, fun k hk => (hhalf k hk).symm.le⟩) hneg

end Cslib.Crypto
