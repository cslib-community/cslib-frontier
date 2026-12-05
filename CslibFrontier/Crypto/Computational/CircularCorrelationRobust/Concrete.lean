/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CircularCorrelationRobust
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete circular correlation robustness, key-only transfers, and attacks

Packages concrete resource-indexed security (`Game.IndistinguishableWithin`) for both finite
typed circular correlation robustness (`Garbling.CCR`) and word-level circular correlation
robustness (`CircularCorrelationRobust`), bridges concrete `(WithinTimeAndQueries, ε)` and
query-bounded security back to asymptotic `CircularCorrelationRobust`, transfers concrete security
to key-only hashes with zero loss, and formalizes concrete distinguishing attacks against small-key
hashes, separable (`f x + g t`) / XOR-separable word hashes (`xorWordHash`), and non-tweak-unique
queries.

## Main definitions

* `Cslib.Crypto.Garbling.CCR.TypedWithin`: finite typed CCR adversary budget requiring
  `A.IsQueryBounded q` and `CCR.IsTweakUnique A`.
* `Cslib.Crypto.Garbling.CCR.smallKeyAttack`: 1-query tweak-unique distinguisher against any hash
  evaluated with a key space `Key`.
* `Cslib.Crypto.Garbling.CCR.sepAttack`: 2-query tweak-unique distinguisher against any separable
  hash `fun x t => f x + g t` using two distinct tweaks `t₀ ≠ t₁`.
* `Cslib.Crypto.Garbling.CCR.repeatTweakAttack`: 2-query non-tweak-unique distinguisher querying
  `(x₀, t₀, false)` and `(x₀, t₀, true)` against any hash `H`.
* `Cslib.Crypto.CCRWordRealGame`, `Cslib.Crypto.CCRWordIdealGame`: word-level real and ideal CCR
  games at level `k`.
* `Cslib.Crypto.CCRWithinQueries`, `Cslib.Crypto.CCRWithinTimeAndQueries`: concrete word-level CCR
  budgets combining `IsQueryBounded` / `WithinTimeAndQueries` with `CCR.IsTweakUnique`.
* `Cslib.Crypto.xorWordHash`: polynomial-time word hash `List.zipWith xor label (tweak ++ [false,
  false])`.
* `Cslib.Crypto.twoQuerySepXorDistinguisher`: uniform strict oracle-PPT 2-query tweak-unique
  distinguisher (at every level `k ≥ 1`) breaking XOR-separable and tweak-oblivious word hashes.

## Main results

* `Cslib.Crypto.Garbling.CCR.indistinguishableWithin_keyOnly`: zero-loss `q ↦ q` concrete
  transfer from full-label CCR to key-only CCR (`fun x t => H (x, false) t`).
* `Cslib.Crypto.Garbling.CCR.advantage_smallKeyAttack_ge`: concrete advantage lower bound
  `1 - |Key| / |M|` for 1-query tweak-unique attacks on small-key CCR instances.
* `Cslib.Crypto.Garbling.CCR.advantage_sepAttack_ge`: concrete advantage lower bound
  `1 - 1 / |M|` for 2-query tweak-unique attacks on separable hashes `fun x t => f x + g t`.
* `Cslib.Crypto.Garbling.CCR.advantage_repeatTweakAttack_eq`: exact advantage `1 / 2` for every
  hash when tweak uniqueness is dropped.
* `Cslib.Crypto.circularCorrelationRobust_of_indistinguishableWithin`,
  `Cslib.Crypto.circularCorrelationRobust_of_queryBounded`: concrete-to-asymptotic bridges to
  `CircularCorrelationRobust`.
* `Cslib.Crypto.isOraclePPT_twoQuerySepXorDistinguisher`,
  `Cslib.Crypto.isTweakUnique_twoQuerySepXorDistinguisher`,
  `Cslib.Crypto.advantage_twoQuerySepXorDistinguisher_eq`,
  `Cslib.Crypto.not_circularCorrelationRobust_xorWordHash`: `IsOraclePPT` 2-query tweak-unique
  concrete advantage `1 / 2` and asymptotic refutation of `xorWordHash`.

## References

* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015], §4.1, Definition 1.
* [C. Guo, J. Katz, X. Wang, Y. Yu, *Efficient and Secure Multiparty Computation from Fixed-Key
  Block Ciphers*][GuoKatzWangYu2020].
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Garbling
open scoped BigOperators ENNReal NNReal

private theorem one_sub_le_advantage_of_real_one {gReal gIdeal : Game} {p : ℝ≥0}
    (hreal : gReal = PMF.pure true) (hid : Game.succProbability gIdeal ≤ p) :
    1 - p ≤ Game.advantage gReal gIdeal := by
  have h1 : Game.succProbability gReal = 1 := by simp [Game.succProbability, hreal]
  rw [Game.advantage, NNReal.nndist_eq, h1]
  exact le_max_of_le_left (tsub_le_tsub_left hid 1)

private theorem advantage_of_real_one_ideal_half {gReal gIdeal : Game}
    (hreal : gReal = PMF.pure true) (hid : Game.succProbability gIdeal = (1 : ℝ≥0) / 2) :
    Game.advantage gReal gIdeal = (1 : ℝ≥0) / 2 := by
  have h1 : Game.succProbability gReal = 1 := by simp [Game.succProbability, hreal]
  rw [Game.advantage, NNReal.nndist_eq, h1, hid]
  have hhalf : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) / 2 ≤ 1)]
    norm_num
  have hle : (1 : ℝ≥0) / 2 - 1 = 0 := tsub_eq_zero_of_le (by norm_num)
  rw [hhalf, hle, max_eq_left zero_le]

private theorem succProbability_uniformOfFintype_pair_bool_xor_eq {α β : Type}
    [Fintype α] [Nonempty α] [Finite β] [Nonempty β] (e : α ≃ β × Bool) (target : Bool) :
    Game.succProbability ((PMF.uniformOfFintype (Fin 2 → α)).map fun v =>
        (xor (e (v 0)).2 (e (v 1)).2 == target)) = (1 : ℝ≥0) / 2 := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let S : Finset (Fin 2 → α) :=
    Finset.univ.filter fun v => (xor (e (v 0)).2 (e (v 1)).2 == target) = true
  have hcard : S.card = Fintype.card β ^ 2 * 2 := by
    let bij : (Fin 2 → β) × Bool ≃ S :=
      { toFun := fun ⟨g, b⟩ =>
          ⟨fun i => e.symm (g i, if i = 0 then b else xor b target),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Equiv.apply_symm_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, beq_iff_eq]
              cases b <;> cases target <;> rfl⟩⟩
        invFun := fun ⟨v, _⟩ => (fun i => (e (v i)).1, (e (v 0)).2)
        left_inv := fun ⟨g, b⟩ => by
          ext i <;> simp
        right_inv := fun ⟨v, hv⟩ => Subtype.ext (funext fun i => by
          have heq : xor (e (v 0)).2 (e (v 1)).2 = target := by
            simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] using hv
          fin_cases i
          · simp
          · have hb : (e (v 1)).2 = xor (e (v 0)).2 target := by
              cases h0 : (e (v 0)).2 <;> cases h1 : (e (v 1)).2 <;> cases target <;> simp_all
            dsimp only
            split_ifs with hi
            · exact False.elim (by cases hi)
            · change e.symm ((e (v 1)).1, xor (e (v 0)).2 target) = v 1
              rw [← hb, e.symm_apply_apply]) }
    rw [← Fintype.card_coe S, Fintype.card_congr bij.symm, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hsplit : (∑' v : Fin 2 → α,
      if true = (xor (e (v 0)).2 (e (v 1)).2 == target) then
        (PMF.uniformOfFintype (Fin 2 → α) v)
      else 0) =
      ((Fintype.card β * 2 : ℝ≥0∞) ^ 2)⁻¹ * (Fintype.card β ^ 2 * 2 : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := S) (fun v hv => by simp [S, Finset.mem_filter] at hv; simp [hv])]
    have hones : ∑ v ∈ S,
        (if true = (xor (e (v 0)).2 (e (v 1)).2 == target) then
          (PMF.uniformOfFintype (Fin 2 → α) v) else 0) =
        ∑ _v ∈ S, ((Fintype.card (Fin 2 → α) : ℝ≥0∞))⁻¹ :=
      Finset.sum_congr rfl fun v hv => by
        simp [S, Finset.mem_filter] at hv; simp [hv, PMF.uniformOfFintype_apply]
    rw [hones, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
    push_cast
    rfl
  have hprob : ((PMF.uniformOfFintype (Fin 2 → α)).map fun v =>
      (xor (e (v 0)).2 (e (v 1)).2 == target)) true =
      ((Fintype.card β * 2 : ℝ≥0∞) ^ 2)⁻¹ * (Fintype.card β ^ 2 * 2 : ℝ≥0∞) := by
    rw [PMF.map_apply]
    convert hsplit
  rw [Game.succProbability, hprob]
  have hbne : (Fintype.card β : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_ofNat]
  field_simp [hbne]

namespace Garbling.CCR

/-- Finite typed CCR adversary budget at parameter `k`: `A` makes at most `q` queries and never
repeats a tweak (`IsTweakUnique A`). -/
def TypedWithin {L T M : Type} [DecidableEq T] (_ q : ℕ) (A : Adversary L T M) : Prop :=
  A.IsQueryBounded q ∧ IsTweakUnique A

private theorem isQueryBounded_simulate_keyOnlyHandler {L T M : Type} {q : ℕ}
    {A : Adversary L T M} (h : A.IsQueryBounded q) :
    (ProbOracleComp.simulate (keyOnlyHandler (L := L) (T := T) (M := M)) A).IsQueryBounded q := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind req cont n h ih =>
    rcases req with m | query
    · change (ProbOracleComp.simulate keyOnlyHandler
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).IsQueryBounded (n + 0)
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      simpa only [Nat.zero_add, Nat.add_zero] using
        OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.sample _)
          fun i _ => ih i
    · change (ProbOracleComp.simulate keyOnlyHandler
        (ProbOracleComp.query (spec := fun _ : Query L T => M) query >>= cont)).IsQueryBounded
        (n + 1)
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      have hq : (keyOnlyHandler (L := L) (T := T) (M := M) query).IsQueryBounded 1 :=
        ProbOracleComp.IsQueryBounded.query _
      simpa only [Nat.add_comm 1 n] using
        OracleComp.IsCostBounded.bind_on_support hq fun r _ => ih r

private theorem isTweakUnique_simulate_keyOnlyHandler {L T M : Type} [DecidableEq T]
    {A : Adversary L T M} (h : IsTweakUnique A) :
    IsTweakUnique (ProbOracleComp.simulate (keyOnlyHandler (L := L) (T := T) (M := M)) A) := by
  intro t
  have hgen : ∀ {A' : Adversary L T M} {k : ℕ},
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) fun q : Query L T => if q.tweak = t then 1 else 0) A' k →
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) fun q' : Query (L × Bool) T => if q'.tweak = t then 1 else 0)
        (ProbOracleComp.simulate (keyOnlyHandler (L := L) (T := T) (M := M)) A') k := by
    intro A' k hcost
    induction hcost with
    | pure a n => exact .pure a n
    | liftBind req cont n h ih =>
      rcases req with m | query
      · change OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) fun q' : Query (L × Bool) T => if q'.tweak = t then 1 else 0)
          (ProbOracleComp.simulate keyOnlyHandler
            (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)) (n + 0)
        rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
        simpa only [Nat.zero_add, Nat.add_zero] using
          (ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin m)).bind fun i => ih i
      · change OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) fun q' : Query (L × Bool) T => if q'.tweak = t then 1 else 0)
          (ProbOracleComp.simulate keyOnlyHandler
            (ProbOracleComp.query (spec := fun _ : Query L T => M) query >>= cont))
          (n + if query.tweak = t then 1 else 0)
        rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
        have hq : OracleComp.IsCostBounded
            (Sum.elim (fun _ => 0) fun q' : Query (L × Bool) T => if q'.tweak = t then 1 else 0)
            (keyOnlyHandler (L := L) (T := T) (M := M) query)
            (if query.tweak = t then 1 else 0) :=
          ProbOracleComp.isCostBounded_query
            (fun q' : Query (L × Bool) T => if q'.tweak = t then 1 else 0)
            (keyOnlyEmbed L T query)
        simpa only [Nat.add_comm (if query.tweak = t then 1 else 0) n] using
          OracleComp.IsCostBounded.bind_on_support hq fun r _ => ih r
  exact hgen (h t)

/-- **Zero-loss concrete key-only CCR transfer**: full-label concrete `(TypedWithin, ε)` CCR
security of `H` implies concrete `(TypedWithin, ε)` CCR security of the key-only restriction
`fun x t => H (x, false) t` with the exact same query budget `q`. -/
theorem indistinguishableWithin_keyOnly {Key L T M : Type} [AddCommGroup L] [AddCommGroup M]
    [Fintype Key] [Nonempty Key] [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
    [Fintype M] [Nonempty M]
    (H : L × Bool → T → M) (δ : Key → L) (δ' : Key → M) {ε : ℕ → ℕ → ℝ≥0}
    (hH : Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (PRF.realExperiment (keyed H (fun r => (δ r, true)) δ') A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A))
      TypedWithin ε) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (PRF.realExperiment (keyed (fun x t => H (x, false) t) δ δ') A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A))
      TypedWithin ε := by
  intro k q A ⟨hq, htweak⟩
  change advantage (fun x t => H (x, false) t) δ δ' A ≤ ε k q
  rw [advantage_keyOnly]
  exact hH k q (ProbOracleComp.simulate keyOnlyHandler A)
    ⟨isQueryBounded_simulate_keyOnlyHandler hq, isTweakUnique_simulate_keyOnlyHandler htweak⟩

/-- 1-query tweak-unique distinguisher against small-key CCR instances: queries `(x₀, t₀, false)`
and checks whether the answer lies in `{H (x₀ + δ k) t₀ | k : Key}`. -/
noncomputable def smallKeyAttack {Key L T M : Type} [Add L] [Fintype Key] [DecidableEq M]
    (H : L → T → M) (δ : Key → L) (x₀ : L) (t₀ : T) : Adversary L T M :=
  show ProbOracleComp (fun _ : Query L T => M) Bool from do
    let ans ← ProbOracleComp.query (spec := fun _ : Query L T => M) ⟨x₀, t₀, false⟩
    return decide (ans ∈ Finset.image (fun k => H (x₀ + δ k) t₀) Finset.univ)

theorem typedWithin_smallKeyAttack {Key L T M : Type} [Add L] [Fintype Key] [DecidableEq T]
    [DecidableEq M] (H : L → T → M) (δ : Key → L) (x₀ : L) (t₀ : T) (k : ℕ) {q : ℕ}
    (hq : 1 ≤ q) :
    TypedWithin k q (smallKeyAttack H δ x₀ t₀) := by
  refine ⟨?_, fun t => ?_⟩
  · unfold smallKeyAttack
    exact (OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.query _)
      fun _ _ => OracleComp.IsCostBounded.pure _ 0).mono hq
  · unfold smallKeyAttack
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
    have hsum : (∑' a : M, if true = decide (a ∈ S) then (PMF.uniformOfFintype M a) else 0) =
        ((S.card : ℕ) : ℝ≥0∞) * ((Fintype.card M : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [tsum_eq_sum (s := S) (fun a ha => by
        have hnot : decide (a ∈ S) = false := by
          simpa only [decide_eq_false_iff_not] using ha
        simp [hnot])]
      have hones : ∑ a ∈ S, (if true = decide (a ∈ S) then (PMF.uniformOfFintype M a) else 0) =
          ∑ _a ∈ S, ((Fintype.card M : ℕ) : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun a ha => by
          have hmem : decide (a ∈ S) = true := decide_eq_true ha
          simp [hmem, PMF.uniformOfFintype_apply]
      rw [hones, Finset.sum_const, nsmul_eq_mul]
    have hprob : (PMF.map (fun ans => decide (ans ∈ S)) (PMF.uniformOfFintype M)) true =
        ((S.card : ℕ) : ℝ≥0∞) * ((Fintype.card M : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply]
      convert hsum
    rw [Game.succProbability, hideal, hprob, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      ((Nat.cast_le (α := ℝ≥0)).mpr (Finset.card_image_le.trans (by simp))) zero_le
  exact one_sub_le_advantage_of_real_one hreal hid_le

/-- 2-query tweak-unique distinguisher against any separable hash `H x t = f x + g t`: queries
`(x₀, t₀, false)` and `(x₀, t₁, false)` on distinct tweaks `t₀ ≠ t₁` and checks
`a₀ - a₁ = g t₀ - g t₁`. -/
noncomputable def sepAttack {L T M : Type} [Sub M] [DecidableEq M]
    (g : T → M) (x₀ : L) (t₀ t₁ : T) : Adversary L T M :=
  show ProbOracleComp (fun _ : Query L T => M) Bool from do
    let a₀ ← ProbOracleComp.query (spec := fun _ : Query L T => M) ⟨x₀, t₀, false⟩
    let a₁ ← ProbOracleComp.query (spec := fun _ : Query L T => M) ⟨x₀, t₁, false⟩
    return decide (a₀ - a₁ = g t₀ - g t₁)

theorem typedWithin_sepAttack {L T M : Type} [Sub M] [DecidableEq T] [DecidableEq M]
    (g : T → M) (x₀ : L) {t₀ t₁ : T} (hne : t₀ ≠ t₁) (k : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    TypedWithin k q (sepAttack g x₀ t₀ t₁) := by
  refine ⟨?_, fun t => ?_⟩
  · unfold sepAttack
    refine (OracleComp.IsCostBounded.bind_on_support
      (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Query L T => M) ⟨x₀, t₀, false⟩)
      (m := 1) fun _ _ => OracleComp.IsCostBounded.bind_on_support
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Query L T => M) ⟨x₀, t₁, false⟩)
        (m := 0) fun _ _ => OracleComp.IsCostBounded.pure _ 0).mono hq
  · unfold sepAttack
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

private theorem prob_uniformOfFintype_pair_sub_eq {M : Type} [AddCommGroup M]
    [Fintype M] [Nonempty M] [DecidableEq M] (c : M) :
    Game.succProbability ((PMF.uniformOfFintype (Fin 2 → M)).map fun v =>
        decide (v 0 - v 1 = c)) =
      (1 : ℝ≥0) / (Fintype.card M : ℝ≥0) := by
  let S : Finset (Fin 2 → M) := Finset.univ.filter fun v => v 0 - v 1 = c
  have hcard : S.card = Fintype.card M := by
    let bij : M ≃ S :=
      { toFun := fun a => ⟨fun i => if i = 0 then a else a - c,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        invFun := fun s => s.val 0
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, hv⟩ => Subtype.ext (funext fun i => by
          have heq := (Finset.mem_filter.mp hv).2
          fin_cases i
          · rfl
          · have h1 : v 1 = v 0 - c := (sub_eq_iff_eq_add'.mpr (by rw [← heq]; abel)).symm
            simp [h1]) }
    rw [← Fintype.card_coe S, Fintype.card_congr bij.symm]
  have hsplit : (∑' v : Fin 2 → M,
      if true = decide (v 0 - v 1 = c) then (PMF.uniformOfFintype (Fin 2 → M) v) else 0) =
      ((Fintype.card M : ℝ≥0∞) ^ 2)⁻¹ * (Fintype.card M : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := S) (fun v hv => by simp [S, Finset.mem_filter] at hv; simp [hv])]
    have hones : ∑ v ∈ S,
        (if true = decide (v 0 - v 1 = c) then (PMF.uniformOfFintype (Fin 2 → M) v) else 0) =
        ∑ _v ∈ S, ((Fintype.card (Fin 2 → M) : ℝ≥0∞))⁻¹ :=
      Finset.sum_congr rfl fun v hv => by
        simp [S, Finset.mem_filter] at hv; simp [hv, PMF.uniformOfFintype_apply]
    rw [hones, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  have hprob : ((PMF.uniformOfFintype (Fin 2 → M)).map fun v => decide (v 0 - v 1 = c)) true =
      ((Fintype.card M : ℝ≥0∞) ^ 2)⁻¹ * (Fintype.card M : ℝ≥0∞) := by
    rw [PMF.map_apply]
    convert hsplit
  rw [Game.succProbability, hprob]
  have hm : (Fintype.card M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, sq,
    mul_inv, mul_assoc, inv_mul_cancel₀ hm, mul_one, one_div]

/-- **Separable-hash concrete CCR lower bound**: for any `H x t = f x + g t` and any distinct tweaks
`t₀ ≠ t₁`, the 2-query tweak-unique `sepAttack` achieves advantage at least `1 - 1 / |M|`. -/
theorem advantage_sepAttack_ge {Key L T M : Type} [AddCommGroup L] [AddCommGroup M]
    [Fintype Key] [Nonempty Key] [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
    [Fintype M] [Nonempty M] [DecidableEq M]
    (f : L → M) (g : T → M) (δ : Key → L) (δ' : Key → M) (x₀ : L) {t₀ t₁ : T}
    (hne : t₀ ≠ t₁) :
    1 - (1 : ℝ≥0) / (Fintype.card M : ℝ≥0) ≤
      advantage (fun x t => f x + g t) δ δ' (sepAttack g x₀ t₀ t₁) := by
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
    have heval : ProbComp.eval (PRF.idealExperiment (sepAttack g x₀ t₀ t₁)) =
        (PMF.uniformOfFintype (Fin 2 → M)).map fun v => decide (v 0 - v 1 = g t₀ - g t₁) := by
      rw [← Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := M) e, PMF.map_comp]
      simp only [PRF.idealExperiment, sepAttack, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, Function.comp_def, h0, h1]
      rfl
    rw [heval]
    exact prob_uniformOfFintype_pair_sub_eq (g t₀ - g t₁)
  exact one_sub_le_advantage_of_real_one hreal hideal.le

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
  exact advantage_of_real_one_ideal_half hreal hideal

end Garbling.CCR

/-- Real word-level CCR experiment at level `k`. -/
noncomputable def CCRWordRealGame (hash : List Bool → List Bool → List Bool)
    (W : OracleDistinguisher) (k : ℕ) : Game :=
  ProbComp.eval (PRF.realExperiment
    (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset) ((CCR.codec k).adapt (W k [])))

/-- Ideal word-level CCR experiment at level `k`. -/
noncomputable def CCRWordIdealGame (W : OracleDistinguisher) (k : ℕ) : Game :=
  ProbComp.eval (PRF.idealExperiment ((CCR.codec k).adapt (W k [])))

/-- Concrete query-and-tweak-unique budget for word-level CCR distinguishers at level `k`. -/
def CCRWithinQueries (k q : ℕ) (W : OracleDistinguisher) : Prop :=
  (W k []).IsQueryBounded q ∧ ∀ k', CCR.IsTweakUnique ((CCR.codec k').adapt (W k' []))

/-- Concrete `(t, q)` and tweak-unique budget for word-level CCR distinguishers at level `k`. -/
def CCRWithinTimeAndQueries (k : ℕ) (r : ℕ × ℕ) (W : OracleDistinguisher) : Prop :=
  Game.WithinTimeAndQueries encBool k r W ∧ ∀ k', CCR.IsTweakUnique ((CCR.codec k').adapt (W k' []))

/-- **Concrete `(t, q)` to asymptotic `CircularCorrelationRobust` bridge**: if `hash` is
computable in polynomial time and `CCRWordRealGame hash` is concretely indistinguishable from
`CCRWordIdealGame` within `CCRWithinTimeAndQueries` with error `ε` negligible along every pair of
polynomially bounded schedules `(T, Q)`, then `CircularCorrelationRobust hash` holds. -/
theorem circularCorrelationRobust_of_indistinguishableWithin
    {hash : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun (label, tweak) => hash label tweak)
      (encProd encBits encBits) encBits)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin (CCRWordRealGame hash) CCRWordIdealGame
      CCRWithinTimeAndQueries ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun k => ε k (T k, Q k))) :
    CircularCorrelationRobust hash := by
  classical
  refine ⟨hpoly, ?_⟩
  let gatedReal : OracleDistinguisher → ℕ → Game := fun W k =>
    if ∀ k', CCR.IsTweakUnique ((CCR.codec k').adapt (W k' [])) then
      CCRWordRealGame hash W k
    else PMF.pure false
  let gatedIdeal : OracleDistinguisher → ℕ → Game := fun W k =>
    if ∀ k', CCR.IsTweakUnique ((CCR.codec k').adapt (W k' [])) then
      CCRWordIdealGame W k
    else PMF.pure false
  have hwithin : Game.IndistinguishableWithin gatedReal gatedIdeal
      (Game.WithinTimeAndQueries encBool) ε := fun k r W hW => by
    dsimp only [gatedReal, gatedIdeal]
    split_ifs with ht
    · exact h k r W ⟨hW, ht⟩
    · simp only [Game.advantage_self]
      exact zero_le
  have hind := Game.Indistinguishable.of_timeAndQueryBounded ε hwithin hneg
  intro W ⟨hW, hunique⟩
  have heq : (fun k => Game.advantage (gatedReal W k) (gatedIdeal W k)) =
      (fun k => Game.advantage (CCRWordRealGame hash W k) (CCRWordIdealGame W k)) :=
    funext fun _ => by
      dsimp only [gatedReal, gatedIdeal]
      split_ifs
      · rfl
  have hw := hind W hW
  rwa [heq] at hw

/-- **Query-bounded concrete to asymptotic `CircularCorrelationRobust` bridge**. -/
theorem circularCorrelationRobust_of_queryBounded
    {hash : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun (label, tweak) => hash label tweak)
      (encProd encBits encBits) encBits)
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin (CCRWordRealGame hash) CCRWordIdealGame
      CCRWithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun k => ε k (Q k))) :
    CircularCorrelationRobust hash := by
  refine ⟨hpoly, ?_⟩
  refine Game.IndistinguishableWithin.indistinguishable PolynomiallyBounded h
    (fun W ⟨hW, hunique⟩ => ?_) hneg
  obtain ⟨Q, _, hpolyQ, hQ⟩ := hW.exists_computable_queryBound
  exact ⟨Q, hpolyQ, fun k => ⟨by simpa using (hQ k []).1, hunique⟩⟩

/-- Separable polynomial-time word hash `xorWordHash label tweak = label ⊕ (tweak ++ [false,
false])`: fast to compute in polynomial time, yet trivially separable in label and tweak. -/
def xorWordHash (label tweak : List Bool) : List Bool :=
  List.zipWith xor label (tweak ++ [false, false])

theorem computableInPolyTime_xorWordHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorWordHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold xorWordHash
  polytime

/-- Uniform strict oracle-PPT 2-query distinguisher at level `k` (`1 ≤ k`): queries
`((0, false), 0, false)` and `((0, false), t₁, false)` where `t₁ i = decide (i.val = 0)`
(distinct tweaks at every `k ≥ 1`), reads bit `0` of each reply, and compares `b₀ ^^ b₁` against
`expectedDiff k`. -/
noncomputable def twoQuerySepXorDistinguisher (expectedDiff : ℕ → Bool) : OracleDistinguisher :=
  fun k _ => do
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
  have hreq₀ : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate (2 * p.1 + 3) false)
      (encProd encUnary encBits) encBits := by polytime
  have hreq₁ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        List.replicate (p.1.1 + 2) false ++ [true] ++ List.replicate p.1.1 false)
      (encProd (encProd encUnary encBits) encBits) encBits := by polytime
  have hlim₀ : ComputableInPolyTime (fun _ : ℕ × List Bool => 1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.const 1
  have hlim₁ : ComputableInPolyTime (fun _ : (ℕ × List Bool) × List Bool => 1)
      (encProd (encProd encUnary encBits) encBits) encUnary :=
    ComputableInPolyTime.const 1
  have hq₀ := IsOraclePPTOn.query_take (Operation := Unit) () hreq₀ hlim₀
  have hq₁ := IsOraclePPTOn.query_take (Operation := Unit) () hreq₁ hlim₁
  have hout : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        xor (p.1.2.headD false) (p.2.headD false) == expectedDiff p.1.1.1)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool := by
    have he : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => expectedDiff p.1.1.1)
        (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool :=
      hexp.comp (by polytime)
    polytime
  unfold twoQuerySepXorDistinguisher
  exact (hq₀.bind_with (hq₁.bind_with hout.isOraclePPTOn)).isOraclePPT

/-- Zero-label, zero-tweak CCR query `⟨(0, false), 0, false⟩` at level `k`. -/
def ccrZeroQuery (k : ℕ) : CCR.Query (BitString (k + 1) × Bool) (BitString k) :=
  ⟨(0, false), 0, false⟩

/-- Zero-label CCR query with bit `0` of the tweak set to `true` (distinct from `ccrZeroQuery`
whenever `1 ≤ k`). -/
def ccrTweakBitZeroQuery (k : ℕ) :
    CCR.Query (BitString (k + 1) × Bool) (BitString k) :=
  ⟨(0, false), fun i => decide (i.val = 0), false⟩

private theorem encodeQuery_ccrZeroQuery (k : ℕ) :
    (CCR.codec k).encodeQuery (ccrZeroQuery k) = ((), List.replicate (2 * k + 3) false) := by
  have hzero (n : ℕ) : List.ofFn (0 : BitString n) = List.replicate n false := by
    rw [← List.ofFn_const]; rfl
  simp only [CCR.codec, ccrZeroQuery, labelBits_apply, hzero, Prod.mk.injEq, true_and]
  rw [show [false] = List.replicate 1 false from rfl]
  simp only [← List.replicate_add]
  congr 1; omega

private theorem encodeQuery_ccrTweakBitZeroQuery {k : ℕ} (hk : 1 ≤ k) :
    (CCR.codec k).encodeQuery (ccrTweakBitZeroQuery k) =
      ((), List.replicate (k + 2) false ++ [true] ++ List.replicate k false) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hzero (n : ℕ) : List.ofFn (0 : BitString n) = List.replicate n false := by
    rw [← List.ofFn_const]; rfl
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

/-- At every level `k ≥ 1`, `twoQuerySepXorDistinguisher` asks two distinct tweaks and is
therefore `CCR.IsTweakUnique`. -/
theorem isTweakUnique_twoQuerySepXorDistinguisher (expectedDiff : ℕ → Bool) {k : ℕ}
    (hk : 1 ≤ k) :
    CCR.IsTweakUnique ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k [])) := by
  intro t
  let req₀ := List.replicate (2 * k + 3) false
  let req₁ := List.replicate (k + 2) false ++ [true] ++ List.replicate k false
  have hd₀ : (CCR.codec k).decodeQuery ((), req₀) = some (ccrZeroQuery k) := by
    rw [← (encodeQuery_ccrZeroQuery k)]; exact (CCR.codec k).decodeQuery_encodeQuery _
  have hd₁ : (CCR.codec k).decodeQuery ((), req₁) = some (ccrTweakBitZeroQuery k) := by
    rw [← (encodeQuery_ccrTweakBitZeroQuery hk)]; exact (CCR.codec k).decodeQuery_encodeQuery _
  let wordCost : Unit × List Bool → ℕ := fun p =>
    match (CCR.codec k).decodeQuery p with
    | some q => if q.tweak = t then 1 else 0
    | none => 0
  refine (CCR.codec k).isCostBounded_adapt (wordCost := wordCost) (fun q => ?_) ?_
  · simp only [wordCost, (CCR.codec k).decodeQuery_encodeQuery]
    exact le_rfl
  · have hne_tw : (ccrZeroQuery k).tweak ≠ (ccrTweakBitZeroQuery k).tweak := fun h => by
      have := congrFun h ⟨0, hk⟩
      simp [ccrZeroQuery, ccrTweakBitZeroQuery] at this
    have hsum : wordCost ((), req₀) + wordCost ((), req₁) ≤ 1 := by
      simp only [wordCost, hd₀, hd₁]
      by_cases a0 : (ccrZeroQuery k).tweak = t <;> by_cases a1 : (ccrTweakBitZeroQuery k).tweak = t
      · exact False.elim (hne_tw (a0.trans a1.symm))
      · simp [a0, a1]
      · simp [a0, a1]
      · simp [a0, a1]
    refine (OracleComp.IsCostBounded.bind_on_support
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query wordCost ((), req₀)))
      (m := wordCost ((), req₁)) fun _ _ =>
        OracleComp.IsCostBounded.bind_on_support
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.isCostBounded_query wordCost ((), req₁)))
          (m := 0) fun _ _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
    simpa only [Nat.add_zero] using hsum

private theorem decodeQuery_ccrZeroQuery (k : ℕ) :
    (CCR.codec k).decodeQuery ((), List.replicate (2 * k + 3) false) =
      some (ccrZeroQuery k) := by
  rw [← encodeQuery_ccrZeroQuery k]
  exact (CCR.codec k).decodeQuery_encodeQuery _

private theorem decodeQuery_ccrTweakBitZeroQuery {k : ℕ} (hk : 1 ≤ k) :
    (CCR.codec k).decodeQuery
        ((), List.replicate (k + 2) false ++ [true] ++ List.replicate k false) =
      some (ccrTweakBitZeroQuery k) := by
  rw [← encodeQuery_ccrTweakBitZeroQuery hk]
  exact (CCR.codec k).decodeQuery_encodeQuery _

private theorem headD_encodeReply_ccr {k : ℕ}
    (q : CCR.Query (BitString (k + 1) × Bool) (BitString k))
    (label : BitString (k + 1) × Bool) :
    (List.take 1 ((CCR.codec k).encodeReply q label)).headD false = label.1 0 := by
  rcases label with ⟨key, colour⟩
  simp [CCR.codec, labelCodec, List.ofFn_succ]

private theorem twoQuerySepXorDistinguisher_real_eval {hash : List Bool → List Bool → List Bool}
    {expectedDiff : ℕ → Bool} {k : ℕ} (hk : 1 ≤ k)
    (hdiff : ∀ y : BitString (k + 1) × Bool,
      xor ((CCR.atLevel hash k y (ccrZeroQuery k).tweak).1 0)
          ((CCR.atLevel hash k y (ccrTweakBitZeroQuery k).tweak).1 0) = expectedDiff k) :
    ProbComp.eval (PRF.realExperiment
      (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
      ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k []))) = PMF.pure true := by
  have hp (R : BitString (k + 1)) :
      (xor ((List.take 1 ((CCR.codec k).encodeReply (ccrZeroQuery k)
          (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset R (ccrZeroQuery k)))).headD
          false)
        ((List.take 1 ((CCR.codec k).encodeReply (ccrTweakBitZeroQuery k)
          (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset R
            (ccrTweakBitZeroQuery k)))).headD false) == expectedDiff k) = true := by
    rw [headD_encodeReply_ccr, headD_encodeReply_ccr]
    simp only [CCR.keyed, CCR.oracle_apply, ccrZeroQuery, ccrTweakBitZeroQuery,
      bitOffset_false, add_zero, beq_iff_eq]
    exact hdiff ((0, false) + CCR.offset R)
  simp only [PRF.realExperiment, OracleCodec.run_adapt, twoQuerySepXorDistinguisher,
    ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    OracleCodec.wordOracle, decodeQuery_ccrZeroQuery k, decodeQuery_ccrTweakBitZeroQuery hk,
    map_pure, pure_bind, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  simp_rw [hp, PMF.bind_const]

/-- **Separable XOR word-hash concrete lower bound**: at every level `k ≥ 1` where
`(CCR.atLevel hash k y 0).1 0 ^^ (CCR.atLevel hash k y t₁).1 0 = expectedDiff k` for every label
`y`, `twoQuerySepXorDistinguisher expectedDiff` achieves exact advantage `1 / 2`. -/
theorem advantage_twoQuerySepXorDistinguisher_eq {hash : List Bool → List Bool → List Bool}
    {expectedDiff : ℕ → Bool} {k : ℕ} (hk : 1 ≤ k)
    (hdiff : ∀ y : BitString (k + 1) × Bool,
      xor ((CCR.atLevel hash k y (ccrZeroQuery k).tweak).1 0)
          ((CCR.atLevel hash k y (ccrTweakBitZeroQuery k).tweak).1 0) = expectedDiff k) :
    CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k [])) =
      (1 : ℝ≥0) / 2 := by
  classical
  have hreal := twoQuerySepXorDistinguisher_real_eval hk hdiff
  let e : Fin 2 ↪ CCR.Query (BitString (k + 1) × Bool) (BitString k) :=
    ⟨fun i => if i = 0 then ccrZeroQuery k else ccrTweakBitZeroQuery k, fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · have := congrFun (congrArg CCR.Query.tweak hij) ⟨0, hk⟩
        simp [ccrZeroQuery, ccrTweakBitZeroQuery] at this
      · have := congrFun (congrArg CCR.Query.tweak hij) ⟨0, hk⟩
        simp [ccrZeroQuery, ccrTweakBitZeroQuery] at this
      · rfl⟩
  let eqv : (BitString (k + 1) × Bool) ≃ ((Fin k → Bool) × Bool) × Bool :=
    { toFun := fun ⟨key, colour⟩ => ((fun i => key i.succ, colour), key 0)
      invFun := fun ⟨⟨tail, colour⟩, b0⟩ => (Fin.cons b0 tail, colour)
      left_inv := fun ⟨key, colour⟩ => by
        ext i
        · refine Fin.cases rfl (fun j => rfl) i
        · rfl
      right_inv := fun ⟨⟨tail, colour⟩, b0⟩ => rfl }
  have hideal : Game.succProbability (ProbComp.eval (PRF.idealExperiment
      ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k [])))) = (1 : ℝ≥0) / 2 := by
    have h0 : e 0 = ccrZeroQuery k := rfl
    have h1 : e 1 = ccrTweakBitZeroQuery k := rfl
    have heval : ProbComp.eval (PRF.idealExperiment
        ((CCR.codec k).adapt (twoQuerySepXorDistinguisher expectedDiff k []))) =
        (PMF.uniformOfFintype (Fin 2 → BitString (k + 1) × Bool)).map fun v =>
          (xor (eqv (v 0)).2 (eqv (v 1)).2 == expectedDiff k) := by
      rw [← Probability.PMF.uniformOfFintype_pi_map_comp_embedding
        (α := BitString (k + 1) × Bool) e, PMF.map_comp]
      simp only [PRF.idealExperiment, OracleCodec.run_adapt, twoQuerySepXorDistinguisher,
        ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
        OracleCodec.wordOracle, decodeQuery_ccrZeroQuery k, decodeQuery_ccrTweakBitZeroQuery hk,
        map_pure, pure_bind, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, Function.comp_def, h0, h1, headD_encodeReply_ccr, eqv]
      rfl
    rw [heval]
    exact succProbability_uniformOfFintype_pair_bool_xor_eq eqv (expectedDiff k)
  exact advantage_of_real_one_ideal_half hreal hideal

/-- **Non-vacuity / asymptotic refutation of `xorWordHash`**: `xorWordHash` is computable in
polynomial time, yet `twoQuerySepXorDistinguisher (fun _ => true)` is `IsOraclePPT` and
tweak-unique at every level `k ≥ 1` with constant advantage `1 / 2`, refuting
`CircularCorrelationRobust xorWordHash` (and any concrete `(CCRWithinQueries, ε)` bound with
`q ≥ 2` and `ε k q < 1 / 2` at `k ≥ 1`). -/
theorem not_circularCorrelationRobust_xorWordHash :
    ¬ CircularCorrelationRobust xorWordHash := by
  intro hccr
  let W : OracleDistinguisher := fun k aux =>
    if decide (k = 0) then pure false else twoQuerySepXorDistinguisher (fun _ => true) k aux
  have hW : IsOraclePPT encBool W := by
    have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.1 = 0))
        (encProd encUnary encBits) encBool := by polytime
    have hyes : IsOraclePPTOn (encProd encUnary encBits) encBool (fun _ => pure false) :=
      (ComputableInPolyTime.const (α := ℕ × List Bool) false).isOraclePPTOn (Operation := Unit)
    exact (IsOraclePPTOn.cond hcond hyes
      (isOraclePPT_twoQuerySepXorDistinguisher (ComputableInPolyTime.const true)).on).isOraclePPT
  have hunique : ∀ k, CCR.IsTweakUnique ((CCR.codec k).adapt (W k [])) := fun k => by
    by_cases hk0 : k = 0
    · subst hk0
      intro t
      simpa only [W, decide_true, ↓reduceIte, OracleCodec.adapt_pure] using
        (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      simpa only [W, hk0, decide_false, Bool.false_eq_true, ↓reduceIte] using
        isTweakUnique_twoQuerySepXorDistinguisher (fun _ => true) hk1
  have hneg := hccr.negligible_advantage hW hunique
  have hhalf : ∀ k, 1 ≤ k →
      CCR.advantage (CCR.atLevel xorWordHash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (W k [])) = (1 : ℝ≥0) / 2 := fun k hk => by
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    rw [show W k [] = twoQuerySepXorDistinguisher (fun _ => true) k [] by simp [W, hk0]]
    refine advantage_twoQuerySepXorDistinguisher_eq hk fun ⟨key, colour⟩ => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [CCR.atLevel, xorWordHash, labelOfWord, labelEquiv, labelBits_apply,
      Equiv.coe_fn_mk, Fin.init, Fin.castSucc_zero, ccrZeroQuery, ccrTweakBitZeroQuery,
      BitString.ofList, List.getD_eq_getElem?_getD, Fin.val_zero]
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i : Fin (m + 1) => decide (i.val = 0)),
      List.ofFn_succ (f := (0 : BitString (m + 1)))]
    simp only [List.cons_append, List.zipWith_cons_cons, List.getElem?_cons_zero,
      Option.getD_some, Fin.val_zero, decide_true, Pi.zero_apply, Bool.bne_true]
    cases key 0 <;> rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hneg 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2)))
  have hle := hN (max N 2) (le_max_left N 2)
  have hge1 : 1 ≤ max N 2 := le_trans (by decide : 1 ≤ 2) (le_max_right N 2)
  dsimp only at hle
  rw [hhalf (max N 2) hge1] at hle
  have h2 : (2 : ℝ≥0) ≤ (max N 2 : ℕ) := by exact_mod_cast le_max_right N 2
  have h1 : (1 : ℝ≥0) ≤ (max N 2 : ℕ) * ((1 : ℝ≥0) / 2) := by
    calc (1 : ℝ≥0) = 2 * ((1 : ℝ≥0) / 2) := by norm_num
      _ ≤ (max N 2 : ℕ) * ((1 : ℝ≥0) / 2) := mul_le_mul_of_nonneg_right h2 zero_le
  simp only [pow_one] at hle
  exact not_le_of_gt hle (le_trans (by norm_num) h1)

end Cslib.Crypto
