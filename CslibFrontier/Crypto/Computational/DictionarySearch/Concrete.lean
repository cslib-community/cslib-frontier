/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DictionarySearch
public import CslibFrontier.Crypto.Game.Concrete
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Query Bounds and Tightness for Dictionary Search

Resource-indexed concrete `Game.SuccWithin` bounds, query-count sharpness, batch-search query
lower bounds, and random-oracle inversion upper bounds built on
`CslibFrontier.Crypto.Computational.DictionarySearch`. This module measures oracle calls only via
`OracleComp.IsQueryBounded` / `WithinDictQueries`; no machine-time or constant-time bound is
claimed. The `roDictInversionGame`, `succProbability_roDictInversionGame_le`, and
`roDictInversionGame_succWithin` bounds are original/folklore query-bounded ROM statements not
proved in `[BonehShoup2023]`, §§18.3.1.2–18.3.1.3.

## Main definitions

* `Cslib.Crypto.dictionaryOracleInversionGame`: weak-secret inversion experiment evaluated against a
  deterministic oracle adversary.
* `Cslib.Crypto.WithinDictQueries`: challenge-uniform deterministic oracle query budget `q`.
* `Cslib.Crypto.dictionaryOracleInverter`: `dictionaryPreimageSearch` lifted to an oracle
  adversary.
* `Cslib.Crypto.roDictInversionGame`: random-oracle inversion experiment for deterministic oracle
  adversaries against a uniform random function `H : X n → Y n`.

## Main results

* `Cslib.Crypto.withinDictQueries_dictionaryOracleInverter`,
  `Cslib.Crypto.not_withinDictQueries_dictionaryOracleInverter_of_lt`: exact `(D n).length` query
  budget and strict sharpness when `Y n` is nontrivial.
* `Cslib.Crypto.succProbability_dictionaryOracleInversionGame_ge`,
  `Cslib.Crypto.not_dictionaryOracleInversionGame_succWithin_lt`: concrete weak-secret inversion
  lower bound `(μ n).toOuterMeasure {pw | pw ∈ D n}` for `dictionaryOracleInverter` and conditional
  `Game.SuccWithin` refutation over restricted caller-supplied `Within`.
* `Cslib.Crypto.not_isQueryBounded_mapM_dictionaryPreimageSearch`: batch-search lower bound showing
  that `F₂.mapM` of separate preimage searches (`(18.1)`) requires `F₂.length * D.length` queries
  when `Y` is nontrivial, complementing `isQueryBounded_dictionaryBatchSearch` (`D.length`,
  `(18.3)`) and `isQueryBounded_mapM_dictionaryPreimageSearch`.
* `Cslib.Crypto.succProbability_roDictInversionGame_le`,
  `Cslib.Crypto.roDictInversionGame_succWithin`: for any deterministic `q`-query adversary
  `WithinDictQueries n q A`, if input point mass `(μ n).toOuterMeasure {pw | input n pw = x}` is at
  most `B_x n`, random-oracle inversion succeeds with probability at most
  `((q + 1 : ℕ) : ℝ≥0) * B_x n + ((q + 1 : ℕ) : ℝ≥0) / |Y n|`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  18.3.1.2–18.3.1.3 (pp. 721–723), offline dictionary searches `(18.1)`–`(18.3)`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Query-bounded oracle dictionary inversion and exact `|D|` sharpness -/

section DeterministicOracle

/-- Oracle-evaluated inversion game for weak-secret family `μ`, hash family `H`, derived input
`input`, and deterministic oracle adversary `A`. Because `H` is fixed outside `Game.SuccWithin`, any
query-only or size-unbounded predicate `Within` (such as `WithinDictQueries` or runtime predicates
without machine/program-size bounds as in `#5285`) collapses `Game.SuccWithin` unconditionally to
`∀ n r, 1 ≤ ε n r` via a classical or hardwired `0`-query inverse of `H`. -/
@[expose] noncomputable def dictionaryOracleInversionGame {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n)) (n : ℕ) : Game :=
  inversionExperiment (μ n) (fun pw => H n (input n pw))
    (fun vk => PMF.pure ((A n vk).evalPure (H n)))

/-- At parameter `n`, every challenge query `vk` of oracle adversary `A` uses at most `q` oracle
queries on every execution path. -/
@[expose] def WithinDictQueries {P X Y : ℕ → Type}
    (n q : ℕ) (A : ∀ k, Y k → OracleComp (fun _ : X k => Y k) (P k)) : Prop :=
  ∀ vk : Y n, (A n vk).IsQueryBounded q

/-- Preimage dictionary search lifted to a query-bounded oracle inverter returning `default` on
`none`. -/
@[expose] def dictionaryOracleInverter {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) (n : ℕ) (vk : Y n) :
    OracleComp (fun _ : X n => Y n) (P n) :=
  (Option.getD · default) <$> dictionaryPreimageSearch (input n) vk (D n)

/-- `dictionaryOracleInverter` fits inside any query budget `q ≥ (D n).length`. -/
theorem withinDictQueries_dictionaryOracleInverter {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) (n q : ℕ) (hq : (D n).length ≤ q) :
    WithinDictQueries n q (dictionaryOracleInverter (Y := Y) input D) := fun vk =>
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_dictionarySearch (input n) (fun y => decide (y = vk)) (D n))).mono hq

/-- Whenever `Y n` is nontrivial, no budget `q < (D n).length` bounds `dictionaryOracleInverter`. -/
theorem not_withinDictQueries_dictionaryOracleInverter_of_lt {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) {n q : ℕ} [Nontrivial (Y n)]
    (hq : q < (D n).length) :
    ¬ WithinDictQueries n q (dictionaryOracleInverter (Y := Y) input D) := by
  intro hw
  obtain ⟨vk, y₀, hne⟩ := exists_pair_ne (Y n)
  have hqb : (dictionaryPreimageSearch (input n) vk (D n)).IsQueryBounded q :=
    (OracleComp.isCostBounded_map_iff (cost := fun _ => 1) (Option.getD · default)
      (dictionaryPreimageSearch (input n) vk (D n)) q).mp (hw vk)
  exact not_isQueryBounded_dictionarySearch (y₀ := y₀) (decide_eq_false hne.symm) hq hqb

/-- `dictionaryOracleInverter` wins `dictionaryOracleInversionGame` with probability at least
`(μ n).toOuterMeasure {pw | pw ∈ D n}`. -/
theorem succProbability_dictionaryOracleInversionGame_ge {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n)
    (D : ∀ n, List (P n)) (n : ℕ) :
    ((μ n).toOuterMeasure {pw | pw ∈ D n}).toNNReal ≤
      Game.succProbability
        (dictionaryOracleInversionGame μ H input (dictionaryOracleInverter input D) n) := by
  have hfun : (fun vk => PMF.pure ((dictionaryOracleInverter input D n vk).evalPure (H n))) =
      dictionaryInverter (H n) (input n) (D n) := by
    funext vk
    simp [dictionaryOracleInverter, OracleComp.evalPure_map, dictionaryInverter_apply]
  have hle := le_inversionExperiment_dictionaryInverter (μ n) (H n) (input n) (D n)
  rw [← hfun] at hle
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

/-- Conditional `Game.SuccWithin` refutation over a restricted caller-supplied class `Within`
admitting `dictionaryOracleInverter input D` at `(n, r)`: no bound below `μ {pw | pw ∈ D n}`
holds. Do not instantiate `Within` with a query-only or size-unbounded class (such as
`WithinDictQueries` or `#5285`-unbounded time predicates), since fixing `H` outside
`Game.SuccWithin` collapses `Game.SuccWithin` unconditionally to `∀ n r, 1 ≤ ε n r` via a
classical/hardwired `0`-query inverse of `H`. -/
theorem not_dictionaryOracleInversionGame_succWithin_lt {P X Y : ℕ → Type} {Resource : Type*}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n) (D : ∀ n, List (P n))
    (Within : ℕ → Resource → (∀ k, Y k → OracleComp (fun _ : X k => Y k) (P k)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r (dictionaryOracleInverter input D))
    (hε : ε n r < ((μ n).toOuterMeasure {pw | pw ∈ D n}).toNNReal) :
    ¬ Game.SuccWithin (dictionaryOracleInversionGame μ H input) Within ε := by
  intro hsucc
  have hle := (succProbability_dictionaryOracleInversionGame_ge μ H input D n).trans
    (hsucc n r (dictionaryOracleInverter input D) hw)
  exact absurd (hle.trans_lt hε) (lt_irrefl _)

private theorem dictionarySearch_nil_eq_pure {P X Y : Type}
    (input : P → X) (accept : Y → Bool) (y₀ : Y) :
    dictionarySearch (P := P) (X := X) (Y := Y) input accept [] = pure none := by
  have hev := evalPure_dictionarySearch (fun _ : X => y₀) input accept []
  have h0 : OracleComp.IsQueryBounded (dictionarySearch input accept []) 0 :=
    isQueryBounded_dictionarySearch input accept []
  generalize hprog : dictionarySearch (P := P) (X := X) (Y := Y) input accept [] = prog at h0 hev
  cases h0 with
  | pure a _ =>
    rw [OracleComp.evalPure_pure, List.find?_nil] at hev
    exact hev ▸ rfl

private theorem dictionarySearch_bind_isQueryBounded {P X Y α : Type}
    {input : P → X} {accept : Y → Bool} {D : List P}
    {cont : Option P → OracleComp (fun _ : X => Y) α} {y₀ : Y} (hy : accept y₀ = false) {n : ℕ}
    (h : (dictionarySearch input accept D >>= cont).IsQueryBounded n) :
    D.length ≤ n ∧ (cont none).IsQueryBounded (n - D.length) := by
  induction D generalizing n with
  | nil =>
    rw [dictionarySearch_nil_eq_pure input accept y₀, pure_bind] at h
    simpa only [List.length_nil, Nat.zero_le, Nat.sub_zero, true_and] using h
  | cons w ws ih =>
    rw [dictionarySearch_cons, bind_assoc] at h
    obtain ⟨hn, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have h0 := hcont y₀
    simp only [PFunctor.FreeM.pure_bind, hy, Bool.false_eq_true, ↓reduceIte] at h0
    obtain ⟨hws, hrest⟩ := ih h0
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    simpa only [List.length_cons, Nat.sub_add_eq, Nat.add_comm ws.length 1] using hrest

/-- Query lower bound for separate dictionary searches (`(18.1)` vs `(18.3)` in
[BonehShoup2023], §18.3.1.3): when `Y` is nontrivial, running `dictionaryPreimageSearch` across all
entries of `F₂` cannot fit in any query budget `q < F₂.length * D.length` (whereas
`dictionaryBatchSearch` takes at most `D.length` queries via
`isQueryBounded_dictionaryBatchSearch`). -/
theorem not_isQueryBounded_mapM_dictionaryPreimageSearch {P X Y E : Type}
    [DecidableEq Y] [Nontrivial Y] (D : List P)
    (inputOf : E → P → X) (vkOf : E → Y) (F₂ : List E) {q : ℕ}
    (hq : q < F₂.length * D.length) :
    ¬ OracleComp.IsQueryBounded
        (F₂.mapM fun e => dictionaryPreimageSearch (inputOf e) (vkOf e) D) q := by
  induction F₂ generalizing q with
  | nil => simp at hq
  | cons e es ih =>
    intro hbounded
    rw [List.mapM_cons] at hbounded
    obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
    let ybad : Y := if vkOf e = y₀ then y₁ else y₀
    have hybad : decide (ybad = vkOf e) = false := by
      by_cases hvk : vkOf e = y₀
      · simp [ybad, hvk, hy.symm]
      · simp [ybad, hvk, Ne.symm hvk]
    obtain ⟨hd, hrest⟩ := dictionarySearch_bind_isQueryBounded (y₀ := ybad) hybad hbounded
    have hrest' : ((fun rs : List (Option P) => none :: rs) <$>
        (es.mapM fun e' => dictionaryPreimageSearch (inputOf e') (vkOf e') D)).IsQueryBounded
        (q - D.length) := by
      simpa only [bind_pure_comp] using hrest
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hq
    exact ih (by omega) ((OracleComp.isCostBounded_map_iff (cost := fun _ => 1)
      (fun rs : List (Option P) => none :: rs) _ _).mp hrest')

end DeterministicOracle

/-! ### Random-oracle `q`-query inversion upper bound (`Game.SuccWithin`) -/

section RandomOracleBound

/-- Random-oracle inversion game: draw a uniform hash function `H ← uniformOfFintype (X n → Y n)`
and challenge deterministic oracle adversary `A n` against weak-secret distribution `μ n`. -/
@[expose] noncomputable def roDictInversionGame {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n)) (n : ℕ) : Game :=
  (uniformOfFintype (X n → Y n)).bind fun H =>
    inversionExperiment (μ n) (fun pw => H (input n pw))
      (fun vk => PMF.pure ((A n vk).evalPure H))

private theorem answer_uniform_hit_target_step {X Y : Type} [DecidableEq X]
    [Fintype Y] [Nonempty Y] (y₀ : Y) (x : X) (c : RandomOracle.Cache (fun _ : X => Y))
    (hc : ¬ ∃ x', c x' = some y₀) :
    (RandomOracle.answer (fun _ : X => uniformOfFintype Y) x c).toOuterMeasure
        {z | ∃ x', z.2 x' = some y₀} ≤
      ((1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Y) := by
  let d : X → PMF Y := fun _ => uniformOfFintype Y
  cases hcx : c x with
  | some v =>
    rw [RandomOracle.answer_of_some _ c x v hcx, PMF.toOuterMeasure_pure_apply]
    simp [hc]
  | none =>
    rw [RandomOracle.answer_of_none _ c x hcx, PMF.toOuterMeasure_map_apply]
    calc (d x).toOuterMeasure
          ((fun value => (value, Function.update c x (some value))) ⁻¹'
            {z | ∃ x', z.2 x' = some y₀})
        ≤ (d x).toOuterMeasure ({y₀} : Set Y) :=
            (d x).toOuterMeasure.mono fun v hv => by
              rcases hv with ⟨x', hx'⟩
              by_cases hxx : x' = x
              · subst hxx
                simpa [Set.mem_singleton_iff] using hx'
              · exact False.elim (hc ⟨x', by simpa [Function.update_of_ne hxx] using hx'⟩)
      _ = ((1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Y) := by
          rw [PMF.toOuterMeasure_apply, tsum_eq_single y₀ (fun v hv => by simp [hv])]
          simp [d, uniformOfFintype_apply, one_div]

private theorem run_answer_final_query_hit_le {P X Y : Type} [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (input : P → X) (y₀ : Y)
    (prog : OracleComp (fun _ : X => Y) P) :
    let d : X → PMF Y := fun _ => uniformOfFintype Y
    let prog' : OracleComp (fun _ : X => Y) Bool := do
      let w ← prog
      let y ← OracleComp.query (input w)
      return decide (y = y₀)
    let run := (OracleComp.interpret (RandomOracle.answer d) prog').run (fun _ => none)
    (run.map Prod.fst) true ≤ run.toOuterMeasure {z | ∃ x, z.2 x = some y₀} := by
  intro d prog' run
  classical
  have hsupp : ∀ z ∈ run.support, z.1 = true → ∃ x, z.2 x = some y₀ := by
    rintro ⟨b, c₂⟩ hz rfl
    have hrun_eq : run =
        ((OracleComp.interpret (RandomOracle.answer d) prog).run (fun _ => none)).bind
          fun wc => (RandomOracle.answer d (input wc.1) wc.2).map
            fun yc => (decide (yc.1 = y₀), yc.2) := by
      simp only [run, prog', OracleComp.interpret_bind, StateT.run_bind, bind_pure_comp,
        PMF.monad_bind_eq_bind, PMF.map]
      congr 1 with wc : 1
    rw [hrun_eq, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨w, c₁⟩, -, hz'⟩
    rw [PMF.mem_support_map_iff] at hz'
    rcases hz' with ⟨⟨y, c'⟩, hyc, heqb⟩
    obtain ⟨hb, rfl⟩ := Prod.mk.inj heqb
    obtain rfl : y = y₀ := by simpa using hb.symm
    cases hc1 : c₁ (input w) with
    | some v =>
      rw [RandomOracle.answer_of_some _ c₁ (input w) v hc1, PMF.mem_support_pure_iff] at hyc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyc
      exact ⟨input w, hc1⟩
    | none =>
      rw [RandomOracle.answer_of_none _ c₁ (input w) hc1, PMF.mem_support_map_iff] at hyc
      rcases hyc with ⟨v, -, heqvc⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqvc
      exact ⟨input w, by simp⟩
  have hts : run.toOuterMeasure {z | ∃ x, z.2 x = some y₀} =
      ∑' z, run z * (if ∃ x, z.2 x = some y₀ then (1 : ℝ≥0∞) else 0) := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun z => ?_
    by_cases hz : ∃ x, z.2 x = some y₀ <;> simp [hz]
  rw [PMF.map_apply_true, hts]
  refine PMF.tsum_mul_mono_support run fun z hz => ?_
  by_cases hz1 : z.1 = true
  · simp [hz1, hsupp z hz hz1]
  · simp [hz1]

private theorem eager_evalPure_hit_target_le {P X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (input : P → X) (y₀ : Y)
    (prog : OracleComp (fun _ : X => Y) P) (q : ℕ) (hq : prog.IsQueryBounded q) :
    ((uniformOfFintype (X → Y)).map fun H => decide (H (input (prog.evalPure H)) = y₀)) true ≤
      ((q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  let prog' : OracleComp (fun _ : X => Y) Bool := do
    let w ← prog
    let y ← OracleComp.query (input w)
    return decide (y = y₀)
  let d : X → PMF Y := fun _ => uniformOfFintype Y
  let run : PMF (Bool × RandomOracle.Cache (fun _ : X => Y)) :=
    (OracleComp.interpret (RandomOracle.answer d) prog').run (fun _ => none)
  have hq' : prog'.IsQueryBounded (q + 1) :=
    hq.bind fun w => (OracleComp.IsCostBounded.query (input w)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  have heq :
      ((uniformOfFintype (X → Y)).map fun H => decide (H (input (prog.evalPure H)) = y₀)) =
        run.map Prod.fst := by
    have hlazy := RandomOracle.uniform_interpret_eq_lazy
      (Query := X) (Response := fun _ : X => Y) prog'
    simp only [PMF.monad_bind_eq_bind] at hlazy
    rw [← hlazy]
    refine congrArg ((uniformOfFintype (X → Y)).bind) (funext fun H => ?_)
    have hev : OracleComp.interpret (fun q => PMF.pure (H q)) prog' =
        PMF.pure (prog'.evalPure H) :=
      (OracleComp.evalWith_eq_interpret (fun q => PMF.pure (H q)) prog').symm.trans
        (OracleComp.evalWith_pure_oracle H prog')
    rw [hev]
    simp only [prog', OracleComp.evalPure_bind, OracleComp.evalPure_query, OracleComp.evalPure_pure]
    exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)
  have hbad_le := OracleComp.toOuterMeasure_bad_le (handler := RandomOracle.answer d)
    (bad := fun (c : RandomOracle.Cache (fun _ : X => Y)) => ∃ x, c x = some y₀)
    (fun _ => 1) (fun _ => (1 : ℝ≥0∞) / Fintype.card Y) 0
    (fun x c hc => answer_uniform_hit_target_step y₀ x c hc)
    (fun _ _ _ _ _ _ => le_self_add) hq' hq' (s := fun _ => none) (by simp)
  rw [heq]
  refine (run_answer_final_query_hit_le input y₀ prog).trans (hbad_le.trans_eq ?_)
  simp [div_eq_mul_inv]

private theorem roDictInversion_eq_adaptiveUpdate {P X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (μ : PMF P) (input : P → X) (A : Y → OracleComp (fun _ : X => Y) P) :
    (uniformOfFintype (X → Y)).bind (fun H =>
      inversionExperiment μ (fun pw => H (input pw)) (fun vk => PMF.pure ((A vk).evalPure H))) =
      (uniformOfFintype (X → Y)).bind fun H' =>
        (uniformOfFintype Y).bind fun y₀ =>
          μ.bind fun pw =>
            PMF.pure (Function.update H' (input pw) y₀
              (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀) := by
  have hcomm :
      (uniformOfFintype (X → Y)).bind (fun H =>
        inversionExperiment μ (fun pw => H (input pw)) (fun vk => PMF.pure ((A vk).evalPure H))) =
      μ.bind fun pw => (uniformOfFintype (X → Y)).bind fun H =>
        PMF.pure (H (input ((A (H (input pw))).evalPure H)) == H (input pw)) := by
    rw [PMF.bind_comm]
    congr 1 with pw : 1
    simp only [inversionExperiment, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  rw [hcomm]
  have hstep : ∀ pw : P,
      ((uniformOfFintype (X → Y)).bind fun H =>
        PMF.pure (H (input ((A (H (input pw))).evalPure H)) == H (input pw))) =
      ((uniformOfFintype (X → Y)).bind fun H' =>
        (uniformOfFintype Y).bind fun y₀ =>
          PMF.pure (Function.update H' (input pw) y₀
            (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀)) := fun pw => by
    rw [PMF.bind_uniformOfFintype_update (input pw)]
    simp only [Function.update_self]
    pmf_swap
  simp_rw [hstep]
  pmf_swap

private theorem roDictInversion_pointwise_hit_le {P X Y : Type} [DecidableEq X] [DecidableEq Y]
    (μ : PMF P) (input : P → X) (A : Y → OracleComp (fun _ : X => Y) P)
    {q : ℕ} {B_x : ℝ≥0} (hB : ∀ x, μ.toOuterMeasure {pw | input pw = x} ≤ B_x)
    (hw : ∀ y₀, (A y₀).IsQueryBounded q) (H' : X → Y) (y₀ : Y) :
    (μ.bind fun pw => PMF.pure (Function.update H' (input pw) y₀
        (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀)) true ≤
      (((q + 1 : ℕ) : ℝ≥0∞) * B_x) +
        if H' (input ((A y₀).evalPure H')) = y₀ then 1 else 0 := by
  let L : List X := OracleComp.queriesWith H' (A y₀)
  let w' : P := (A y₀).evalPure H'
  have hL : (input w' :: L).length ≤ q + 1 :=
    Nat.succ_le_succ ((hw y₀).length_queriesWith_le H')
  have hsub :
      μ.toOuterMeasure {pw | Function.update H' (input pw) y₀
          (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) = y₀} ≤
        μ.toOuterMeasure {pw | input pw ∈ input w' :: L} +
          if H' (input w') = y₀ then 1 else 0 := by
    by_cases hhit : H' (input w') = y₀
    · simp only [hhit, ↓reduceIte]
      exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans le_add_self
    · simp only [hhit, ↓reduceIte, add_zero]
      refine μ.toOuterMeasure.mono fun pw hpw => ?_
      by_contra hnot
      simp only [List.mem_cons, Set.mem_ofPred_eq, not_or] at hnot
      have heval : (A y₀).evalPure (Function.update H' (input pw) y₀) = w' := by
        dsimp only [w', OracleComp.evalPure]
        exact (OracleComp.interpret_id_congr H' (Function.update H' (input pw) y₀) (A y₀)
          fun q' hq' => by rw [Function.update_of_ne]; exact fun h => hnot.2 (h ▸ hq')).1
      simp only [Set.mem_ofPred_eq] at hpw
      rw [heval, Function.update_of_ne (fun h => hnot.1 h.symm)] at hpw
      exact hhit hpw
  have hbeq :
      (μ.bind fun pw => PMF.pure (Function.update H' (input pw) y₀
          (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀)) =
        μ.bind fun pw => PMF.pure (decide (Function.update H' (input pw) y₀
          (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) = y₀)) := rfl
  rw [hbeq, PMF.bind_pure_decide_apply_true]
  refine hsub.trans (add_le_add ?_ le_rfl)
  refine (PMF.toOuterMeasure_mem_list_le μ input hB (input w' :: L)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) zero_le

private theorem roDictInversion_sum_rhs_eq {P X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (input : P → X) (A : Y → OracleComp (fun _ : X => Y) P) (c : ℝ≥0∞) :
    (∑' H' : X → Y, (uniformOfFintype (X → Y)) H' *
        ∑' y₀ : Y, (uniformOfFintype Y) y₀ *
          (c + if H' (input ((A y₀).evalPure H')) = y₀ then (1 : ℝ≥0∞) else 0)) =
      c + ∑' y₀ : Y, (uniformOfFintype Y) y₀ *
        ((uniformOfFintype (X → Y)).map fun H' =>
          decide (H' (input ((A y₀).evalPure H')) = y₀)) true := by
  have h1 : ∀ H' : X → Y,
      (∑' y₀ : Y, (uniformOfFintype Y) y₀ *
        (c + if H' (input ((A y₀).evalPure H')) = y₀ then (1 : ℝ≥0∞) else 0)) =
      c + ∑' y₀ : Y, (uniformOfFintype Y) y₀ *
        (if H' (input ((A y₀).evalPure H')) = y₀ then (1 : ℝ≥0∞) else 0) := fun H' => by
    simp_rw [mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [h1, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y₀ => ?_
  rw [PMF.map_apply_true, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun H' => ?_
  by_cases hH : H' (input ((A y₀).evalPure H')) = y₀ <;> simp [hH, mul_comm]

/-- Random-oracle inversion bound: against a uniform random function
`H ← uniformOfFintype (X n → Y n)` and input distribution `μ n` whose maximum per-input point mass
`(μ n).toOuterMeasure {pw | input n pw = x}` is at most `B_x`, any deterministic `q`-query oracle
adversary `WithinDictQueries n q A` succeeds in `roDictInversionGame` with probability at most
`((q + 1 : ℕ) : ℝ≥0) * B_x + ((q + 1 : ℕ) : ℝ≥0) / |Y n|`. -/
theorem succProbability_roDictInversionGame_le {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n))
    (n q : ℕ) (B_x : ℝ≥0)
    (hB : ∀ x : X n, (μ n).toOuterMeasure {pw | input n pw = x} ≤ B_x)
    (hw : WithinDictQueries n q A) :
    Game.succProbability (roDictInversionGame μ input A n) ≤
      ((q + 1 : ℕ) : ℝ≥0) * B_x + ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0) := by
  have hrhs : (roDictInversionGame μ input A n) true ≤
      ((((q + 1 : ℕ) : ℝ≥0) * B_x + ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0) : ℝ≥0) :
        ℝ≥0∞) := by
    rw [roDictInversionGame, roDictInversion_eq_adaptiveUpdate (μ n) (input n) (A n),
      PMF.bind_apply]
    simp only [PMF.bind_apply]
    calc ∑' H' : X n → Y n, (uniformOfFintype (X n → Y n)) H' *
            ∑' y₀ : Y n, (uniformOfFintype (Y n)) y₀ * _
        ≤ ∑' H' : X n → Y n, (uniformOfFintype (X n → Y n)) H' *
            ∑' y₀ : Y n, (uniformOfFintype (Y n)) y₀ *
              ((((q + 1 : ℕ) : ℝ≥0∞) * B_x) +
                if H' (input n ((A n y₀).evalPure H')) = y₀ then 1 else 0) :=
          tsum_le_tsum fun H' => mul_le_mul_of_nonneg_left (tsum_le_tsum fun y₀ =>
            mul_le_mul_of_nonneg_left
              (roDictInversion_pointwise_hit_le (μ n) (input n) (A n) hB hw H' y₀) zero_le) zero_le
      _ = ((q + 1 : ℕ) : ℝ≥0∞) * B_x +
            ∑' y₀ : Y n, (uniformOfFintype (Y n)) y₀ *
              ((uniformOfFintype (X n → Y n)).map fun H' =>
                decide (H' (input n ((A n y₀).evalPure H')) = y₀)) true :=
          roDictInversion_sum_rhs_eq (input n) (A n) (((q + 1 : ℕ) : ℝ≥0∞) * B_x)
      _ ≤ ((q + 1 : ℕ) : ℝ≥0∞) * B_x +
            ∑' y₀ : Y n, (uniformOfFintype (Y n)) y₀ *
              (((q + 1 : ℕ) : ℝ≥0∞) / Fintype.card (Y n)) := by
          gcongr with y₀
          exact eager_evalPure_hit_target_le (input n) y₀ (A n y₀) q (hw y₀)
      _ = ((((q + 1 : ℕ) : ℝ≥0) * B_x +
            ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          simp [ENNReal.coe_div, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hrhs).trans_eq (ENNReal.toNNReal_coe _)

/-- Random-oracle inversion upper bound in `Game.SuccWithin` for deterministic oracle adversaries
satisfying `WithinDictQueries`. -/
theorem roDictInversionGame_succWithin {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n) (B_x : ℕ → ℝ≥0)
    (hB : ∀ n, ∀ x : X n, (μ n).toOuterMeasure {pw | input n pw = x} ≤ B_x n) :
    Game.SuccWithin (roDictInversionGame (P := P) (X := X) (Y := Y) μ input)
      (WithinDictQueries (P := P) (X := X) (Y := Y))
      (fun n q => ((q + 1 : ℕ) : ℝ≥0) * B_x n +
        ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0)) :=
  fun n q _ hw => succProbability_roDictInversionGame_le μ input _ n q (B_x n) (hB n) hw

end RandomOracleBound

end Cslib.Crypto
