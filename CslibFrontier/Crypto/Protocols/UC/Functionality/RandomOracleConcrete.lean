/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle

/-!
# Concrete Security for the UC Local Random Oracle (`fro` / `froDyadic`)

This module derives concrete guessing, list-hit, domain-separation, adaptive multi-query, and
cache-consistency theorems in `Game.SuccWithin` for `fro` and `froDyadic` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean`, instantiated in the
static-corruption UC execution model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.roFreshListGame` and
  `Cslib.Crypto.Protocols.UC.roFreshGuessGame`: fresh-query list-hit and single-target guessing
  games over `froDyadic`.
* `Cslib.Crypto.Protocols.UC.roDomainSepGame`: unguarded domain-separated challenge game where the
  environment and dummy adversary never touch the challenge query.
* `Cslib.Crypto.Protocols.UC.ROAdaptiveAdv`, `Cslib.Crypto.Protocols.UC.roAdaptiveLoop`, and
  `Cslib.Crypto.Protocols.UC.roAdaptiveListGame`: `Q`-round adaptive fresh-query list-guessing
  experiment.
* `Cslib.Crypto.Protocols.UC.roFixedZeroGuessAdv` and
  `Cslib.Crypto.Protocols.UC.roRepeatCheatAdv`: sharpness witnesses achieving exact probability
  `(2 ^ bits κ)⁻¹` on fresh guessing and `1` on unguarded repeat queries.

## Main results

* `Cslib.Crypto.Protocols.UC.froDyadic_freshList_succWithin` and
  `Cslib.Crypto.Protocols.UC.froDyadic_freshGuess_succWithin`: fresh-query bounds `L / 2 ^ bits κ`
  and `(2 ^ bits κ)⁻¹` over arbitrary `Within` in `Game.SuccWithin`.
* `Cslib.Crypto.Protocols.UC.froDyadic_domainSep_succWithin`: unguarded `(2 ^ bits κ)⁻¹` bound
  when all party and backdoor queries avoid the challenge query `qStar`.
* `Cslib.Crypto.Protocols.UC.froDyadic_adaptiveList_succWithin`: adaptive `Q`-round bound
  `(Q * L) / 2 ^ bits κ` in `Game.SuccWithin`.
* `Cslib.Crypto.Protocols.UC.exec_fro_repeat_eq`: two consecutive honest queries to the same key
  produce equal distributions whether answered twice by `fro` or once and duplicated.
* `Cslib.Crypto.Protocols.UC.not_froDyadic_freshGuess_succWithin_lt` and
  `Cslib.Crypto.Protocols.UC.not_froDyadic_unguardedGuess_succWithin_lt`: matching exact
  sharpness refutations below `(2 ^ bits κ)⁻¹` (fresh) and below `1` (unguarded repeat).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background on local random oracles.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

/-! ### Helper probability and invariant lemmas -/

private theorem succProbability_bind_le_of_support {α : Type*} (p : PMF α) (f : α → Game)
    {c : ℝ≥0} (h : ∀ x ∈ p.support, Game.succProbability (f x) ≤ c) :
    Game.succProbability (p.bind f) ≤ c := by
  have h1 : (p.bind f) true ≤ (c : ℝ≥0∞) := by
    rw [PMF.bind_apply]
    calc (∑' x, p x * f x true)
        ≤ ∑' x, p x * (c : ℝ≥0∞) := tsum_le_tsum fun x => by
            by_cases hx : x ∈ p.support
            · gcongr
              have hfx := ENNReal.coe_mono (h x hx)
              simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
                using hfx
            · rw [(PMF.apply_eq_zero_iff p x).mpr hx, zero_mul, zero_mul]
      _ = (c : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono ENNReal.coe_ne_top h1

private theorem eval_froDyadic_fresh_mem_list_le {Query : Type} [BEq Query]
    (bits : ℕ → ℕ) (L : ℕ) (κ : ℕ) (q : Query) (keys : List ℕ)
    {s : RandomOracleState Query ℕ} (hsec : s.secParam = κ) (hmiss : s.cache.lookup q = none) :
    ((ProbComp.eval (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run s).bind
        fun v => pure (decide (v.1 ∈ keys.take L)))) true).toNNReal ≤
      (L : ℝ≥0) / (2 : ℝ≥0) ^ bits κ := by
  have hrun :
      ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run s) =
        dyadicSample bits κ >>= fun v => pure (v, { s with cache := (q, v) :: s.cache }) := by
    simp only [evalRandomOracle, StateT.run, hsec, memoize_of_none _ _ _ hmiss, bind_assoc,
      pure_bind]
  simp only [PFunctor.FreeM.bind_eq_bind]
  rw [hrun, bind_assoc, ProbComp.eval_bind]
  have hbound :
      ((dyadicSample bits κ).eval.bind fun v =>
          (pure (decide (v ∈ keys.take L)) : ProbComp Bool).eval) true ≤
        (keys.take L).length * ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
    simp only [ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
    have houter := toOuterMeasure_dyadicSample_mem_list_le bits κ (keys.take L)
    rw [PMF.toOuterMeasure_apply] at houter
    refine (tsum_le_tsum fun v => ?_).trans houter
    by_cases hv : v ∈ keys.take L
    · simp [Set.indicator, hv]
    · simp [Set.indicator, hv]
  have htot :
      ((dyadicSample bits κ).eval.bind fun v =>
          (pure (decide (v ∈ keys.take L)) : ProbComp Bool).eval) true ≤
        ((L : ℝ≥0) / (2 : ℝ≥0) ^ bits κ : ℝ≥0) := by
    refine hbound.trans ?_
    calc ((keys.take L).length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ bits κ)⁻¹
        ≤ (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
          gcongr
          exact Nat.cast_le.mpr (List.length_take_le L keys)
      _ = ((L : ℝ≥0) / (2 : ℝ≥0) ^ bits κ : ℝ≥0) := by
          rw [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_inv (by positivity), ENNReal.coe_natCast,
            ENNReal.coe_pow, ENNReal.coe_ofNat]
  simpa only [pure_bind, ProbComp.eval_pure, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono ENNReal.coe_ne_top htot

private theorem eval_dyadicSample_zero_apply (bits : ℕ → ℕ) (κ : ℕ) :
    ((dyadicSample bits κ).eval 0).toNNReal = ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
  have h := eval_dyadicSample_apply bits κ 0
  have hpos : 0 < 2 ^ bits κ := Nat.two_pow_pos (bits κ)
  simp only [hpos, ↓reduceIte] at h
  rw [h]
  have hinv : ((2 : ℝ≥0∞) ^ bits κ)⁻¹ = (((2 : ℝ≥0) ^ bits κ)⁻¹ : ℝ≥0) := by
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hinv, ENNReal.toNNReal_coe]

private theorem mem_support_corruptRouter_fro_secParam {n : ℕ} {Query Value α : Type}
    [BEq Query] [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) (C : Finset (Fin n))
    (κ : ℕ)
    (prog : ProbOracleComp
      (protocolSpec n Query Value (RoutedNetQ n Query Query) (RoutedNetR Value Value)) α)
    {s₀ : (corruptRouter C ((fro n sample).toProtocol κ C)).State} (hsec : s₀.secParam = κ)
    {x : α × (corruptRouter C ((fro n sample).toProtocol κ C)).State}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fro n sample).toProtocol κ C)).runFrom prog s₀)).support) :
    x.2.secParam = κ := by
  let P := (fro n sample).toProtocol κ C
  refine corruptRouter_invariant_of_mem_support_runFrom C P
    (fun a b => a.secParam = κ → b.secParam = κ) (fun _ h => h) (fun h12 h23 h => h23 (h12 h))
    (fun q₀ s r hr => by
      rcases q₀ with ⟨_, inp₀⟩ | q₀
      · dsimp only [P, IdealFunctionality.toProtocol, fro, StateT.run] at hr
        rw [Machine.closeEval_sample] at hr
        erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
        rcases hr with ⟨⟨_, _⟩, hv, heq⟩
        erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at heq
        cases heq
        exact fun h => (evalRandomOracle_secParam_eq sample inp₀ s hv).trans h
      · dsimp only [P, IdealFunctionality.toProtocol, fro, StateT.run] at hr
        erw [Machine.closeEval_sample] at hr
        exact fun h => (evalRandomOracle_secParam_eq sample q₀ s hr).trans h)
    prog s₀ hx hsec

private theorem mem_support_execMachine_fro_secParam {n : ℕ} {Query Value AdvQ AdvR α : Type}
    [BEq Query] [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (A : ExecAdversary n Query Value Query Value AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n Query Value AdvQ AdvR) α)
    {st₀ : (execMachine (fro n sample).toProtocol A κ C).State} (hsec : st₀.2.secParam = κ)
    {x : α × (execMachine (fro n sample).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval
      ((execMachine (fro n sample).toProtocol A κ C).runFrom prog st₀)).support) :
    x.2.2.secParam = κ := by
  let F := fro n sample
  let P := F.toProtocol κ C
  let M := execMachine F.toProtocol A κ C
  let Rel : M.State → M.State → Prop := fun st₁ st₂ => st₁.2.secParam = κ → st₂.2.secParam = κ
  refine Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True) Rel
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    st₀ hx (fun q st₁ y _ hy => ?_) hsec
  rcases q with ⟨i, inp⟩ | bq
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem F.toProtocol A κ C hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      subst hy; exact fun h => h
    · erw [execMachine_handle_inl_of_notMem F.toProtocol A κ C hi] at hy
      rw [Machine.mem_support_closeEval_map] at hy
      rcases hy with ⟨r, hr, rfl⟩
      dsimp only [F, IdealFunctionality.toProtocol, fro, StateT.run] at hr
      erw [Machine.closeEval_sample] at hr
      erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨⟨v, s''⟩, hv, heq⟩
      erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at heq
      cases heq
      exact fun h => (evalRandomOracle_secParam_eq sample inp st₁.2 hv).trans h
  · erw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at hy
    rcases hy with ⟨⟨⟨_, _⟩, _⟩, hr, rfl⟩
    exact fun h => mem_support_corruptRouter_fro_secParam sample C κ
      (liftNet (((A κ C).handle bq).run st₁.1)) h hr

private theorem froDyadic_init_secParam {n : ℕ} {Query AdvQ AdvR : Type} [BEq Query]
    [LawfulBEq Query] (bits : ℕ → ℕ) (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR)
    (C : Finset (Fin n)) (κ : ℕ)
    {st₀ : (execMachine (froDyadic n Query bits).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (froDyadic n Query bits).toProtocol A κ C).init.eval.support) :
    st₀.2.secParam = κ := by
  rcases st₀ with ⟨sA₀, sP₀⟩
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, froDyadic, fro] at hst₀
  erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hst₀
  rcases hst₀ with ⟨_, hsP, hrest⟩
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsP
  subst hsP
  erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrest
  rcases hrest with ⟨_, _, heq⟩
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at heq
  cases heq
  rfl

/-! ### Fresh list-hit and single-guess UC games -/

/-- Fresh-query list-guessing UC game over `froDyadic`: runs `adv κ z` against
`(froDyadic n Query bits, A, C)` to obtain `(q, keys)`, requires `q` not to appear in the
oracle cache (`s.cache.lookup q = none`), evaluates `froDyadic` at `q`, and accepts iff the output
lies in `keys.take L`. -/
noncomputable def roFreshListGame {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool) (L : ℕ)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × List ℕ))
    (κ : ℕ) : Game :=
  let M := execMachine (froDyadic n Query bits).toProtocol A κ C
  (Machine.closeProgram do
    let s₀ ← ProbOracleComp.sample M.init
    let ((q, keys), st₁) ← M.runFrom (adv κ z) s₀
    match st₁.2.cache.lookup q with
    | some _ => return false
    | none =>
      let (v, _) ← ProbOracleComp.sample
        ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run st₁.2)
      return decide (v ∈ keys.take L)).eval

/-- Single-target specialization of `roFreshListGame`: `adv` outputs `(q, guess)` and succeeds iff
`q` is uncached and evaluates to `guess`. -/
noncomputable def roFreshGuessGame {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × ℕ))
    (κ : ℕ) : Game :=
  roFreshListGame Query bits A C z 1 (fun κ' z' => do
    let (q, y) ← adv κ' z'
    return (q, [y])) κ

/-- Any fresh-query list predictor outputting candidate values hits a fresh `froDyadic` output with
probability at most `L / 2 ^ bits κ` in `Game.SuccWithin`, uniformly over arbitrary `Within`. -/
theorem froDyadic_freshList_succWithin {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR Resource : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool) (L : ℕ)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × List ℕ)) → Prop) :
    Game.SuccWithin (roFreshListGame Query bits A C z L) Within
      (fun κ _ => (L : ℝ≥0) / (2 : ℝ≥0) ^ bits κ) := by
  intro κ _ adv _
  let F := froDyadic n Query bits
  let M := execMachine F.toProtocol A κ C
  let stage1 : ProbComp ((Query × List ℕ) × M.State) := Machine.closeProgram do
    let s₀ ← ProbOracleComp.sample M.init
    M.runFrom (adv κ z) s₀
  let stage2 : ((Query × List ℕ) × M.State) → Game := fun x =>
    match x.2.2.cache.lookup x.1.1 with
    | some _ => PMF.pure false
    | none =>
      ProbComp.eval (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') x.1.1).run x.2.2).bind
        fun v => pure (decide (v.1 ∈ x.1.2.take L)))
  have hgame : roFreshListGame Query bits A C z L adv κ = stage1.eval.bind stage2 := by
    dsimp only [roFreshListGame]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    dsimp only [stage1]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
      PMF.bind_bind]
    simp only [Machine.closeProgram_bind, ProbComp.eval_bind]
    congr 1
    funext s₀
    congr 1
    funext ⟨⟨q, keys⟩, st₁⟩
    cases hlu : st₁.2.cache.lookup q <;>
      simp [stage2, hlu, ProbComp.eval_pure, Machine.closeProgram_sample,
        Machine.closeProgram_pure, PFunctor.FreeM.bind_eq_bind]
  rw [hgame]
  refine succProbability_bind_le_of_support stage1.eval stage2 fun x hx => ?_
  rcases x with ⟨⟨q, keys⟩, st₁⟩
  have hsec : st₁.2.secParam = κ := by
    simp only [stage1, Machine.closeProgram_bind, Machine.closeProgram_sample,
      ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
    rcases hx with ⟨st₀, hs₀, hx'⟩
    exact mem_support_execMachine_fro_secParam _ A κ C (adv κ z)
      (froDyadic_init_secParam bits A C κ hs₀) hx'
  dsimp only [stage2]
  cases hmiss : st₁.2.cache.lookup q with
  | some _ => simp [Game.succProbability]
  | none =>
    exact eval_froDyadic_fresh_mem_list_le bits L κ q keys hsec hmiss

/-- Fresh single-target prediction against `froDyadic` succeeds with probability at most
`(2 ^ bits κ)⁻¹` in `Game.SuccWithin`, uniformly over arbitrary `Within`. -/
theorem froDyadic_freshGuess_succWithin {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR Resource : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × ℕ)) → Prop) :
    Game.SuccWithin (roFreshGuessGame Query bits A C z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ bits κ)⁻¹) := by
  intro κ _ adv _
  have h := froDyadic_freshList_succWithin Query bits A C z 1
    (fun (_ : ℕ) (_ : Unit) prog =>
      ∃ a : ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × ℕ),
        prog = fun k zz => (do let (q, y) ← a k zz; return (q, [y])))
    κ () _ ⟨adv, rfl⟩
  simpa only [roFreshGuessGame, Nat.cast_one, one_div] using h

/-! ### Domain-separated (unguarded) UC unpredictability -/

/-- Query predicate ensuring a program on the dummy-adversary execution interface never touches
`qStar` through any party port or routed backdoor query. -/
def QueriesAvoid {n : ℕ} {Query α : Type} (qStar : Query)
    (prog : ProbOracleComp (execSpec n Query ℕ (RoutedNetQ n Query Query) (RoutedNetR ℕ ℕ)) α) :
    Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun
    (q : (Fin n × Query) ⊕ RoutedNetQ n Query Query) => match q with
      | Sum.inl ⟨_, q'⟩ => q' ≠ qStar
      | Sum.inr (Sum.inl ⟨_, q'⟩) => q' ≠ qStar
      | Sum.inr (Sum.inr q') => q' ≠ qStar) prog

private theorem evalRandomOracle_lookup_none_of_ne {Query Value : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) {q' qStar : Query} (hne : q' ≠ qStar)
    {s₀ : RandomOracleState Query Value} (hm₀ : s₀.cache.lookup qStar = none)
    {v : Value} {s₁ : RandomOracleState Query Value}
    (hr : (v, s₁) ∈ ((evalRandomOracle sample q').run s₀).eval.support) :
    s₁.cache.lookup qStar = none := by
  rw [eval_evalRandomOracle, PMF.mem_support_map_iff] at hr
  rcases hr with ⟨⟨v', c'⟩, hc', heq⟩
  cases heq
  cases hc : s₀.cache.lookup q' with
  | some _ =>
    rw [memoize_of_some _ _ _ _ hc] at hc'
    erw [PMF.mem_support_pure_iff] at hc'
    cases hc'; exact hm₀
  | none =>
    rw [memoize_of_none _ _ _ hc] at hc'
    erw [PMF.mem_support_bind_iff] at hc'
    rcases hc' with ⟨_, _, hc''⟩
    erw [PMF.mem_support_pure_iff] at hc''
    cases hc''
    dsimp only [List.lookup]
    by_cases hqq : qStar == q'
    · exact absurd (beq_iff_eq.mp hqq).symm hne
    · simp [hqq, hm₀]

private theorem fro_cache_lookup_none_of_queriesAvoid {n : ℕ} {Query Value α : Type}
    [BEq Query] [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) (qStar : Query)
    (C : Finset (Fin n)) (κ : ℕ)
    (prog : ProbOracleComp
      (execSpec n Query Value (RoutedNetQ n Query Query) (RoutedNetR Value Value)) α)
    (havoid : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun
      (q : (Fin n × Query) ⊕ RoutedNetQ n Query Query) => match q with
        | Sum.inl ⟨_, q'⟩ => q' ≠ qStar
        | Sum.inr (Sum.inl ⟨_, q'⟩) => q' ≠ qStar
        | Sum.inr (Sum.inr q') => q' ≠ qStar) prog)
    {s : RandomOracleState Query Value} (hmiss : s.cache.lookup qStar = none)
    {x : α × (corruptRouter C ((fro n sample).toProtocol κ C)).State}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fro n sample).toProtocol κ C)).runFrom prog s)).support) :
    x.2.cache.lookup qStar = none := by
  let P := (fro n sample).toProtocol κ C
  let InvQ : (Fin n × Query) ⊕ RoutedNetQ n Query Query → Prop := fun q => match q with
    | Sum.inl ⟨_, q'⟩ => q' ≠ qStar
    | Sum.inr (Sum.inl ⟨_, q'⟩) => q' ≠ qStar
    | Sum.inr (Sum.inr q') => q' ≠ qStar
  let Rel : RandomOracleState Query Value → RandomOracleState Query Value → Prop :=
    fun s₁ s₂ => s₁.cache.lookup qStar = none → s₂.cache.lookup qStar = none
  refine Machine.mem_support_closeEval_runFrom_invariant (corruptRouter C P) InvQ Rel
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) prog havoid s hx ?_ hmiss
  intro q s' y hq hy hm
  rcases q with ⟨i, q'⟩ | ⟨⟨i, q'⟩ | q'⟩
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inl_of_mem C P hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      subst hy; exact hm
    · erw [corruptRouter_handle_inl_of_notMem C P hi] at hy
      dsimp only [P, IdealFunctionality.toProtocol, fro, StateT.run] at hy
      erw [Machine.closeEval_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨⟨v, s₁⟩, hr, heq⟩
      erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at heq
      cases heq
      exact evalRandomOracle_lookup_none_of_ne sample hq hm hr
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inr_inl_of_mem C P hi, StateT.run_map,
        Machine.mem_support_closeEval_map] at hy
      rcases hy with ⟨r, hr, rfl⟩
      dsimp only [P, IdealFunctionality.toProtocol, fro, StateT.run] at hr
      erw [Machine.closeEval_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨⟨v, s₁⟩, hr', heq⟩
      erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at heq
      cases heq
      exact evalRandomOracle_lookup_none_of_ne sample hq hm hr'
    · erw [corruptRouter_handle_inr_inl_of_notMem C P hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      subst hy; exact hm
  · erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.mem_support_closeEval_map] at hy
    rcases hy with ⟨r, hr, rfl⟩
    dsimp only [P, IdealFunctionality.toProtocol, fro, StateT.run] at hr
    erw [Machine.closeEval_sample] at hr
    exact evalRandomOracle_lookup_none_of_ne sample hq hm hr

/-- Unguarded domain-separated challenge game: `adv` predicts a value `y : ℕ`, honest party
`i₀ ∉ C` queries `froDyadic` at `qStar`, and the game succeeds iff the response equals `y`. -/
noncomputable def roDomainSepGame {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) (C : Finset (Fin n)) (i₀ : Fin n) (qStar : Query) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp
      (execSpec n Query ℕ (RoutedNetQ n Query Query) (RoutedNetR ℕ ℕ)) ℕ)
    (κ : ℕ) : Game :=
  (exec (froDyadic n Query bits).toProtocol (dummyAdversary n _ _) C
    (fun κ' z' => do
      let y ← adv κ' z'
      let v? ← queryParty i₀ qStar
      return decide (v? = some y))
    κ z).eval

/-- Any predictor whose queries never touch `qStar` (`QueriesAvoid qStar`) wins `roDomainSepGame`
against `froDyadic` with probability at most `(2 ^ bits κ)⁻¹` over arbitrary `Within` that
implies `QueriesAvoid qStar`. -/
theorem froDyadic_domainSep_succWithin {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {Resource : Type*} (bits : ℕ → ℕ) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (qStar : Query) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (execSpec n Query ℕ (RoutedNetQ n Query Query) (RoutedNetR ℕ ℕ)) ℕ) → Prop)
    (havoid : ∀ κ r adv, Within κ r adv → QueriesAvoid qStar (adv κ z)) :
    Game.SuccWithin (roDomainSepGame Query bits C i₀ qStar z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ bits κ)⁻¹) := by
  intro κ r adv hW
  let F := froDyadic n Query bits
  let R := corruptRouter C (F.toProtocol κ C)
  let stage1 : ProbComp (ℕ × R.State) :=
    Machine.closeProgram (R.runFrom (adv κ z)
      (({ secParam := κ, cache := [] } : RandomOracleState Query ℕ) : R.State))
  let stage2 : (ℕ × R.State) → Game := fun ⟨y, s⟩ =>
    ProbComp.eval (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') qStar).run s) >>=
      fun v => pure (decide (some v.1 = some y)))
  have hgame : roDomainSepGame Query bits C i₀ qStar z adv κ = stage1.eval.bind stage2 := by
    have hstep (s : R.State) :
        Machine.closeProgram (Prod.fst <$> R.runFrom (do
            let y ← adv κ z
            let v? ← queryParty i₀ qStar
            return decide (v? = some y)) s) =
          Machine.closeProgram (R.runFrom (adv κ z) s) >>= fun (y, s') =>
            ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') qStar).run s') >>= fun v =>
              pure (decide (some v.1 = some y)) := by
      rw [Machine.runFrom_bind, map_bind, Machine.closeProgram_bind]
      congr 1
      funext ⟨y, s'⟩
      dsimp only [queryParty]
      rw [Machine.runFrom_bind, map_bind, Machine.closeProgram_bind]
      erw [Machine.runFrom_query]
      rw [corruptRouter_handle_inl_of_notMem C _ hi₀]
      simp only [R, IdealFunctionality.toProtocol, F, froDyadic, fro, StateT.run_bind,
        StateT.run_pure, StateT.run]
      erw [Machine.closeProgram_sample, bind_assoc]
      refine bind_congr fun v => ?_
      erw [pure_bind, Machine.runFrom_pure, map_pure, Machine.closeProgram_pure]
    rw [roDomainSepGame, exec_dummyAdversary, Machine.run, Machine.link,
      Machine.closeProgram_bind, Machine.closeProgram_sample]
    have hstep' : (fun s : R.State => Machine.closeProgram (Prod.fst <$> R.runFrom (do
        let y ← adv κ z
        let v? ← queryParty i₀ qStar
        return decide (v? = some y)) s)) = _ := funext hstep
    change ProbComp.eval (R.init >>= fun s => Machine.closeProgram (Prod.fst <$> R.runFrom (do
        let y ← adv κ z
        let v? ← queryParty i₀ qStar
        return decide (v? = some y)) s)) = _
    rw [hstep']
    dsimp only [R, corruptRouter, IdealFunctionality.toProtocol, F, froDyadic, fro]
    rw [pure_bind, ProbComp.eval_bind]
    rfl
  rw [hgame]
  refine succProbability_bind_le_of_support stage1.eval stage2 fun ⟨y, s⟩ hx => ?_
  have hx' : (y, s) ∈ (Machine.closeEval (R.runFrom (adv κ z)
      (({ secParam := κ, cache := [] } : RandomOracleState Query ℕ) : R.State))).support := by
    dsimp only [stage1, Machine.closeEval] at hx ⊢
    exact hx
  have hmiss := fro_cache_lookup_none_of_queriesAvoid (fun κ' _ => dyadicSample bits κ') qStar C κ
    (adv κ z) (havoid κ r adv hW) rfl hx'
  have hsec : (s : RandomOracleState Query ℕ).secParam = κ := by
    have htmp : (y, s).2.secParam = κ :=
      mem_support_corruptRouter_fro_secParam (fun κ' _ => dyadicSample bits κ') C κ
        (adv κ z) rfl hx'
    exact htmp
  have hle := eval_froDyadic_fresh_mem_list_le bits 1 κ qStar [y] hsec hmiss
  simpa only [stage2, Nat.cast_one, one_div, Option.some.injEq, List.take_succ_cons,
    List.take_zero, List.mem_singleton, PFunctor.FreeM.bind_eq_bind] using hle

/-! ### Adaptive multi-query fresh list-hit bound -/

/-- Adaptive multi-round oracle predictor with carried internal state `State`. -/
structure ROAdaptiveAdv (n : ℕ) (Query AdvQ AdvR : Type) : Type 1 where
  /-- Internal predictor state type. -/
  State : Type
  /-- Initial state as a function of security parameter and auxiliary input. -/
  init : ℕ → List Bool → State
  /-- One adaptive interaction step returning either `none` (halt) or `(nextState, q, keys)`. -/
  step : ℕ → List Bool → State →
    ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Option (State × Query × List ℕ))

/-- Recursive `k`-step adaptive loop over `froDyadic`. -/
noncomputable def roAdaptiveLoop {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (L κ : ℕ) (adv : ROAdaptiveAdv n Query AdvQ AdvR) :
    ℕ → adv.State → (execMachine (froDyadic n Query bits).toProtocol A κ C).State → Game
  | 0, _, _ => PMF.pure false
  | k + 1, stAdv, stM =>
    ((Machine.closeProgram
        ((execMachine (froDyadic n Query bits).toProtocol A κ C).runFrom
          (adv.step κ z stAdv) stM)).eval).bind fun ⟨res, stM₁⟩ =>
      match res with
      | none => PMF.pure false
      | some (stAdv', q, keys) =>
        match stM₁.2.cache.lookup q with
        | some _ => roAdaptiveLoop Query bits A C z L κ adv k stAdv' stM₁
        | none =>
          (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run stM₁.2).eval).bind
            fun (v, sP') =>
              if v ∈ keys.take L then PMF.pure true
              else roAdaptiveLoop Query bits A C z L κ adv k stAdv' (stM₁.1, sP')

/-- Evaluated `Q`-round adaptive fresh list-guessing game against `froDyadic`. -/
noncomputable def roAdaptiveListGame {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (Q L : ℕ) (adv : ROAdaptiveAdv n Query AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine (froDyadic n Query bits).toProtocol A κ C).init.eval).bind fun st₀ =>
    roAdaptiveLoop Query bits A C z L κ adv Q (adv.init κ z) st₀

private theorem succProbability_bind_ite_pure_true_le {α : Type*} (p : PMF α) (hit : α → Bool)
    (tail : α → Game) {c₁ c₂ : ℝ≥0}
    (h1 : Game.succProbability (p.bind fun x => PMF.pure (hit x)) ≤ c₁)
    (h2 : ∀ x ∈ p.support, Game.succProbability (tail x) ≤ c₂) :
    Game.succProbability (p.bind fun x => if hit x then PMF.pure true else tail x) ≤ c₁ + c₂ := by
  have hterm :
      ((p.bind fun x => if hit x then PMF.pure true else tail x) true) ≤
        ((p.bind fun x => PMF.pure (hit x)) true) + (c₂ : ℝ≥0∞) := by
    simp only [PMF.bind_apply, PMF.pure_apply]
    have hpt :
        (∑' x, p x * (if hit x then PMF.pure true else tail x) true) ≤
          ∑' x, (p x * (if true = hit x then (1 : ℝ≥0∞) else 0) + p x * (c₂ : ℝ≥0∞)) := by
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ p.support
      · rw [← mul_add]
        gcongr
        cases hhit : hit x
        · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add]
          have hx2 := ENNReal.coe_mono (h2 x hx)
          simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hx2
        · simp only [↓reduceIte, PMF.pure_apply]
          exact le_self_add
      · have hp0 : p x = 0 := (PMF.apply_eq_zero_iff p x).mpr hx
        simp only [hp0, zero_mul, add_zero, le_refl]
    have hsum :
        (∑' x, (p x * (if true = hit x then (1 : ℝ≥0∞) else 0) + p x * (c₂ : ℝ≥0∞))) =
          (∑' x, p x * (if true = hit x then (1 : ℝ≥0∞) else 0)) + ∑' x, p x * (c₂ : ℝ≥0∞) :=
      Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    exact hpt.trans_eq (by
      rw [hsum, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
      congr 1
      exact tsum_congr fun x => by split_ifs <;> rfl)
  have hle :
      (p.bind fun x => if hit x then PMF.pure true else tail x) true ≤
        ((Game.succProbability (p.bind fun x => PMF.pure (hit x)) + c₂ : ℝ≥0) : ℝ≥0∞) := by
    refine hterm.trans_eq ?_
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  have hnn : Game.succProbability (p.bind fun x => if hit x then PMF.pure true else tail x) ≤
      Game.succProbability (p.bind fun x => PMF.pure (hit x)) + c₂ := by
    simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
  exact hnn.trans (add_le_add h1 le_rfl)

private theorem succProbability_roAdaptiveLoop_le {n : ℕ} (Query : Type) [BEq Query]
    [LawfulBEq Query] {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (L κ : ℕ) (adv : ROAdaptiveAdv n Query AdvQ AdvR) :
    ∀ k stAdv stM, stM.2.secParam = κ →
      Game.succProbability (roAdaptiveLoop Query bits A C z L κ adv k stAdv stM) ≤
        ((k * L : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ bits κ
  | 0, _, _, _ => by simp [roAdaptiveLoop, Game.succProbability]
  | k + 1, stAdv, stM, hsec => by
    dsimp only [roAdaptiveLoop]
    refine succProbability_bind_le_of_support _ _ fun ⟨res, stM₁⟩ hx => ?_
    have hx' : (res, stM₁) ∈ (Machine.closeEval
        ((execMachine (froDyadic n Query bits).toProtocol A κ C).runFrom
          (adv.step κ z stAdv) stM)).support := hx
    have hsec₁ : stM₁.2.secParam = κ :=
      mem_support_execMachine_fro_secParam _ A κ C (adv.step κ z stAdv) hsec hx'
    cases res with
    | none => simp [Game.succProbability]
    | some val =>
      rcases val with ⟨stAdv', q, keys⟩
      dsimp only
      cases hmiss : stM₁.2.cache.lookup q with
      | some _ =>
        refine (succProbability_roAdaptiveLoop_le Query bits A C z L κ adv k stAdv' stM₁
          hsec₁).trans ?_
        gcongr
        exact Nat.le_succ k
      | none =>
        have hstep1 :
            Game.succProbability
              ((((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run stM₁.2).eval).bind
                fun p => PMF.pure (decide (p.1 ∈ keys.take L))) ≤
              (L : ℝ≥0) / (2 : ℝ≥0) ^ bits κ := by
          have hraw := eval_froDyadic_fresh_mem_list_le bits L κ q keys hsec₁ hmiss
          simpa only [Game.succProbability, ProbComp.eval_bind, ProbComp.eval_pure,
            PFunctor.FreeM.bind_eq_bind] using hraw
        have hstep2 : ∀ p ∈ ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run
              stM₁.2).eval.support,
            Game.succProbability
              (roAdaptiveLoop Query bits A C z L κ adv k stAdv' (stM₁.1, p.2)) ≤
              ((k * L : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ bits κ := fun p hp =>
          succProbability_roAdaptiveLoop_le Query bits A C z L κ adv k stAdv' (stM₁.1, p.2)
            ((evalRandomOracle_secParam_eq (fun κ' _ => dyadicSample bits κ') q stM₁.2 hp).trans
              hsec₁)
        have hsum := succProbability_bind_ite_pure_true_le
          (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run stM₁.2).eval)
          (fun p => decide (p.1 ∈ keys.take L))
          (fun p => roAdaptiveLoop Query bits A C z L κ adv k stAdv' (stM₁.1, p.2))
          hstep1 hstep2
        simpa only [decide_eq_true_eq, Nat.add_mul, one_mul, Nat.cast_add, add_div, add_comm]
          using hsum

/-- Adaptive `Q`-round fresh list guessing against `froDyadic` succeeds with probability at most
`(Q * L) / 2 ^ bits κ` in `Game.SuccWithin`, uniformly over arbitrary `Within`. -/
theorem froDyadic_adaptiveList_succWithin {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR Resource : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (Q L : ℕ) (Within : ℕ → Resource → ROAdaptiveAdv n Query AdvQ AdvR → Prop) :
    Game.SuccWithin (roAdaptiveListGame Query bits A C z Q L) Within
      (fun κ _ => ((Q * L : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ bits κ) := by
  intro κ _ adv _
  refine succProbability_bind_le_of_support _ _ fun st₀ hst₀ => ?_
  exact succProbability_roAdaptiveLoop_le Query bits A C z L κ adv Q (adv.init κ z) st₀
    (froDyadic_init_secParam bits A C κ hst₀)

/-! ### UC consistency invariance for `fro` -/

/-- Querying the same input `q` twice consecutively at an honest party `i₀ ∉ C` yields the exact
same UC execution distribution (for any post-processing `cont`) as querying `q` once and passing
`(v, v)` to `cont`. -/
theorem exec_fro_repeat_eq {n : ℕ} {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (q : Query) (cont : Option Value × Option Value → ProbComp Bool) (κ : ℕ) (z : List Bool) :
    exec (fro n sample).toProtocol (dummyAdversary n _ _) C
        (fun _ _ => do
          let v₁ ← queryParty i₀ q
          let v₂ ← queryParty i₀ q
          ProbOracleComp.sample (cont (v₁, v₂))) κ z =
      exec (fro n sample).toProtocol (dummyAdversary n _ _) C
        (fun _ _ => do
          let v ← queryParty i₀ q
          ProbOracleComp.sample (cont (v, v))) κ z := by
  have hrun (q' : Query) (s : (corruptRouter C ((fro n sample).toProtocol κ C)).State) :
      Machine.closeProgram (Prod.fst <$>
        (corruptRouter C ((fro n sample).toProtocol κ C)).runFrom (do
          let v₁ ← queryParty i₀ q'
          let v₂ ← queryParty i₀ q'
          ProbOracleComp.sample (cont (v₁, v₂))) s) =
        ((evalRandomOracle sample q').run s >>= fun x =>
          (evalRandomOracle sample q').run x.2 >>= fun y =>
            cont (some x.1, some y.1)) := by
    dsimp only [queryParty]
    rw [Machine.runFrom_bind, map_bind, Machine.closeProgram_bind]
    erw [Machine.runFrom_query]
    rw [corruptRouter_handle_inl_of_notMem C _ hi₀]
    simp only [IdealFunctionality.toProtocol, fro, StateT.run_bind, StateT.run_pure, StateT.run]
    erw [Machine.closeProgram_sample, bind_assoc]
    congr 1
    funext x
    erw [pure_bind]
    dsimp only
    erw [Machine.runFrom_bind, map_bind, Machine.closeProgram_bind, Machine.runFrom_query]
    rw [corruptRouter_handle_inl_of_notMem C _ hi₀]
    dsimp only [StateT.run]
    erw [Machine.closeProgram_sample, bind_assoc]
    refine bind_congr fun y => ?_
    erw [pure_bind, Machine.runFrom_sample, Functor.map_map]
    dsimp only [Function.comp_def]
    erw [id_map, Machine.closeProgram_sample]
  have hrun1 (q' : Query) (s : (corruptRouter C ((fro n sample).toProtocol κ C)).State) :
      Machine.closeProgram (Prod.fst <$>
        (corruptRouter C ((fro n sample).toProtocol κ C)).runFrom (do
          let v ← queryParty i₀ q'
          ProbOracleComp.sample (cont (v, v))) s) =
        ((evalRandomOracle sample q').run s >>= fun x => cont (some x.1, some x.1)) := by
    dsimp only [queryParty]
    rw [Machine.runFrom_bind, map_bind, Machine.closeProgram_bind]
    erw [Machine.runFrom_query]
    rw [corruptRouter_handle_inl_of_notMem C _ hi₀]
    simp only [IdealFunctionality.toProtocol, fro, StateT.run_bind, StateT.run_pure, StateT.run]
    erw [Machine.closeProgram_sample, bind_assoc]
    refine bind_congr fun x => ?_
    erw [pure_bind, Machine.runFrom_sample, Functor.map_map]
    dsimp only [Function.comp_def]
    erw [id_map, Machine.closeProgram_sample]
  rw [exec_dummyAdversary, exec_dummyAdversary, Machine.run, Machine.run, Machine.link,
    Machine.link, Machine.closeProgram_bind, Machine.closeProgram_bind, Machine.closeProgram_sample]
  simp_rw [hrun, hrun1]
  dsimp only [corruptRouter, IdealFunctionality.toProtocol, fro]
  rw [pure_bind, pure_bind]
  have hrep := evalRandomOracle_repeat sample q ({ secParam := κ, cache := [] } :
    RandomOracleState Query Value)
  have hrepBind := congrArg (fun prog => prog >>= fun x =>
    cont (some x.1.1, some x.1.2)) hrep
  simpa only [bind_assoc, pure_bind] using hrepBind

/-! ### Matching sharpness refutations (`(2 ^ bits κ)⁻¹` fresh, `1` unguarded repeat) -/

/-- Constant zero predictor querying nothing (`0` queries). -/
def roFixedZeroGuessAdv {n : ℕ} {Query AdvQ AdvR : Type} (q₀ : Query) :
    ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × ℕ) :=
  fun _ _ => pure (q₀, 0)

/-- `roFixedZeroGuessAdv` uses `0` oracle queries. -/
theorem roFixedZeroGuessAdv_queryBounded {n : ℕ} {Query AdvQ AdvR : Type} (q₀ : Query)
    (κ : ℕ) (z : List Bool) :
    (roFixedZeroGuessAdv (n := n) (AdvQ := AdvQ) (AdvR := AdvR) q₀ κ z).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `roFixedZeroGuessAdv` achieves exact success probability `(2 ^ bits κ)⁻¹` in
`roFreshGuessGame`. -/
theorem succProbability_roFixedZeroGuessAdv_eq {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (q₀ : Query) (κ : ℕ) :
    Game.succProbability
      (roFreshGuessGame Query bits A C z (roFixedZeroGuessAdv q₀) κ) =
        ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
  have hgame :
      roFreshGuessGame Query bits A C z (roFixedZeroGuessAdv q₀) κ =
        ProbComp.eval ((dyadicSample bits κ).bind fun v => pure (decide (v = 0))) := by
    dsimp only [roFreshGuessGame, roFreshListGame, roFixedZeroGuessAdv]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample]
    simp only [pure_bind, Machine.runFrom_pure]
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, froDyadic, fro]
    simp only [List.lookup_nil, bind_assoc, pure_bind, evalRandomOracle, StateT.run,
      memoize_of_none _ _ _ List.lookup_nil, List.take_succ_cons, List.take_zero,
      List.mem_singleton, Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_pure, PFunctor.FreeM.bind_eq_bind, ProbComp.eval_bind]
    exact PMF.bind_const _ _
  rw [hgame]
  have happly : ProbComp.eval ((dyadicSample bits κ).bind fun v => pure (decide (v = 0))) true =
      (dyadicSample bits κ).eval 0 := by
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
    rw [tsum_eq_single 0]
    · simp
    · intro v hv
      simp [hv]
  simpa only [Game.succProbability, happly] using eval_dyadicSample_zero_apply bits κ

/-- No concrete fresh-guessing bound strictly below `(2 ^ bits κ)⁻¹` can hold over any `Within`
admitting `roFixedZeroGuessAdv`. -/
theorem not_froDyadic_freshGuess_succWithin_lt {n : ℕ} (Query : Type) [BEq Query]
    [LawfulBEq Query] {AdvQ AdvR Resource : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (q₀ : Query)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × ℕ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ : ℕ) (r : Resource)
    (hW : Within κ r (roFixedZeroGuessAdv q₀)) (hε : ε κ r < ((2 : ℝ≥0) ^ bits κ)⁻¹) :
    ¬ Game.SuccWithin (roFreshGuessGame Query bits A C z) Within ε := by
  intro hs
  have hle := hs κ r (roFixedZeroGuessAdv q₀) hW
  rw [succProbability_roFixedZeroGuessAdv_eq Query bits A C z q₀ κ] at hle
  exact not_lt_of_ge hle hε

/-- Unguarded guessing game identical to `roFreshGuessGame` except it omits the cache-miss
check: once `adv` learns a cached value via `froDyadic`, re-outputting it wins unconditionally. -/
noncomputable def roUnguardedGuessGame {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × ℕ))
    (κ : ℕ) : Game :=
  let M := execMachine (froDyadic n Query bits).toProtocol A κ C
  (Machine.closeProgram do
    let s₀ ← ProbOracleComp.sample M.init
    let ((q, y), (_, sP₁)) ← M.runFrom (adv κ z) s₀
    let (v, _) ← ProbOracleComp.sample
      ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run sP₁)
    return decide (v = y)).eval

/-- Single-query repeat adversary: queries `i₀` at `q₀` (`1` query) and echoes the response. -/
def roRepeatCheatAdv {n : ℕ} {Query AdvQ AdvR : Type} (i₀ : Fin n) (q₀ : Query) :
    ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × ℕ) :=
  fun _ _ => do
    let v? ← queryParty i₀ q₀
    return (q₀, v?.getD 0)

/-- `roRepeatCheatAdv` uses at most `1` oracle query. -/
theorem roRepeatCheatAdv_queryBounded {n : ℕ} {Query AdvQ AdvR : Type} (i₀ : Fin n) (q₀ : Query)
    (κ : ℕ) (z : List Bool) :
    (roRepeatCheatAdv (n := n) (AdvQ := AdvQ) (AdvR := AdvR) i₀ q₀ κ z).IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.query (spec := probOracleSpec _) _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Without freshness, `roRepeatCheatAdv` wins `roUnguardedGuessGame` with exact probability `1`. -/
theorem succProbability_roRepeatCheatAdv_eq_one {n : ℕ} (Query : Type) [BEq Query]
    [LawfulBEq Query] (bits : ℕ → ℕ) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (z : List Bool) (q₀ : Query) (κ : ℕ) :
    Game.succProbability
      (roUnguardedGuessGame Query bits (dummyAdversary n _ _) C z
        (roRepeatCheatAdv i₀ q₀) κ) = 1 := by
  have hstep (s₀ : (execMachine (froDyadic n Query bits).toProtocol
      (dummyAdversary n (RoutedNetQ n Query Query) (RoutedNetR ℕ ℕ)) κ C).State) :
      Machine.closeProgram (do
        let ((q, y), (_, sP₁)) ←
          (execMachine (froDyadic n Query bits).toProtocol
            (dummyAdversary n _ _) κ C).runFrom (roRepeatCheatAdv i₀ q₀ κ z) s₀
        let (v, _) ← ProbOracleComp.sample
          ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run sP₁)
        return decide (v = y)) =
        ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q₀).run s₀.2 >>= fun a =>
          (evalRandomOracle (fun κ' _ => dyadicSample bits κ') q₀).run a.2 >>= fun b =>
            pure (decide (b.1 = a.1))) := by
    dsimp only [roRepeatCheatAdv, queryParty]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    rw [execMachine_handle_inl_of_notMem _ (dummyAdversary n _ _) κ C hi₀]
    simp only [IdealFunctionality.toProtocol, froDyadic, fro, StateT.run_bind, StateT.run_pure,
      StateT.run, Machine.runFrom_pure, Machine.closeProgram_map, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_pure, map_bind, map_pure, bind_assoc,
      pure_bind]
    rfl
  suffices hprog : roUnguardedGuessGame Query bits (dummyAdversary n _ _) C z
      (roRepeatCheatAdv i₀ q₀) κ = PMF.pure true by
    rw [hprog]
    simp [Game.succProbability]
  have hmid :
      roUnguardedGuessGame Query bits (dummyAdversary n _ _) C z (roRepeatCheatAdv i₀ q₀) κ =
        ProbComp.eval
          ((execMachine (froDyadic n Query bits).toProtocol (dummyAdversary n _ _) κ C).init >>=
            fun s₀ =>
              ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q₀).run s₀.2 >>= fun a =>
                (evalRandomOracle (fun κ' _ => dyadicSample bits κ') q₀).run a.2 >>= fun b =>
                  pure (decide (b.1 = a.1)))) := by
    dsimp only [roUnguardedGuessGame]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample]
    congr 2
    funext s₀
    exact hstep s₀
  rw [hmid]
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
    Machine.id, corruptRouter, IdealFunctionality.toProtocol, froDyadic, fro]
  simp only [pure_bind]
  have hr := congrArg (fun p => p >>= fun x => pure (decide (x.1.2 = x.1.1)))
    (evalRandomOracle_repeat (fun κ' _ => dyadicSample bits κ') q₀
      ({ secParam := κ, cache := [] } : RandomOracleState Query ℕ))
  simp only [bind_assoc, pure_bind, decide_true] at hr
  have hprob :
      ProbComp.eval ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q₀).run
          { secParam := κ, cache := [] } >>= fun a =>
        (evalRandomOracle (fun κ' _ => dyadicSample bits κ') q₀).run a.2 >>= fun b =>
          pure (decide (b.1 = a.1))) = PMF.pure true := by
    rw [hr]
    simp only [evalRandomOracle, StateT.run, memoize_of_none _ _ _ List.lookup_nil, bind_assoc,
      pure_bind, dyadicSample, ProbComp.unifFin, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const]
  rw [hprob]

/-- No bound strictly below `1` can hold in `Game.SuccWithin` for the unguarded game
`roUnguardedGuessGame` over any `Within` admitting `roRepeatCheatAdv`. -/
theorem not_froDyadic_unguardedGuess_succWithin_lt {n : ℕ} (Query : Type) [BEq Query]
    [LawfulBEq Query] {Resource : Type*} (bits : ℕ → ℕ) (C : Finset (Fin n)) {i₀ : Fin n}
    (hi₀ : i₀ ∉ C) (z : List Bool) (q₀ : Query)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (execSpec n Query ℕ (RoutedNetQ n Query Query) (RoutedNetR ℕ ℕ)) (Query × ℕ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ : ℕ) (r : Resource)
    (hW : Within κ r (roRepeatCheatAdv i₀ q₀)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (roUnguardedGuessGame Query bits (dummyAdversary n _ _) C z) Within ε := by
  intro hs
  have hle := hs κ r (roRepeatCheatAdv i₀ q₀) hW
  rw [succProbability_roRepeatCheatAdv_eq_one Query bits C hi₀ z q₀ κ] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.UC
