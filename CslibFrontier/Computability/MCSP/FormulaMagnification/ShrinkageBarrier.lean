/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Khrapchenko
public import CslibFrontier.Computability.MCSP.FormulaMagnification.Locality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-restriction shrinkage locality barrier for oracle formulas

Chen, Hirahara, Oliveira, Pich, Rajgopal, and Santhanam observed that hardness magnification
reductions produce *local* oracle formulas that collapse to ordinary, oracle-free De Morgan
formulas of small leaf size under `p`-random restrictions `R_p`
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]. Consequently, any De Morgan formula lower-bound
argument for `ApproxMCSP` requiring *every* total separator to retain large restricted formula size
with noticeable probability under `R_{N^{-1/2 + δ}}` fails against the Oliveira–Santhanam local
separator (`Cslib.Circuits.Boolean.exists_oracleFormula_separating_approxMCSP`).

This file formalizes that barrier directly on top of `Cslib.Circuits.Formula.Hastad`'s product
random-restriction measure (`rpWeight`, `rpProb`) and `OracleFormula`:

1. **Oracle-formula collapse under `R_p`:** deduplicating variable supports per oracle gate
   (`OracleFormula.maxQuerySupport`) and counting input leaves outside all oracle gates
   (`OracleFormula.nonOracleLeafCount`), every `E : OracleFormula n` (arbitrary adaptivity,
   arbitrary oracle `O : Language Bool`) with at most `q` oracle gates, per-gate variable support
   at most `ℓ`, and at most `b` non-oracle leaves satisfies, for every `p ∈ [0, 1]`, `c : ℕ`, and
   `B > 0`,
   `rpProb p {ρ | B < formulaSize ((E.eval (oracleInterpretation O)) ∘ ρ.fill)} ≤`
   `  q * (ℓ * p) ^ c + (b * p + (2 ^ c - 2) * q * ℓ * p) / B`.
2. **Application to `ApproxMCSP`:** composing with the Oliveira–Santhanam seed construction
   [OliveiraSanthanam2018] (`exists_seeds_approxMCSP`, which has `0` non-oracle leaves, at most
   `N = 2 ^ n` oracle gates, and deduplicated support at most
   `ℓ = approxMCSPQueryEncLength n (s₂ n) (k n)` per gate) yields a total separator
   `h : BooleanFunction (2 ^ n)` of `GapMCSP.yesSet s₁` and `ApproxMCSP.noSet s₂ k` whose
   `R_{N^{-1/2 + δ}}`-restriction (for `ε + δ < 1 / 2`, eventually `ℓ(n) ≤ N ^ ε`, and
   `c = ⌈1 / (1 / 2 - ε - δ)⌉₊ + 1`) collapses with probability at least `1 - η` to an
   oracle-free De Morgan formula of leaf size at most
   `(2 / η) * (2 ^ c - 2) * N ^ (1 / 2 + ε + δ) ≤ η * N`.

## Main definitions

* `Cslib.Circuits.Boolean.OracleFormula.maxQuerySupport`: maximum deduplicated variable support
  cardinality among all oracle gates in an oracle formula.
* `Cslib.Circuits.Boolean.OracleFormula.nonOracleLeafCount`: number of input leaves not below any
  oracle gate.

## Main results

* `Cslib.Circuits.Boolean.OracleFormula.rpProb_formulaSize_gt_le`: random-restriction tail bound
  for the oracle-free De Morgan formula size of an arbitrary restricted oracle formula.
* `Cslib.Circuits.Boolean.exists_separator_approxMCSP_rpProb_formulaSize_gt_le`: non-asymptotic
  random-restriction collapse bound for an `ApproxMCSP` separator.
* `Cslib.Circuits.Boolean.exists_separator_approxMCSP_sublinear_collapse`: asymptotic
  `O_c(N^{1/2 + ε + δ}) = o(N)` random-restriction collapse barrier for `ApproxMCSP`.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural
  Problems*][OliveiraSanthanam2018]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula.Hastad Finset Filter MCSP

/-! ### Part 1: Live-variable probability bounds under `R_p` -/

section LiveVariableBounds

variable {n : ℕ}

private theorem sum_coordWeight (p : ℝ) : ∑ o : Option Bool, coordWeight p o = 1 := by
  rw [Fintype.sum_option]
  simp [coordWeight]
  ring

/-- Under `R_p`, the probability that every coordinate in `T` stays free (`none`) is `p ^ #T`. -/
private theorem rpProb_all_free_eq_pow (p : ℝ) (T : Finset (Fin n)) :
    rpProb p (univ.filter fun ρ => ∀ i ∈ T, ρ i = none) = p ^ T.card := by
  classical
  let w : Fin n → Option Bool → ℝ := fun i o =>
    if i ∈ T then (if o = none then coordWeight p o else 0) else coordWeight p o
  have hprod : ∀ ρ : PartialAssignment (Fin n),
      (if ∀ i ∈ T, ρ i = none then rpWeight p ρ else 0) = ∏ i : Fin n, w i (ρ i) := fun ρ => by
    split_ifs with hfree
    · refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T
      · simp [w, hi, hfree i hi]
      · simp [w, hi]
    · push Not at hfree
      obtain ⟨i, hiT, hine⟩ := hfree
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [w, hiT, hine])).symm
  calc rpProb p (univ.filter fun ρ => ∀ i ∈ T, ρ i = none)
      = ∑ ρ : PartialAssignment (Fin n), if ∀ i ∈ T, ρ i = none then rpWeight p ρ else 0 := by
        rw [rpProb, Finset.sum_filter]
    _ = ∑ ρ : Fin n → Option Bool, ∏ i : Fin n, w i (ρ i) :=
        Finset.sum_congr rfl fun ρ _ => hprod ρ
    _ = ∏ i : Fin n, ∑ o : Option Bool, w i o := (Fintype.prod_sum w).symm
    _ = ∏ i : Fin n, (if i ∈ T then p else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ T
        · simp [w, hi, coordWeight]
        · simp only [w, hi, ↓reduceIte, sum_coordWeight]
    _ = p ^ T.card := by simp

private theorem choose_le_pow_self (ℓ c : ℕ) : ℓ.choose c ≤ ℓ ^ c := by
  have h1 : ℓ.descFactorial c = c.factorial * ℓ.choose c :=
    Nat.descFactorial_eq_factorial_mul_choose ℓ c
  have h2 : ℓ.descFactorial c ≤ ℓ ^ c := Nat.descFactorial_le_pow ℓ c
  have h3 : 1 ≤ c.factorial := Nat.factorial_pos c
  nlinarith

/-- Binomial union bound under `R_p`: the probability that at least `c` coordinates of `S` remain
free is at most `(S.card.choose c) * p ^ c`. -/
private theorem rpProb_card_free_ge_le_choose {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (c : ℕ) :
    rpProb p (univ.filter fun ρ => c ≤ (S.filter fun i => ρ i = none).card) ≤
      (S.card.choose c : ℝ) * p ^ c := by
  classical
  have hsub : (univ.filter fun ρ : PartialAssignment (Fin n) =>
        c ≤ (S.filter fun i => ρ i = none).card) ⊆
      (S.powersetCard c).biUnion fun T => univ.filter fun ρ => ∀ i ∈ T, ρ i = none := by
    intro ρ hρ
    have hcard : c ≤ (S.filter fun i => ρ i = none).card := (Finset.mem_filter.1 hρ).2
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hcard
    refine Finset.mem_biUnion.2 ⟨T, Finset.mem_powersetCard.2
      ⟨hTS.trans (Finset.filter_subset _ _), hTc⟩, Finset.mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩⟩
    exact (Finset.mem_filter.1 (hTS hi)).2
  calc rpProb p (univ.filter fun ρ => c ≤ (S.filter fun i => ρ i = none).card)
      ≤ rpProb p ((S.powersetCard c).biUnion fun T =>
          univ.filter fun ρ => ∀ i ∈ T, ρ i = none) := rpProb_mono hp0 hp1 hsub
    _ ≤ ∑ T ∈ S.powersetCard c, rpProb p (univ.filter fun ρ => ∀ i ∈ T, ρ i = none) :=
        rpProb_biUnion_le hp0 hp1 _ _
    _ = ∑ T ∈ S.powersetCard c, p ^ c :=
        Finset.sum_congr rfl fun T hT => by
          rw [rpProb_all_free_eq_pow, (Finset.mem_powersetCard.1 hT).2]
    _ = (S.card.choose c : ℝ) * p ^ c := by simp [Finset.card_powersetCard]

/-- Under `R_p`, the probability that at least one coordinate of `S` remains free is at most
`S.card * p`. -/
private theorem rpProb_exists_free_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) :
    rpProb p (univ.filter fun ρ => ∃ i ∈ S, ρ i = none) ≤ (S.card : ℝ) * p := by
  have heq : (univ.filter fun ρ : PartialAssignment (Fin n) => ∃ i ∈ S, ρ i = none) =
      univ.filter fun ρ => 1 ≤ (S.filter fun i => ρ i = none).card := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.one_le_iff_ne_zero,
      Finset.card_ne_zero, Finset.Nonempty]
  rw [heq]
  simpa using rpProb_card_free_ge_le_choose hp0 hp1 S 1

end LiveVariableBounds

/-! ### Part 2: Exact Shannon-expansion De Morgan formula synthesis -/

/-- Every Boolean function depending only on a finite set `A : Finset (Fin n)` of coordinates is
computed by an oracle-free De Morgan formula of leaf size at most `2 ^ (A.card + 1) - 2` (in
particular, `0` leaves when `A = ∅`). -/
private theorem exists_formula_of_dependsOn {n : ℕ} (A : Finset (Fin n)) :
    ∀ {f : BooleanFunction n},
      DependsOn f A →
      ∃ F : Formula signature n,
        F.Computes interpretation f ∧ F.leafSize ≤ 2 ^ (A.card + 1) - 2 := by
  classical
  induction A using Finset.induction with
  | empty =>
    intro f hdep
    refine ⟨Formula.const (f fun _ => false), fun x => ?_, by simp⟩
    exact (hdep fun _ h => (Finset.notMem_empty _ h).elim).symm
  | @insert i A hi ih =>
    intro f hdep
    have hstep (b : Bool) : DependsOn (fun x => f (Function.update x i b)) A := fun x y hxy =>
      hdep fun j hj => by
        rcases Finset.mem_insert.1 hj with rfl | hjA
        · simp
        · have hji : j ≠ i := fun h => hi (h ▸ hjA)
          simp [hji, hxy j hjA]
    obtain ⟨F₁, hF₁, hL₁⟩ := ih (hstep true)
    obtain ⟨F₀, hF₀, hL₀⟩ := ih (hstep false)
    refine ⟨((Formula.input i).and F₁).or ((Formula.input i).not.and F₀), fun x => ?_, ?_⟩
    · simp only [Formula.eval_or, Formula.eval_and, Formula.eval_not, Formula.eval_input,
        hF₁ x, hF₀ x]
      cases hxi : x i
      · have hupd : Function.update x i false = x := by
          rw [← hxi]
          simp
        simp [hupd]
      · have hupd : Function.update x i true = x := by
          rw [← hxi]
          simp
        simp [hupd]
    · simp only [Formula.leafSize_or, Formula.leafSize_and, Formula.leafSize_not,
        Formula.leafSize_input, Finset.card_insert_of_notMem hi]
      have hpow : 2 ≤ 2 ^ (A.card + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (A.card + 1) := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_succ (2 : ℕ) (A.card + 1)]
      omega

/-! ### Part 3: Deduplicated oracle-gate supports and random-restriction collapse -/

namespace OracleFormula

variable {n : ℕ}

/-- Distinct input coordinates occurring at leaves of an oracle formula. -/
private def varSupport : OracleFormula n → Finset (Fin n)
  | .input i => {i}
  | .gate _ args => Finset.univ.biUnion fun j => varSupport (args j)

/-- Maximum deduplicated variable support size across all oracle gates in an oracle formula. -/
def maxQuerySupport : OracleFormula n → ℕ
  | .input _ => 0
  | .gate (.base _) args => Finset.univ.sup fun j => maxQuerySupport (args j)
  | .gate (.query _) args =>
    max (Finset.univ.biUnion fun j => varSupport (args j)).card
      (Finset.univ.sup fun j => maxQuerySupport (args j))

/-- Number of input leaves of an oracle formula that do not lie below any oracle gate. -/
def nonOracleLeafCount : OracleFormula n → ℕ
  | .input _ => 1
  | .gate (.base _) args => ∑ j, nonOracleLeafCount (args j)
  | .gate (.query _) _ => 0

/-- Deduplicated variable supports of the outermost oracle gates of an oracle formula. -/
private def outerQuerySupports : OracleFormula n → List (Finset (Fin n))
  | .input _ => []
  | .gate (.base _) args => (List.finRange _).flatMap fun j => outerQuerySupports (args j)
  | .gate (.query _) args => [Finset.univ.biUnion fun j => varSupport (args j)]

/-- Input leaves of an oracle formula that do not lie below any oracle gate. -/
private def nonOracleLeaves : OracleFormula n → List (Fin n)
  | .input i => [i]
  | .gate (.base _) args => (List.finRange _).flatMap fun j => nonOracleLeaves (args j)
  | .gate (.query _) _ => []

/-- Restrictions leaving at least `c` free variables in some outermost oracle gate's support. -/
private def badRestrictions (E : OracleFormula n) (c : ℕ) : Finset (PartialAssignment (Fin n)) :=
  univ.filter fun ρ => ∃ S ∈ E.outerQuerySupports, c ≤ (S.filter fun i => ρ i = none).card

private theorem eval_eq_of_eq_on_varSupport (O : Language Bool) :
    ∀ (E : OracleFormula n) {x y : BitString n},
      (∀ i ∈ E.varSupport, x i = y i) →
      E.eval (oracleInterpretation O) x = E.eval (oracleInterpretation O) y
  | .input i, _, _, h => h i (Finset.mem_singleton_self i)
  | .gate _ args, _, _, h => by
    simp only [Formula.eval_gate]
    congr 1
    funext j
    exact eval_eq_of_eq_on_varSupport O (args j) fun i hi =>
      h i (Finset.mem_biUnion.2 ⟨j, mem_univ j, hi⟩)

private theorem card_varSupport_le_leafSize :
    ∀ (E : OracleFormula n), E.varSupport.card ≤ E.leafSize
  | .input _ => by simp [varSupport]
  | .gate _ args => by
    simp only [varSupport, Formula.leafSize_gate]
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => card_varSupport_le_leafSize (args j))

@[simp] theorem maxQuerySupport_input (i : Fin n) :
    maxQuerySupport (Formula.input i : OracleFormula n) = 0 := by rfl

@[simp] theorem maxQuerySupport_gate_base (op : signature.Op)
    (args : Fin (signature.Arity op) → OracleFormula n) :
    maxQuerySupport (Formula.gate (σ := oracleSignature) (OracleOp.base op) args) =
      Finset.univ.sup fun j => maxQuerySupport (args j) := by rfl

@[simp] theorem maxQuerySupport_mapOp_toOracle (F : Formula signature n) :
    maxQuerySupport (F.mapOp toOracle) = 0 := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [Formula.mapOp]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => (ih j).le)

/-- For an oracle gate whose children contain no nested oracle gates, `maxQuerySupport` is at most
the sum of its children's leaf sizes. -/
theorem maxQuerySupport_gate_query_le {q : ℕ} (args : Fin q → OracleFormula n)
    (hsub : ∀ j, (args j).maxQuerySupport = 0) :
    maxQuerySupport (Formula.gate (σ := oracleSignature) (OracleOp.query q) args) ≤
      ∑ j : Fin q, (args j).leafSize := by
  have hsup : (Finset.univ.sup fun j : Fin q => (args j).maxQuerySupport) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => (hsub j).le)
  have hcard : (Finset.univ.biUnion fun j : Fin q => (args j).varSupport).card ≤
      ∑ j : Fin q, (args j).leafSize :=
    Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => card_varSupport_le_leafSize (args j))
  simp only [maxQuerySupport, hsup, Nat.max_zero]
  exact hcard

@[simp] theorem nonOracleLeafCount_input (i : Fin n) :
    nonOracleLeafCount (Formula.input i : OracleFormula n) = 1 := by rfl

@[simp] theorem nonOracleLeafCount_gate_base (op : signature.Op)
    (args : Fin (signature.Arity op) → OracleFormula n) :
    nonOracleLeafCount (Formula.gate (σ := oracleSignature) (OracleOp.base op) args) =
      ∑ j, nonOracleLeafCount (args j) := by rfl

@[simp] theorem nonOracleLeafCount_gate_query {q : ℕ} (args : Fin q → OracleFormula n) :
    nonOracleLeafCount (Formula.gate (σ := oracleSignature) (OracleOp.query q) args) = 0 := by rfl

/-- The number of non-oracle input leaves is at most the total leaf size. -/
theorem nonOracleLeafCount_le_leafSize :
    ∀ (E : OracleFormula n), E.nonOracleLeafCount ≤ E.leafSize
  | .input _ => le_rfl
  | .gate (.base _) args => by
    simp only [nonOracleLeafCount_gate_base, Formula.leafSize_gate]
    exact Finset.sum_le_sum fun j _ => nonOracleLeafCount_le_leafSize (args j)
  | .gate (.query _) _ => Nat.zero_le _

private theorem sum_map_finRange {k : ℕ} (f : Fin k → ℕ) :
    ((List.finRange k).map f).sum = ∑ j : Fin k, f j :=
  (Fin.sum_univ_def f).symm

private theorem sum_map_flatMap {α β : Type*} (L : List α) (g : α → List β) (f : β → ℕ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem length_nonOracleLeaves_eq :
    ∀ (E : OracleFormula n), E.nonOracleLeaves.length = E.nonOracleLeafCount
  | .input _ => rfl
  | .gate (.base _) args => by
    simp only [nonOracleLeaves, nonOracleLeafCount_gate_base, List.length_flatMap, sum_map_finRange]
    exact Finset.sum_congr rfl fun j _ => length_nonOracleLeaves_eq (args j)
  | .gate (.query _) _ => rfl

private theorem length_outerQuerySupports_le_queryCount :
    ∀ (E : OracleFormula n), E.outerQuerySupports.length ≤ E.queryCount
  | .input _ => by simp [outerQuerySupports]
  | .gate (.base _) args => by
    simp only [outerQuerySupports, List.length_flatMap, sum_map_finRange,
      queryCount_gate, OracleOp.queryWeight_base, add_zero]
    exact Finset.sum_le_sum fun j _ => length_outerQuerySupports_le_queryCount (args j)
  | .gate (.query _) _ => by
    simp [outerQuerySupports, queryCount_gate]

private theorem card_mem_outerQuerySupports_le :
    ∀ {E : OracleFormula n} {S : Finset (Fin n)},
      S ∈ E.outerQuerySupports → S.card ≤ E.maxQuerySupport
  | .input _, _, h => by simp [outerQuerySupports] at h
  | .gate (.base _) args, _, h => by
    simp only [outerQuerySupports, List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨j, hj⟩ := h
    exact (card_mem_outerQuerySupports_le hj).trans
      (Finset.le_sup (f := fun j => maxQuerySupport (args j)) (mem_univ j))
  | .gate (.query _) _, _, h => by
    simp only [outerQuerySupports, List.mem_singleton] at h
    subst h
    exact le_max_left _ _

/-- Union bound on the bad-restriction probability of an oracle formula (`choose` form). -/
private theorem rpProb_badRestrictions_le_choose {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : OracleFormula n} {q ℓ : ℕ} (hq : E.queryCount ≤ q) (hℓ : E.maxQuerySupport ≤ ℓ)
    (c : ℕ) :
    rpProb p (E.badRestrictions c) ≤ (q : ℝ) * ((ℓ.choose c : ℝ) * p ^ c) := by
  classical
  have hlist : ∀ (L : List (Finset (Fin n))), (∀ S ∈ L, S.card ≤ ℓ) →
      rpProb p (univ.filter fun ρ => ∃ S ∈ L, c ≤ (S.filter fun i => ρ i = none).card) ≤
        (L.length : ℝ) * ((ℓ.choose c : ℝ) * p ^ c) := by
    intro L hL
    induction L with
    | nil => simp [rpProb]
    | cons S L ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hL
      have hsub : (univ.filter fun ρ : PartialAssignment (Fin n) =>
            ∃ T ∈ S :: L, c ≤ (T.filter fun i => ρ i = none).card) ⊆
          (univ.filter fun ρ => c ≤ (S.filter fun i => ρ i = none).card) ∪
          (univ.filter fun ρ => ∃ T ∈ L, c ≤ (T.filter fun i => ρ i = none).card) := by
        intro ρ hρ
        rcases (Finset.mem_filter.1 hρ).2 with ⟨T, hTSL, hT⟩
        rcases List.mem_cons.1 hTSL with rfl | hTL
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_univ _, hT⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_univ _, T, hTL, hT⟩)
      exact ((rpProb_mono hp0 hp1 hsub).trans (rpProb_union_le hp0 hp1 _ _)).trans <|
        (add_le_add ((rpProb_card_free_ge_le_choose hp0 hp1 S c).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose c hL.1))
            (pow_nonneg hp0 c))) (ih hL.2)).trans_eq
          (by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            ring)
  exact (hlist E.outerQuerySupports fun _ hS => (card_mem_outerQuerySupports_le hS).trans hℓ).trans
    (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (E.length_outerQuerySupports_le_queryCount.trans hq)) (by positivity))

/-- Coarse union bound on the bad-restriction probability of an oracle formula (`(ℓ * p) ^ c`). -/
private theorem rpProb_badRestrictions_le_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : OracleFormula n} {q ℓ : ℕ} (hq : E.queryCount ≤ q) (hℓ : E.maxQuerySupport ≤ ℓ)
    (c : ℕ) :
    rpProb p (E.badRestrictions c) ≤ (q : ℝ) * ((ℓ : ℝ) * p) ^ c := by
  have hch : ℓ.choose c ≤ ℓ ^ c := choose_le_pow_self ℓ c
  calc rpProb p (E.badRestrictions c)
      ≤ (q : ℝ) * ((ℓ.choose c : ℝ) * p ^ c) := rpProb_badRestrictions_le_choose hp0 hp1 hq hℓ c
    _ ≤ (q : ℝ) * (((ℓ ^ c : ℕ) : ℝ) * p ^ c) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hch) (pow_nonneg hp0 c)) (by positivity)
    _ = (q : ℝ) * ((ℓ : ℝ) * p) ^ c := by rw [Nat.cast_pow, mul_pow]

/-- Deterministic collapse of an oracle formula under any partial assignment `ρ`: every outermost
oracle gate with `k` surviving free variables is replaced by an oracle-free De Morgan formula of
at most `2 ^ (k + 1) - 2` leaves (`0` when `k = 0`). -/
private theorem exists_collapsed_formula (O : Language Bool) (ρ : PartialAssignment (Fin n)) :
    ∀ (E : OracleFormula n),
      ∃ F : Formula signature n,
        F.Computes interpretation (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) ∧
        F.leafSize ≤
          (E.nonOracleLeaves.filter fun i => decide (ρ i = none)).length +
            (E.outerQuerySupports.map fun S =>
              2 ^ ((S.filter fun i => ρ i = none).card + 1) - 2).sum
  | .input i => by
    cases h : ρ i with
    | none =>
      refine ⟨Formula.input i, fun x => by simp [h],
        by simp [nonOracleLeaves, outerQuerySupports, h]⟩
    | some b =>
      refine ⟨Formula.const b, fun x => by simp [h],
        by simp [nonOracleLeaves, outerQuerySupports, h]⟩
  | .gate (.base op) args => by
    classical
    choose F hF hL using fun j => exists_collapsed_formula O ρ (args j)
    refine ⟨Formula.gate op F, fun x => ?_, ?_⟩
    · simp only [Formula.eval_gate, oracleInterpretation_base]
      congr 1
      funext j
      exact hF j x
    · simp only [Formula.leafSize_gate, nonOracleLeaves, outerQuerySupports,
        List.filter_flatMap, List.length_flatMap, sum_map_flatMap, sum_map_finRange,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hL j
  | .gate (.query q) args => by
    classical
    let S : Finset (Fin n) := Finset.univ.biUnion fun j => varSupport (args j)
    let live : Finset (Fin n) := S.filter fun i => ρ i = none
    have hdep : DependsOn
        (fun x => (Formula.gate (OracleOp.query q) args).eval (oracleInterpretation O) (ρ.fill x))
        live := fun x y hxy => by
      refine eval_eq_of_eq_on_varSupport O (Formula.gate (OracleOp.query q) args) fun i hi => ?_
      cases h : ρ i with
      | some b => simp [h]
      | none =>
        simp only [PartialAssignment.fill_of_eq_none h]
        exact hxy i (Finset.mem_filter.2 ⟨hi, h⟩)
    obtain ⟨F, hF, hL⟩ := exists_formula_of_dependsOn live hdep
    refine ⟨F, hF, ?_⟩
    simpa [nonOracleLeaves, outerQuerySupports, live, S] using hL

/-- On any `c`-good restriction (`ρ ∉ E.badRestrictions c`), the restricted oracle formula
is computed by an oracle-free De Morgan formula of leaf size at most the surviving non-oracle leaves
plus `(2 ^ c - 2)` times the number of non-constant outermost oracle gates. -/
private theorem formulaSize_comp_fill_le_of_notMem_badRestrictions (O : Language Bool)
    {E : OracleFormula n} {c : ℕ} {ρ : PartialAssignment (Fin n)}
    (hgood : ρ ∉ E.badRestrictions c) :
    formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) ≤
      (E.nonOracleLeaves.filter fun i => decide (ρ i = none)).length +
        (2 ^ c - 2) *
          (E.outerQuerySupports.filter fun S => decide (∃ i ∈ S, ρ i = none)).length := by
  classical
  obtain ⟨F, hF, hL⟩ := exists_collapsed_formula O ρ E
  have hlt : ∀ S ∈ E.outerQuerySupports, (S.filter fun i => ρ i = none).card < c := by
    intro S hS
    by_contra hge
    push Not at hge
    exact hgood (Finset.mem_filter.2 ⟨mem_univ _, S, hS, hge⟩)
  have hsum : ∀ (L : List (Finset (Fin n))),
      (∀ S ∈ L, (S.filter fun i => ρ i = none).card < c) →
      (L.map fun S => 2 ^ ((S.filter fun i => ρ i = none).card + 1) - 2).sum ≤
        (2 ^ c - 2) * (L.filter fun S => decide (∃ i ∈ S, ρ i = none)).length := by
    intro L hL
    induction L with
    | nil => simp
    | cons S L ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hL
      have htail := ih hL.2
      by_cases hex : ∃ i ∈ S, ρ i = none
      · have hpow : 2 ^ ((S.filter fun i => ρ i = none).card + 1) ≤ 2 ^ c :=
          Nat.pow_le_pow_right two_pos (by omega)
        simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true hex, ↓reduceIte,
          List.length_cons, mul_add, mul_one]
        omega
      · have hemp : (S.filter fun i => ρ i = none).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi hnone
          exact hex ⟨i, hi, hnone⟩
        simp only [List.map_cons, List.sum_cons, hemp, zero_add, pow_one, Nat.sub_self,
          List.filter_cons, decide_eq_false hex, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact htail
  exact (formulaSize_le hF).trans (hL.trans (Nat.add_le_add_left (hsum _ hlt) _))

private theorem sum_rpWeight_mul_length_filter_le {α : Type*} (p : ℝ) {B : ℝ}
    (P : α → PartialAssignment (Fin n) → Prop) [∀ a ρ, Decidable (P a ρ)] :
    ∀ (L : List α), (∀ a ∈ L, rpProb p (univ.filter (P a)) ≤ B) →
      ∑ ρ : PartialAssignment (Fin n),
        rpWeight p ρ * ((L.filter fun a => decide (P a ρ)).length : ℝ) ≤ (L.length : ℝ) * B
  | [], _ => by simp
  | a :: L, hL => by
    simp only [List.mem_cons, forall_eq_or_imp] at hL
    have hsplit (ρ : PartialAssignment (Fin n)) :
        rpWeight p ρ * (((a :: L).filter fun x => decide (P x ρ)).length : ℝ) =
          (if P a ρ then rpWeight p ρ else 0) +
            rpWeight p ρ * ((L.filter fun x => decide (P x ρ)).length : ℝ) := by
      by_cases ha : P a ρ
      · rw [List.filter_cons_of_pos (p := fun x => decide (P x ρ)) (decide_eq_true ha)]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, ha, ↓reduceIte]
        ring
      · rw [List.filter_cons_of_neg (p := fun x => decide (P x ρ)) (by simpa using ha)]
        simp only [ha, ↓reduceIte, zero_add]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
    exact (add_le_add hL.1 (sum_rpWeight_mul_length_filter_le p P L hL.2)).trans_eq
      (by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring)

/-- Truncated expected oracle-free De Morgan formula size on the `c`-good event
`univ \ E.badRestrictions c`: at most `b * p + (2 ^ c - 2) * q * ℓ * p`. -/
private theorem expected_good_formulaSize_le (O : Language Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : OracleFormula n} {q ℓ b c : ℕ} (hq : E.queryCount ≤ q)
    (hℓ : E.maxQuerySupport ≤ ℓ) (hb : E.nonOracleLeafCount ≤ b) :
    ∑ ρ ∈ univ \ E.badRestrictions c,
        rpWeight p ρ * (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ) ≤
      (b : ℝ) * p + ((2 ^ c - 2 : ℕ) : ℝ) * (q : ℝ) * (ℓ : ℝ) * p := by
  classical
  have hleaves := sum_rpWeight_mul_length_filter_le (n := n) p (fun i ρ => ρ i = none)
    E.nonOracleLeaves fun i _ => by
      simpa [rpProb, Finset.sum_filter] using
        (rpProb_all_free_eq_pow p ({i} : Finset (Fin n))).le
  have hQ := sum_rpWeight_mul_length_filter_le (n := n) p (fun S ρ => ∃ i ∈ S, ρ i = none)
    E.outerQuerySupports fun S hS => (rpProb_exists_free_le hp0 hp1 S).trans
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ((card_mem_outerQuerySupports_le hS).trans hℓ)) hp0)
  have hpt : ∀ ρ ∈ univ \ E.badRestrictions c,
      rpWeight p ρ * (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ) ≤
        rpWeight p ρ * ((E.nonOracleLeaves.filter fun i => decide (ρ i = none)).length : ℝ) +
          ((2 ^ c - 2 : ℕ) : ℝ) * (rpWeight p ρ *
            ((E.outerQuerySupports.filter fun S => decide (∃ i ∈ S, ρ i = none)).length : ℝ)) := by
    intro ρ hρ
    have hnat : (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ) ≤
        ((E.nonOracleLeaves.filter fun i => decide (ρ i = none)).length : ℝ) +
          ((2 ^ c - 2 : ℕ) : ℝ) *
            ((E.outerQuerySupports.filter fun S =>
                decide (∃ i ∈ S, ρ i = none)).length : ℝ) := by
      have h := Nat.cast_le (α := ℝ).2
        (formulaSize_comp_fill_le_of_notMem_badRestrictions O (Finset.mem_sdiff.1 hρ).2)
      simpa only [Nat.cast_add, Nat.cast_mul] using h
    have hmul := mul_le_mul_of_nonneg_left hnat (rpWeight_nonneg hp0 hp1 ρ)
    simpa only [mul_add, mul_left_comm] using hmul
  have hq' : (E.outerQuerySupports.length : ℝ) ≤ (q : ℝ) :=
    Nat.cast_le.2 (E.length_outerQuerySupports_le_queryCount.trans hq)
  have hb' : (E.nonOracleLeaves.length : ℝ) ≤ (b : ℝ) :=
    Nat.cast_le.2 (E.length_nonOracleLeaves_eq.le.trans hb)
  calc ∑ ρ ∈ univ \ E.badRestrictions c,
          rpWeight p ρ * (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ)
      ≤ ∑ ρ : PartialAssignment (Fin n),
          (rpWeight p ρ * ((E.nonOracleLeaves.filter fun i => decide (ρ i = none)).length : ℝ) +
            ((2 ^ c - 2 : ℕ) : ℝ) * (rpWeight p ρ *
              ((E.outerQuerySupports.filter fun S => decide (∃ i ∈ S, ρ i = none)).length : ℝ))) :=
        (Finset.sum_le_sum hpt).trans <| Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun ρ _ _ => by
            have := rpWeight_nonneg hp0 hp1 ρ
            positivity
    _ ≤ (E.nonOracleLeaves.length : ℝ) * p +
          ((2 ^ c - 2 : ℕ) : ℝ) * ((E.outerQuerySupports.length : ℝ) * ((ℓ : ℝ) * p)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add hleaves (mul_le_mul_of_nonneg_left hQ (by positivity))
    _ ≤ (b : ℝ) * p + ((2 ^ c - 2 : ℕ) : ℝ) * (q : ℝ) * (ℓ : ℝ) * p := by
        have h1 : (E.nonOracleLeaves.length : ℝ) * p ≤ (b : ℝ) * p :=
          mul_le_mul_of_nonneg_right hb' hp0
        have h2 : (E.outerQuerySupports.length : ℝ) * ((ℓ : ℝ) * p) ≤ (q : ℝ) * ((ℓ : ℝ) * p) :=
          mul_le_mul_of_nonneg_right hq' (by positivity)
        nlinarith

/-- **Random-restriction collapse tail bound for arbitrary oracle formulas**
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]: for any oracle `O`, `p ∈ [0, 1]`, `c : ℕ`, and
leaf-size threshold `B > 0`, the `R_p`-probability that
`(E.eval (oracleInterpretation O)) ∘ ρ.fill` has oracle-free De Morgan formula size strictly
greater than `B` is at most
`q * (ℓ * p) ^ c + (b * p + (2 ^ c - 2) * q * ℓ * p) / B`. -/
theorem rpProb_formulaSize_gt_le (O : Language Bool) {p B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hB : 0 < B) {E : OracleFormula n} {q ℓ b c : ℕ} (hq : E.queryCount ≤ q)
    (hℓ : E.maxQuerySupport ≤ ℓ) (hb : E.nonOracleLeafCount ≤ b) :
    rpProb p (univ.filter fun ρ =>
        B < (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ)) ≤
      (q : ℝ) * ((ℓ : ℝ) * p) ^ c +
        ((b : ℝ) * p + ((2 ^ c - 2 : ℕ) : ℝ) * (q : ℝ) * (ℓ : ℝ) * p) / B := by
  classical
  let G := (univ \ E.badRestrictions c).filter fun ρ =>
    B < (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ)
  have hsub : (univ.filter fun ρ : PartialAssignment (Fin n) =>
        B < (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ)) ⊆
      E.badRestrictions c ∪ G := by
    intro ρ hρ
    by_cases hbad : ρ ∈ E.badRestrictions c
    · exact Finset.mem_union_left _ hbad
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨mem_univ _, hbad⟩, (Finset.mem_filter.1 hρ).2⟩)
  have hmarkov : B * rpProb p G ≤
      (b : ℝ) * p + ((2 ^ c - 2 : ℕ) : ℝ) * (q : ℝ) * (ℓ : ℝ) * p := by
    calc B * rpProb p G
        = ∑ ρ ∈ G, rpWeight p ρ * B := by
          rw [rpProb, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ ρ ∈ G, rpWeight p ρ *
            (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hρ).2.le (rpWeight_nonneg hp0 hp1 ρ)
      _ ≤ ∑ ρ ∈ univ \ E.badRestrictions c, rpWeight p ρ *
            (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ρ _ _ =>
            mul_nonneg (rpWeight_nonneg hp0 hp1 ρ) (by positivity)
      _ ≤ (b : ℝ) * p + ((2 ^ c - 2 : ℕ) : ℝ) * (q : ℝ) * (ℓ : ℝ) * p :=
          expected_good_formulaSize_le O hp0 hp1 hq hℓ hb
  have hG : rpProb p G ≤ ((b : ℝ) * p + ((2 ^ c - 2 : ℕ) : ℝ) * (q : ℝ) * (ℓ : ℝ) * p) / B := by
    rw [le_div_iff₀ hB, mul_comm]
    exact hmarkov
  calc rpProb p _
      ≤ rpProb p (E.badRestrictions c ∪ G) := rpProb_mono hp0 hp1 hsub
    _ ≤ rpProb p (E.badRestrictions c) + rpProb p G := rpProb_union_le hp0 hp1 _ _
    _ ≤ (q : ℝ) * ((ℓ : ℝ) * p) ^ c +
          ((b : ℝ) * p + ((2 ^ c - 2 : ℕ) : ℝ) * (q : ℝ) * (ℓ : ℝ) * p) / B :=
        add_le_add (rpProb_badRestrictions_le_pow hp0 hp1 hq hℓ c) hG

end OracleFormula

/-! ### Part 4: CHOPRS20 random-restriction locality barrier for `ApproxMCSP` -/

private def queryGate {n : ℕ} (fs : List (Formula signature n)) : OracleFormula n :=
  Formula.gate (OracleOp.query fs.length) fun i : Fin fs.length => fs[i].mapOp toOracle

private def queryAll {n : ℕ} : List (List (Formula signature n)) → OracleFormula n
  | [] => Formula.gate (OracleOp.base (.const true)) Fin.elim0
  | fs :: fss => Formula.gate₂ (OracleOp.base .and) rfl (queryGate fs) (queryAll fss)

private theorem eval_queryAll {n : ℕ} (O : Language Bool) (fss : List (List (Formula signature n)))
    (x : BitString n) :
    (queryAll fss).eval (oracleInterpretation O) x =
      decide (∀ fs ∈ fss, (OracleFormula.query fs).eval (oracleInterpretation O) x = true) := by
  induction fss with
  | nil => simp [queryAll, oracleInterpretation_base, interpretation]
  | cons fs fss ih =>
    have hq : (queryGate fs).eval (oracleInterpretation O) x =
        (OracleFormula.query fs).eval (oracleInterpretation O) x := by
      rw [Bool.eq_iff_iff, OracleFormula.eval_query_eq_true_iff]
      simp only [queryGate, Formula.eval_gate, oracleInterpretation_query,
        Language.slice_eq_true_iff]
      exact Eq.to_iff (congrArg (· ∈ O) (List.ext_getElem (by simp)
        fun _ _ _ => by simpa using Formula.eval_mapOp (I := interpretation) _ x))
    simp only [queryAll, Formula.eval_gate₂, oracleInterpretation_base, interpretation, hq, ih,
      List.forall_mem_cons]
    cases (OracleFormula.query fs).eval (oracleInterpretation O) x <;>
      simp only [Bool.false_eq_true, false_and, true_and, decide_false] <;> rfl

private theorem queryCount_queryAll {n : ℕ} (fss : List (List (Formula signature n))) :
    (queryAll fss).queryCount = fss.length := by
  induction fss with
  | nil => simp [queryAll, OracleFormula.queryCount_gate]
  | cons fs fss ih =>
    simp only [queryAll, Formula.gate₂, OracleFormula.queryCount_gate, OracleOp.queryWeight_base,
      add_zero, List.length_cons, ← ih]
    rw [Fin.sum_univ_two]
    simp [queryGate, add_comm]

private theorem maxQuerySupport_queryAll_le {n ℓ : ℕ} {fss : List (List (Formula signature n))}
    (h : ∀ fs ∈ fss, (queryGate fs).maxQuerySupport ≤ ℓ) : (queryAll fss).maxQuerySupport ≤ ℓ := by
  induction fss with
  | nil => simp [queryAll]
  | cons fs fss ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [queryAll, Formula.gate₂, OracleFormula.maxQuerySupport_gate_base]
    refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · simpa using h.1
    · simpa using ih h.2

private theorem nonOracleLeafCount_queryAll {n : ℕ} (fss : List (List (Formula signature n))) :
    (queryAll fss).nonOracleLeafCount = 0 := by
  induction fss with
  | nil => simp [queryAll]
  | cons fs fss ih =>
    simp only [queryAll, Formula.gate₂, OracleFormula.nonOracleLeafCount_gate_base]
    rw [Fin.sum_univ_two]
    simp [queryGate, ih]

/-- **Non-asymptotic random-restriction collapse of an `ApproxMCSP` separator**
[ChenHiraharaOliveiraPichRajgopalSanthanam2020], [OliveiraSanthanam2018]: for every `n` with
`1 ≤ k n` and `s₁ n ≤ s₂ n`, writing `N := 2 ^ n` and
`ℓ := approxMCSPQueryEncLength n (s₂ n) (k n)`, the Oliveira–Santhanam local oracle formula yields
a total Boolean function `h : BooleanFunction N` accepting `GapMCSP.yesSet s₁` and rejecting
`ApproxMCSP.noSet s₂ k` such that, for every `p ∈ [0, 1]`, `c : ℕ`, and `B > 0`,
`rpProb p {ρ | B < formulaSize (h ∘ ρ.fill)} ≤ N * (ℓ * p) ^ c + ((2 ^ c - 2) * N * ℓ * p) / B`. -/
theorem exists_separator_approxMCSP_rpProb_formulaSize_gt_le {s₁ s₂ k : ℕ → ℕ} {n : ℕ}
    (hk : 1 ≤ k n) (hs : s₁ n ≤ s₂ n) :
    ∃ h : BooleanFunction (2 ^ n),
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet s₁ → h T = true) ∧
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ ApproxMCSP.noSet s₂ k → h T = false) ∧
      ∀ {p B : ℝ} {c : ℕ}, 0 ≤ p → p ≤ 1 → 0 < B →
        rpProb p (univ.filter fun ρ => B < (formulaSize (h ∘ ρ.fill) : ℝ)) ≤
          ((2 ^ n : ℕ) : ℝ) * ((approxMCSPQueryEncLength n (s₂ n) (k n) : ℝ) * p) ^ c +
            (((2 ^ c - 2 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) *
              (approxMCSPQueryEncLength n (s₂ n) (k n) : ℝ) * p) / B := by
  classical
  obtain ⟨ωs, hyes, hno⟩ := exists_seeds_approxMCSP (s₁ := s₁) hk hs
    (card_computableFunctions_le_two_pow n (s₂ n))
  set ℓ := approxMCSPQueryEncLength n (s₂ n) (k n)
  let w (j : Fin (2 ^ n)) := succinctWord n (Finset.univ.image (ωs j)) (s₂ n)
  have hw (j) : (w j).length ≤ ℓ := by
    simpa only [w, length_succinctWord] using
      ofFunctionEncLength_le_approxMCSPQueryEncLength (Finset.card_image_le.trans (by simp))
  let E : OracleFormula (2 ^ n) := queryAll (List.ofFn w)
  have hq : E.queryCount ≤ 2 ^ n := by simp [E, queryCount_queryAll]
  have hℓ : E.maxQuerySupport ≤ ℓ := maxQuerySupport_queryAll_le fun fs hfs => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hfs
    refine (OracleFormula.maxQuerySupport_gate_query_le _ fun _ =>
      OracleFormula.maxQuerySupport_mapOp_toOracle _).trans ?_
    calc ∑ i : Fin (w j).length, ((w j)[i].mapOp toOracle).leafSize
        ≤ ∑ _ : Fin (w j).length, 1 := Finset.sum_le_sum fun i _ => by
          rw [Formula.leafSize_mapOp]
          exact leafSize_le_one_of_mem_succinctWord (List.getElem_mem _)
      _ ≤ ℓ := by simpa using hw j
  have hb : E.nonOracleLeafCount ≤ 0 := by simp [E, nonOracleLeafCount_queryAll]
  refine ⟨fun T => E.eval (oracleInterpretation succinctMCSPOracle) T, fun T hT => ?_,
    fun T hT => ?_, fun {p B c} hp0 hp1 hB => ?_⟩
  · dsimp only [E]
    rw [eval_queryAll, decide_eq_true_eq]
    intro fs hfs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hfs
    exact (eval_query_succinctWord_eq_true_iff _ _ _ T).mpr (hyes T hT j)
  · dsimp only [E]
    rw [eval_queryAll, decide_eq_false_iff_not, not_forall]
    obtain ⟨j, hj⟩ := hno T hT
    exact ⟨w j, fun h =>
      hj ((eval_query_succinctWord_eq_true_iff _ _ _ T).mp (h (List.mem_ofFn.mpr ⟨j, rfl⟩)))⟩
  · simpa [Function.comp_def, Nat.cast_zero, zero_mul, zero_add] using
      E.rpProb_formulaSize_gt_le succinctMCSPOracle (c := c) hp0 hp1 hB hq hℓ hb

private theorem pos_of_eventually_approxMCSPQueryEncLength_le_rpow {s₂ k : ℕ → ℕ} {ε : ℝ}
    (hℓ_ev : ∀ᶠ n : ℕ in atTop,
      (approxMCSPQueryEncLength n (s₂ n) (k n) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ ε) :
    0 < ε := by
  obtain ⟨n, hnℓ, hn1⟩ := (hℓ_ev.and (eventually_ge_atTop 1)).exists
  have hge3 : 3 ≤ approxMCSPQueryEncLength n (s₂ n) (k n) := by
    simp only [approxMCSPQueryEncLength, SuccinctMCSP.ofFunctionEncLength]
    omega
  have hN1 : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.one_le_pow n 2 two_pos)
  by_contra hε
  push Not at hε
  have hle1 : ((2 ^ n : ℕ) : ℝ) ^ ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 hε
  have h3le : (3 : ℝ) ≤ (approxMCSPQueryEncLength n (s₂ n) (k n) : ℝ) :=
    Nat.ofNat_le_cast.2 hge3
  linarith

private theorem sublinear_threshold_le {N ε δ η : ℝ} {c : ℕ}
    (hNpos : 0 < N) (hη : 0 < η) (hpow_pos : (0 : ℝ) < ((2 ^ c - 2 : ℕ) : ℝ))
    (h2 : N ^ (-(1 / 2 - ε - δ)) ≤ η / ((2 / η) * ((2 ^ c - 2 : ℕ) : ℝ))) :
    (2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) * N ^ ((1 / 2 : ℝ) + ε + δ) ≤ η * N := by
  have hconst_pos : 0 < (2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) := by positivity
  have hmul : (2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) * N ^ (-(1 / 2 - ε - δ)) ≤ η :=
    (le_div_iff₀' hconst_pos).1 h2
  calc (2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) * N ^ ((1 / 2 : ℝ) + ε + δ)
      = ((2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) * N ^ (-(1 / 2 - ε - δ))) * N := by
        rw [mul_assoc ((2 / η) * ((2 ^ c - 2 : ℕ) : ℝ)), ← Real.rpow_add_one hNpos.ne']
        congr 2
        ring
    _ ≤ η * N := mul_le_mul_of_nonneg_right hmul hNpos.le

private theorem sublinear_tail_sum_le {N ℓ ε δ η : ℝ} {c : ℕ}
    (hN1 : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hsum : ε + δ < 1 / 2) (hη : 0 < η)
    (hpow_pos : (0 : ℝ) < ((2 ^ c - 2 : ℕ) : ℝ))
    (hc : 1 / (1 / 2 - ε - δ) + 1 ≤ (c : ℝ))
    (hℓ : ℓ ≤ N ^ ε) (h1 : N ^ (-(1 / 2 - ε - δ)) ≤ η / 2) :
    let p : ℝ := N ^ (-(1 / 2 : ℝ) + δ)
    let B : ℝ := (2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) * N ^ ((1 / 2 : ℝ) + ε + δ)
    N * (ℓ * p) ^ c + (((2 ^ c - 2 : ℕ) : ℝ) * N * ℓ * p) / B ≤ η := by
  intro p B
  set γ : ℝ := 1 / 2 - ε - δ
  have hγ : 0 < γ := by
    dsimp only [γ]
    linarith
  have hNpos : 0 < N := by linarith
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hNpos _
  have hBpos : 0 < B := by positivity
  have hℓp : ℓ * p ≤ N ^ (-γ) := by
    calc ℓ * p
        ≤ N ^ ε * N ^ (-(1 / 2 : ℝ) + δ) := mul_le_mul_of_nonneg_right hℓ hp_pos.le
      _ = N ^ (-γ) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        dsimp only [γ]
        ring
  have hterm1 : N * (ℓ * p) ^ c ≤ η / 2 := by
    have hexp : 1 + (c : ℝ) * (-γ) ≤ -γ := by
      have hcg : 1 + γ ≤ (c : ℝ) * γ := by
        have := mul_le_mul_of_nonneg_right hc hγ.le
        have hdiv : (1 / γ + 1) * γ = 1 + γ := by field_simp
        linarith
      linarith
    calc N * (ℓ * p) ^ c
        ≤ N * (N ^ (-γ)) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hℓp c) hNpos.le
      _ = N ^ ((1 : ℝ) + (c : ℝ) * (-γ)) := by
          rw [← Real.rpow_natCast (N ^ (-γ)) c, ← Real.rpow_mul hNpos.le,
            ← Real.rpow_one_add' hNpos.le (by linarith)]
          congr 1
          ring
      _ ≤ N ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ ≤ η / 2 := h1
  have hterm2 : (((2 ^ c - 2 : ℕ) : ℝ) * N * ℓ * p) / B ≤ η / 2 := by
    have hnum : ((2 ^ c - 2 : ℕ) : ℝ) * N * ℓ * p ≤
        ((2 ^ c - 2 : ℕ) : ℝ) * N ^ ((1 / 2 : ℝ) + ε + δ) := by
      calc ((2 ^ c - 2 : ℕ) : ℝ) * N * ℓ * p
          = ((2 ^ c - 2 : ℕ) : ℝ) * (N * (ℓ * p)) := by ring
        _ ≤ ((2 ^ c - 2 : ℕ) : ℝ) * (N * N ^ (-γ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓp hNpos.le) hpow_pos.le
        _ = ((2 ^ c - 2 : ℕ) : ℝ) * N ^ ((1 / 2 : ℝ) + ε + δ) := by
            rw [mul_comm N (N ^ (-γ)), ← Real.rpow_add_one hNpos.ne']
            congr 2
            dsimp only [γ]
            ring
    have hBeq : ((2 ^ c - 2 : ℕ) : ℝ) * N ^ ((1 / 2 : ℝ) + ε + δ) = (η / 2) * B := by
      dsimp only [B]
      field_simp
    rw [div_le_iff₀ hBpos]
    linarith
  linarith

/-- **Asymptotic `O_c(N^{1/2 + ε + δ}) = o(N)` random-restriction collapse of `ApproxMCSP`**
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]: for `ε + δ < 1 / 2` and any tolerance `η > 0`,
if eventually `1 ≤ k n`, `s₁ n ≤ s₂ n`, and `approxMCSPQueryEncLength n (s₂ n) (k n) ≤ (2 ^ n) ^ ε`,
then with `c := ⌈1 / (1 / 2 - ε - δ)⌉₊ + 1` and `p n := (2 ^ n) ^ (-1 / 2 + δ)`, for every
sufficiently large `n` (writing `N := 2 ^ n`), there is a total separator `h` of
`GapMCSP.yesSet s₁` and `ApproxMCSP.noSet s₂ k` whose `R_{p n}`-restriction exceeds oracle-free De
Morgan formula leaf size `B_n := (2 / η) * (2 ^ c - 2) * N ^ (1 / 2 + ε + δ)` with probability at
most `η`, and `B_n ≤ η * N`. -/
theorem exists_separator_approxMCSP_sublinear_collapse {s₁ s₂ k : ℕ → ℕ} {ε δ η : ℝ}
    (hsum : ε + δ < 1 / 2) (hη : 0 < η)
    (hk : ∀ᶠ n in atTop, 1 ≤ k n) (hs : ∀ᶠ n in atTop, s₁ n ≤ s₂ n)
    (hℓ_ev : ∀ᶠ n : ℕ in atTop,
      (approxMCSPQueryEncLength n (s₂ n) (k n) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ ε) :
    let c : ℕ := ⌈1 / (1 / 2 - ε - δ)⌉₊ + 1
    let p : ℕ → ℝ := fun n => ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + δ)
    ∀ᶠ n : ℕ in atTop,
      0 < p n ∧ p n ≤ 1 ∧
      let B : ℝ := (2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε + δ)
      B ≤ η * ((2 ^ n : ℕ) : ℝ) ∧
      ∃ h : BooleanFunction (2 ^ n),
        (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet s₁ → h T = true) ∧
        (∀ T : BitString (2 ^ n), List.ofFn T ∈ ApproxMCSP.noSet s₂ k → h T = false) ∧
        rpProb (p n) (univ.filter fun ρ => B < (formulaSize (h ∘ ρ.fill) : ℝ)) ≤ η := by
  intro c p
  have hε : 0 < ε := pos_of_eventually_approxMCSPQueryEncLength_le_rpow hℓ_ev
  set γ : ℝ := 1 / 2 - ε - δ
  have hγ : 0 < γ := by
    dsimp only [γ]
    linarith
  have hc2 : 2 ≤ c := by
    have h1 : 1 ≤ ⌈1 / γ⌉₊ := Nat.ceil_pos.mpr (by positivity)
    dsimp only [c, γ] at h1 ⊢
    omega
  have hc_real : 1 / γ + 1 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil (1 / γ)
    simp only [c, γ, Nat.cast_add, Nat.cast_one] at h1 ⊢
    linarith
  have hpow_pos : (0 : ℝ) < ((2 ^ c - 2 : ℕ) : ℝ) := by
    have h4 : 4 ≤ 2 ^ c := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right two_pos hc2
    exact Nat.cast_pos.2 (by omega)
  have hN_atTop : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hdecay : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ) ^ (-γ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hγ).comp hN_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, ((2 ^ n : ℕ) : ℝ) ^ (-γ) ≤ η / 2 :=
    (hdecay.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))).mono fun _ h => h.le
  have hconst_pos : 0 < (2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) := by positivity
  have hev2 : ∀ᶠ n : ℕ in atTop,
      ((2 ^ n : ℕ) : ℝ) ^ (-γ) ≤ η / ((2 / η) * ((2 ^ c - 2 : ℕ) : ℝ)) :=
    (hdecay.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
  filter_upwards [hk, hs, hℓ_ev, hev1, hev2] with n hkn hsn hℓn h1n h2n
  set N : ℝ := ((2 ^ n : ℕ) : ℝ)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_pow n 2 two_pos)
  have hNpos : 0 < N := by linarith
  have hp_pos : 0 < p n := Real.rpow_pos_of_pos hNpos _
  have hp_le : p n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hBsub := sublinear_threshold_le hNpos hη hpow_pos h2n
  obtain ⟨h, hyes, hno, htail⟩ := exists_separator_approxMCSP_rpProb_formulaSize_gt_le hkn hsn
  refine ⟨hp_pos, hp_le, hBsub, h, hyes, hno, ?_⟩
  have hBpos : 0 < (2 / η) * ((2 ^ c - 2 : ℕ) : ℝ) * N ^ ((1 / 2 : ℝ) + ε + δ) := by positivity
  exact (htail (c := c) hp_pos.le hp_le hBpos).trans
    (sublinear_tail_sum_le hN1 (Nat.cast_nonneg _) hsum hη hpow_pos hc_real hℓn h1n)

end Cslib.Circuits.Boolean
