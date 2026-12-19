/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.DecisionTree.Separable
public import CslibFrontier.Logics.Propositional.QBF.QResolution.Defs

/-!
# Strategy extraction to Clause Decision Lists and separable decision trees

Extracts `ClauseDecisionList` winning strategies from `QU-Resolution` refutations of
`∃ X ∀ z ∃ T` formulas (`strategyExtraction_quRes_clauseDL`, following
[BeyersdorffChewJanota2019]), and compiles any partitioned `ClauseDecisionList` into a canonical
separable-comparison decision list (`exists_isDecisionList_separable_of_clauseDL`).

## Main definitions

* `Cslib.Logic.PL.QBF.ClauseDecisionList`: ordered `(clause, output)` decision list.
* `Cslib.Logic.PL.QBF.evalClauseDL`: semantics of a `ClauseDecisionList`.
* `Cslib.Logic.PL.QBF.partAssign`: assignment induced by a variable partition `V → Option (X ⊕ Y)`.

## Main results

* `Cslib.Logic.PL.QBF.strategyExtraction_quRes_clauseDL`: linear-size `ClauseDecisionList`
  extraction from `QU-Resolution` refutations.
* `Cslib.Logic.PL.QBF.exists_isDecisionList_separable_of_clauseDL`: compilation of a partitioned
  `ClauseDecisionList` into a `Cslib.DecisionTree` over `Cslib.SeparableComparison`.

## References

* [O. Beyersdorff, L. Chew, M. Janota, *New Resolution-Based QBF Calculi and Their Proof
  Complexity*][BeyersdorffChewJanota2019]
-/

public section

namespace Cslib.Logic.PL.QBF

open Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-- A decision list ordered as `(clause, output)` rules followed by a `default` output:
returns `rule.2` at the earliest rule whose clause evaluates to `false` under `α`. -/
structure ClauseDecisionList (V : Type*) where
  /-- Sequence of condition-output rules checked in order (`condition = clause falsified`). -/
  rules : List (Clause V × Bool)
  /-- Fallback output when no rule clause is falsified. -/
  default : Bool
  deriving DecidableEq

/-- Evaluate a `ClauseDecisionList` on assignment `α`: outputs `b` at the first `(c, b) ∈ dl.rules`
with `c.eval α = false`, or `dl.default` otherwise. -/
@[expose] def evalClauseDL (dl : ClauseDecisionList V) (α : V → Bool) : Bool :=
  dl.rules.foldr (fun r acc => if r.1.eval α = false then r.2 else acc) dl.default

omit [DecidableEq V] in
private theorem evalClauseDL_append_singleton (rs : List (Clause V × Bool))
    (acc : Clause V × Bool) (d : Bool) (α : V → Bool) :
    evalClauseDL ⟨rs ++ [acc], d⟩ α =
      if (∃ r ∈ rs, r.1.eval α = false) then evalClauseDL ⟨rs, d⟩ α
      else if acc.1.eval α = false then acc.2 else d := by
  induction rs with
  | nil => simp [evalClauseDL]
  | cons r rs ih =>
    cases hre : r.1.eval α
    · simp [evalClauseDL, hre]
    · simp only [evalClauseDL, List.cons_append, List.foldr_cons, hre, Bool.true_eq_false,
        ↓reduceIte, List.mem_cons, exists_eq_or_imp, false_or] at ih ⊢
      exact ih

private theorem univRed_rule_ne_val {c : Clause V} {z : V} {τ : V → Bool}
    (hnt : CNF.isTautClause c = false) (hc_t : c.eval τ = true)
    (hfilt_f : Clause.eval τ (c.filter fun l => decide (l.1 ≠ z)) = false) :
    decide ((z, false) ∈ c) ≠ τ z := by
  obtain ⟨⟨lv, pol⟩, hl_prem, hl_true⟩ := (Clause.eval_eq_true_iff _ _).1 hc_t
  have hlz : lv = z := by_contra fun hne =>
    List.any_eq_false.1 hfilt_f (lv, pol) (List.mem_filter.2 ⟨hl_prem, decide_eq_true hne⟩)
      (by simp [hl_true])
  subst hlz
  have hzmem : (lv, τ lv) ∈ c := hl_true ▸ hl_prem
  cases htz : τ lv
  · simp [htz ▸ hzmem]
  · have hnf : (lv, false) ∉ c := fun hf =>
      PCNF.isTautClause_eq_false_iff.1 hnt (lv, false) hf
        (by simpa [Std.Sat.Literal.negate, htz] using hzmem)
    simp [hnf]

private theorem strategyExtraction_aux {Φ : PCNF V} {xs ts : List V} {z : V}
    (hpref : Φ.pref = [(true, xs), (false, [z]), (true, ts)]) (hwf : Φ.WellFormed)
    {ls' : List (Clause V)} (hpf' : Φ.IsProof true ls') :
    ∃ rules : List (Clause V × Bool), rules.length ≤ ls'.length ∧
      (∀ r ∈ rules, ∀ l ∈ r.1, l.1 ∈ xs) ∧
      (∀ (α τ : V → Bool), (∀ x ∈ xs, τ x = α x) → Φ.matrix.eval τ = true →
        ((∃ r ∈ rules, r.1.eval α = false) → evalClauseDL ⟨rules, false⟩ α ≠ τ z) ∧
        ((∀ r ∈ rules, r.1.eval α = true) → ∀ c ∈ ls', c.eval τ = true)) := by
  have hnd : (xs ++ z :: ts).Nodup := by simpa [PCNF.prefVars, hpref] using hwf.1
  have hdisj := (List.nodup_append.1 hnd).2.2
  have hz_ts : z ∉ ts := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hz_xs : z ∉ xs := fun h => hdisj z h z List.mem_cons_self rfl
  have hlt_z : Φ.level z = 1 := by simp [PCNF.level, hpref, PCNF.quantOf?, hz_xs]
  have hu_eq_z (u : V) (hu : Φ.isAll u = true) : u = z := by_contra fun hne => by
    by_cases h1 : u ∈ xs <;> by_cases h3 : u ∈ ts <;>
      simp [PCNF.isAll, hpref, PCNF.quantOf?, h1, hne, h3] at hu
  induction hpf' with
  | nil => exact ⟨[], by simp⟩
  | axiom_ _ hc _ ih =>
    obtain ⟨rules, hlen, hvars, hinv⟩ := ih
    exact ⟨rules, hlen.trans (Nat.le_succ _), hvars, fun α τ hα hmat =>
      let ⟨hA, hB⟩ := hinv α τ hα hmat
      ⟨hA, fun hall c' hc' => (List.mem_cons.1 hc').elim
        (· ▸ (CNF.eval_eq_true_iff _ _).1 hmat _ hc) (hB hall c')⟩⟩
  | resolvent v _ h₁ h₂ _ _ _ _ ih =>
    obtain ⟨rules, hlen, hvars, hinv⟩ := ih
    exact ⟨rules, hlen.trans (Nat.le_succ _), hvars, fun α τ hα hmat =>
      let ⟨hA, hB⟩ := hinv α τ hα hmat
      ⟨hA, fun hall c' hc' => (List.mem_cons.1 hc').elim
        (· ▸ Clause.eval_resolvent v (hB hall _ h₁) (hB hall _ h₂)) (hB hall c')⟩⟩
  | @univRed _ c_prem u hprev hcin hu hred ih =>
    obtain ⟨rules, hlen, hvars, hinv⟩ := ih
    obtain rfl := hu_eq_z u hu
    let c_out : Clause V := c_prem.filter fun l => decide (l.1 ≠ u)
    let b_rule := decide ((u, false) ∈ c_prem)
    have hcout_vars : ∀ l ∈ c_out, l.1 ∈ xs := fun l hl => by
      obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
      have hmem : l.1 ∈ xs ∨ l.1 = u ∨ l.1 ∈ ts := by
        simpa [PCNF.prefVars, hpref] using hwf.2 l.1 (hprev.fst_mem_vars hcin hl1)
      rcases hmem with hx | rfl | ht
      · exact hx
      · exact absurd rfl (of_decide_eq_true hl2)
      · have hwx : l.1 ∉ xs := fun hx => hdisj l.1 hx l.1 (List.mem_cons_of_mem u ht) rfl
        have hwz : l.1 ≠ u := fun heq => hz_ts (heq ▸ ht)
        have hlv := hred l hl1 (by simp [PCNF.isEx, hpref, PCNF.quantOf?, hwx, hwz, ht])
        rw [hlt_z] at hlv
        simp only [PCNF.level, hpref, PCNF.quantOf?, hwx, hwz, ht, ↓reduceIte,
          List.mem_singleton, Option.map_some] at hlv
        omega
    refine ⟨rules ++ [(c_out, b_rule)], by simpa using Nat.succ_le_succ hlen,
      fun r hr l hl => (List.mem_append.1 hr).elim (fun h1 => hvars r h1 l hl) fun h2 => by
        obtain rfl := List.mem_singleton.1 h2
        exact hcout_vars l hl,
      fun α τ hα hmat => ?_⟩
    obtain ⟨hA, hB⟩ := hinv α τ hα hmat
    have hcout_eq : c_out.eval τ = c_out.eval α := Bool.eq_iff_iff.2 <| by
      simp only [Clause.eval_eq_true_iff]
      exact exists_congr fun l => and_congr_right fun hl => by rw [hα l.1 (hcout_vars l hl)]
    refine ⟨fun hex_new => ?_, fun hall_new c' hc' => (List.mem_cons.1 hc').elim
      (· ▸ hcout_eq.trans (hall_new (c_out, b_rule) (by simp)))
      (hB (fun r hr => hall_new r (List.mem_append_left _ hr)) c')⟩
    rw [evalClauseDL_append_singleton]
    by_cases hprev_ex : ∃ r ∈ rules, r.1.eval α = false
    · simpa [hprev_ex] using hA hprev_ex
    · have hall_prev : ∀ r ∈ rules, r.1.eval α = true := fun r hr =>
        Bool.eq_true_of_not_eq_false fun hrf => hprev_ex ⟨r, hr, hrf⟩
      have hcout_false : c_out.eval α = false := by
        obtain ⟨r, hr, hrf⟩ := hex_new
        rcases List.mem_append.1 hr with hr1 | hr2
        · exact absurd ⟨r, hr1, hrf⟩ hprev_ex
        · obtain rfl := List.mem_singleton.1 hr2
          exact hrf
      simp only [hprev_ex, hcout_false, ↓reduceIte]
      exact univRed_rule_ne_val (hprev.isTautClause_eq_false hcin)
        (hB hall_prev c_prem hcin) (hcout_eq.trans hcout_false)

/-- **Strategy Extraction for `QU-Resolution`** ([BeyersdorffChewJanota2019]):
from any `QU-Resolution` refutation of size `s` of a `∃ X ∀ z ∃ T` formula `Φ`, extract a
`ClauseDecisionList` of length `≤ ls.length` mentioning only outer existential variables `X` that
computes a winning response `z` falsifying `∃ T. Φ.matrix` on every assignment `α` to `X`. -/
theorem strategyExtraction_quRes_clauseDL {Φ : PCNF V} {xs ts : List V} {z : V}
    {ls : List (Clause V)}
    (hpref : Φ.pref = [(true, xs), (false, [z]), (true, ts)])
    (hwf : Φ.WellFormed) (hpf : Φ.IsProof true ls) (hnil : [] ∈ ls) :
    ∃ dl : ClauseDecisionList V,
      dl.rules.length ≤ ls.length ∧
      (∀ r ∈ dl.rules, ∀ l ∈ r.1, l.1 ∈ xs) ∧
      ∀ (α τ : V → Bool),
        (∀ x ∈ xs, τ x = α x) →
        Φ.matrix.eval τ = true →
        evalClauseDL dl α ≠ τ z := by
  obtain ⟨rules, hlen, hvars, hinv⟩ := strategyExtraction_aux hpref hwf hpf
  refine ⟨⟨rules, false⟩, hlen, hvars, fun α τ hα hmat =>
    let ⟨hA, hB⟩ := hinv α τ hα hmat
    hA <| by_contra fun hnot => by
      have he := hB (fun r hr => Bool.eq_true_of_not_eq_false fun hrf => hnot ⟨r, hr, hrf⟩) [] hnil
      simp at he⟩

private def clauseSepComp {V X Y : Type*} (part : V → Option (X ⊕ Y)) (c : Clause V) :
    Cslib.SeparableComparison (X → Bool) (Y → Bool) where
  left x := -(c.map fun l =>
    match part l.1 with
    | some (Sum.inl i) => if x i == l.2 then (1 : ℝ) else 0
    | some (Sum.inr _) => 0
    | none => if !l.2 then (1 : ℝ) else 0).sum
  right y := -(c.map fun l =>
    match part l.1 with
    | some (Sum.inr j) => if y j == l.2 then (1 : ℝ) else 0
    | _ => 0).sum
  threshold := 0

/-- Variable assignment induced by a partition map `part : V → Option (X ⊕ Y)` on `(x, y)`. -/
@[expose] def partAssign {V X Y : Type*} (part : V → Option (X ⊕ Y))
    (x : X → Bool) (y : Y → Bool) (v : V) : Bool :=
  match part v with
  | some (Sum.inl i) => x i
  | some (Sum.inr j) => y j
  | none => false

private theorem clauseSepComp_sum_props {V X Y : Type*} (part : V → Option (X ⊕ Y))
    (c : Clause V) (x : X → Bool) (y : Y → Bool) :
    (clauseSepComp part c).left x + (clauseSepComp part c).right y ≤ 0 ∧
      ((0 : ℝ) ≤ (clauseSepComp part c).left x + (clauseSepComp part c).right y ↔
        c.eval (partAssign part x y) = false) := by
  induction c with
  | nil => simp [clauseSepComp]
  | cons l rest ih =>
    have hstep : (clauseSepComp part (l :: rest)).left x +
        (clauseSepComp part (l :: rest)).right y =
        (-(if Literal.eval (partAssign part x y) l then (1 : ℝ) else 0)) +
          ((clauseSepComp part rest).left x + (clauseSepComp part rest).right y) := by
      simp only [clauseSepComp, List.map_cons, List.sum_cons]
      have hterm :
          (match part l.1 with
            | some (Sum.inl i) => if (x i == l.2) = true then (1 : ℝ) else 0
            | some (Sum.inr _) => 0
            | none => if (!l.2) = true then (1 : ℝ) else 0) +
          (match part l.1 with
            | some (Sum.inr j) => if (y j == l.2) = true then (1 : ℝ) else 0
            | _ => 0) =
          if Literal.eval (partAssign part x y) l = true then (1 : ℝ) else 0 := by
        cases hp : part l.1 with
        | none => cases pol : l.2 <;> simp [partAssign, hp, Literal.eval, pol]
        | some s =>
          cases s with
          | inl i => cases pol : l.2 <;> cases hxi : x i <;>
              simp [partAssign, hp, Literal.eval, pol, hxi]
          | inr j => cases pol : l.2 <;> cases hyj : y j <;>
              simp [partAssign, hp, Literal.eval, pol, hyj]
      linarith
    rw [hstep, Clause.eval_cons]
    cases hl : Literal.eval (partAssign part x y) l
    · simpa using ih
    · simp only [↓reduceIte, Bool.true_or, Bool.true_eq_false, iff_false, not_le]
      exact ⟨by linarith [ih.1], by linarith [ih.1]⟩

/-- Convert any `ClauseDecisionList` partitioned across two variable sets `X` and `Y` into a
canonical `Cslib.DecisionTree` over `Cslib.SeparableComparison (X → Bool) (Y → Bool)` satisfying
`IsDecisionList` with depth at most `dl.rules.length`. -/
theorem exists_isDecisionList_separable_of_clauseDL {V X Y : Type*} (part : V → Option (X ⊕ Y))
    (dl : ClauseDecisionList V) :
    ∃ t : Cslib.DecisionTree (Cslib.SeparableComparison (X → Bool) (Y → Bool)) Bool,
      t.IsDecisionList ∧ t.depth ≤ dl.rules.length ∧
      ∀ (x : X → Bool) (y : Y → Bool),
        (t.eval fun q => q.eval x y) = evalClauseDL dl (partAssign part x y) := by
  rcases dl with ⟨rules, d⟩
  induction rules with
    | nil =>
      exact ⟨.leaf d, by simp [Cslib.DecisionTree.IsDecisionList], by simp, by simp [evalClauseDL]⟩
    | cons r rs ih =>
      obtain ⟨t, ht_dl, ht_depth, ht_eval⟩ := ih
      refine ⟨.node (clauseSepComp part r.1) t (.leaf r.2), Or.inr ⟨rfl, ht_dl⟩, ?_, fun x y => ?_⟩
      · dsimp only at ht_depth
        simp only [Cslib.DecisionTree.depth, List.length_cons]
        omega
      have hiff : (clauseSepComp part r.1).eval x y = true ↔
          r.1.eval (partAssign part x y) = false := by
        simpa [Cslib.SeparableComparison.eval, clauseSepComp] using
          (clauseSepComp_sum_props part r.1 x y).2
      simp only [Cslib.DecisionTree.eval, evalClauseDL, List.foldr_cons, ht_eval]
      cases hq : (clauseSepComp part r.1).eval x y
      · have hne : r.1.eval (partAssign part x y) ≠ false :=
          fun hf => by simpa [hq] using hiff.2 hf
        simp [hne]
      · simp [hiff.1 hq]

end Cslib.Logic.PL.QBF
