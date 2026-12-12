/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Frege.ListConnectives
public import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Propositional Reflection Principle for Resolution (`RFN(Res)`) in Extended Frege

Formulates the explicit propositional reflection principle `rfnResolution n m s hs` for `s`-line
Resolution refutations of `m`-clause CNFs over `n` variables, proves that `rfnResolution` is a
propositional tautology, and constructs explicit polynomial-symbol-size `O((n + m + s + 1) ^ 8)`
Extended Frege (`EF`) proofs of `rfnResolution` using `2 + s` fresh extension atoms to keep the
inductive line-truth invariants of constant formula size.

## Main definitions

* `Cslib.Logic.PL.EF.ResRFNVar`, `Cslib.Logic.PL.EF.ResRFNVar.toNat`: variable namespace for
  `rfnResolution` and its canonical injective `ℕ` encoding.
* `Cslib.Logic.PL.EF.resClauseSatOf`, `Cslib.Logic.PL.EF.resCnfSatFormula`: bit-matrix clause and
  CNF satisfaction formulas.
* `Cslib.Logic.PL.EF.resSameClause`, `Cslib.Logic.PL.EF.resIsResolventOf`,
  `Cslib.Logic.PL.EF.resStepValidFormula`, `Cslib.Logic.PL.EF.resEmptyLineFormula`,
  `Cslib.Logic.PL.EF.resProofValidFormula`: propositional encoding of Resolution refutation
  validity.
* `Cslib.Logic.PL.EF.rfnResolution`: `resProofValidFormula n m s hs → resCnfSatFormula n m s → ⊥`.
* `Cslib.Logic.PL.EF.resExtBase`: the `2 + s` fresh `EF` extension definitions abbreviating proof
  validity, CNF satisfaction, and each proof line's clause satisfaction.

## Main results

* `Cslib.Logic.PL.EF.eval_rfnResolution_eq_true`: `rfnResolution n m s hs` is a tautology.
* `Cslib.Logic.PL.EF.size_resProofValidFormula_le`: `O((n + m + s + 1) ^ 5)` formula-size bound.
* `Cslib.Logic.PL.EF.isResBitVar_of_mem_atoms_proofValid`: every atom of `resProofValidFormula`
  is a clause/line literal bit (excluding assignment and extension atoms).
* `Cslib.Logic.PL.EF.derivableInSize_rfnResolution`: explicit `O((n + m + s + 1) ^ 8)`-symbol
  closed `EF` proofs of `rfnResolution n m s hs`.
-/

public section

namespace Cslib.Logic.PL.EF

open Cslib.Logic.PL Frege Formula

/-! ### Variable namespace, Resolution reflection formulas, and semantic evaluation -/

/-- Variable namespace for the explicit propositional reflection principle `rfnResolution` on
`s`-line Resolution proofs of `m`-clause CNFs over `n` variables, with `2 + s` extension
atoms (`extValid`, `extSat`, `extLine t`). -/
inductive ResRFNVar (n m s : ℕ) : Type
  /-- Positive occurrence of variable `i` in initial clause `j`. -/
  | posInit (j : Fin m) (i : Fin n)
  /-- Negative occurrence of variable `i` in initial clause `j`. -/
  | negInit (j : Fin m) (i : Fin n)
  /-- Positive occurrence of variable `i` in proof line `t`. -/
  | posLine (t : Fin s) (i : Fin n)
  /-- Negative occurrence of variable `i` in proof line `t`. -/
  | negLine (t : Fin s) (i : Fin n)
  /-- Truth assignment bit `α(i)`. -/
  | val (i : Fin n)
  /-- Fresh extension atom abbreviating `resProofValidFormula`. -/
  | extValid
  /-- Fresh extension atom abbreviating `resCnfSatFormula`. -/
  | extSat
  /-- Fresh extension atom abbreviating clause satisfaction of proof line `t`. -/
  | extLine (t : Fin s)
  deriving DecidableEq

/-- Canonical injective embedding `ResRFNVar n m s → ℕ` sending `val i` to `i.val`. -/
@[expose] def ResRFNVar.toNat {n m s : ℕ} : ResRFNVar n m s → ℕ
  | .val i => i.val
  | .posInit j i => n + Nat.pair 0 (Nat.pair j.val i.val)
  | .negInit j i => n + Nat.pair 1 (Nat.pair j.val i.val)
  | .posLine t i => n + Nat.pair 2 (Nat.pair t.val i.val)
  | .negLine t i => n + Nat.pair 3 (Nat.pair t.val i.val)
  | .extValid => n + Nat.pair 4 0
  | .extSat => n + Nat.pair 5 0
  | .extLine t => n + Nat.pair 6 t.val

/-- `ResRFNVar.toNat` is injective. -/
theorem ResRFNVar.toNat_injective {n m s : ℕ} :
    Function.Injective (ResRFNVar.toNat (n := n) (m := m) (s := s)) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [ResRFNVar.toNat, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at h
  all_goals first
    | rfl
    | exact congrArg ResRFNVar.val (Fin.ext h)
    | exact congrArg₂ _ (Fin.ext h.2.1) (Fin.ext h.2.2)
    | exact congrArg _ (Fin.ext h.2)
    | exact absurd h.1 (by decide)
    | exact absurd h (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)))
    | exact absurd h.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)))

/-- Clause-satisfaction formula for a bit-encoded clause `(p, q)` under assignment `val`. -/
@[expose] def resClauseSatOf {n m s : ℕ} (p q : Fin n → ResRFNVar n m s) :
    Formula (ResRFNVar n m s) :=
  orList <| (List.finRange n).map fun i =>
    .or (.and (var (p i)) (var (.val i)))
      (.and (var (q i)) (Proposition.neg (var (.val i))))

/-- Conjunction asserting that `val` satisfies all `m` initial clauses. -/
@[expose] def resCnfSatFormula (n m s : ℕ) : Formula (ResRFNVar n m s) :=
  andList <| (List.finRange m).map fun j =>
    resClauseSatOf (.posInit j) (.negInit j)

/-- Propositional assertion that clause `(pC, qC)` subsumes (contains every literal of)
clause `(pA, qA)`. -/
@[expose] def resSameClause {n m s : ℕ} (pA qA pC qC : Fin n → ResRFNVar n m s) :
    Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    .and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))

/-- Propositional assertion that clause `(pC, qC)` is a weakening-sound resolvent of `(pA, qA)` and
`(pB, qB)` on pivot variable `v` (retaining `-v` from `A`, `+v` from `B`, and all non-pivot
literals from `A` and `B`, without requiring the pivot literals to occur in `A` or `B`). -/
@[expose] def resIsResolventOf {n m s : ℕ}
    (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n) :
    Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    if i = v then
      .and (imp (var (qA i)) (var (qC i))) (imp (var (pB i)) (var (pC i)))
    else
      .and (.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i))))
        (.and (imp (var (pB i)) (var (pC i))) (imp (var (qB i)) (var (qC i))))

/-- Propositional assertion that proof line `t` contains either a weakening of an initial clause
`j : Fin m` or a weakening-sound resolvent of two earlier lines `a, b < t` on some pivot
`v : Fin n`. -/
@[expose] def resStepValidFormula {n m s : ℕ} (t : Fin s) : Formula (ResRFNVar n m s) :=
  .or
    (orList <| (List.finRange m).map fun j =>
      resSameClause (.posInit j) (.negInit j) (.posLine t) (.negLine t))
    (orList <| (List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v)

/-- Propositional assertion that proof line `t` is the empty clause (all literal bits `false`). -/
@[expose] def resEmptyLineFormula {n m s : ℕ} (t : Fin s) : Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    .and (Proposition.neg (var (.posLine t i))) (Proposition.neg (var (.negLine t i)))

/-- Propositional assertion that lines `0, …, s - 1` form a valid Resolution refutation of the
`m`-clause CNF encoded by `(posInit, negInit)` ending with the empty clause at line `s - 1`. -/
@[expose] def resProofValidFormula (n m s : ℕ) (hs : 0 < s) : Formula (ResRFNVar n m s) :=
  .and (andList <| (List.finRange s).map resStepValidFormula)
    (resEmptyLineFormula ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)

/-- **Explicit propositional reflection principle for Resolution (`RFN(Res)`)**: asserts that no
truth assignment makes `resProofValidFormula n m s hs` and `resCnfSatFormula n m s` simultaneously
`true`. -/
@[expose] def rfnResolution (n m s : ℕ) (hs : 0 < s) : Formula (ResRFNVar n m s) :=
  imp (resProofValidFormula n m s hs) (imp (resCnfSatFormula n m s) ⊥)

/-- Boolean evaluation characterization of `resClauseSatOf`. -/
theorem eval_resClauseSatOf {n m s : ℕ} (p q : Fin n → ResRFNVar n m s)
    (σ : ResRFNVar n m s → Bool) :
    (resClauseSatOf p q).eval σ = true ↔
      ∃ i : Fin n, (σ (p i) = true ∧ σ (.val i) = true) ∨
        (σ (q i) = true ∧ σ (.val i) = false) := by
  simp only [resClauseSatOf, eval_orList, List.any_eq_true, List.mem_map, List.mem_finRange,
    true_and, exists_exists_eq_and, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
    Proposition.eval_atom_bool, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true']

/-- Boolean evaluation characterization of `resSameClause`. -/
theorem eval_resSameClause {n m s : ℕ} (pA qA pC qC : Fin n → ResRFNVar n m s)
    (σ : ResRFNVar n m s → Bool) :
    (resSameClause pA qA pC qC).eval σ = true ↔
      ∀ i : Fin n, (σ (pA i) = true → σ (pC i) = true) ∧ (σ (qA i) = true → σ (qC i) = true) := by
  simp only [resSameClause, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, Proposition.eval_and_bool,
    Proposition.eval_imp_bool, Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine forall_congr' fun i => and_congr ?_ ?_ <;>
    (cases σ (pA i) <;> cases σ (pC i) <;> cases σ (qA i) <;> cases σ (qC i) <;> simp)

/-- Boolean evaluation characterization of `resIsResolventOf`. -/
theorem eval_resIsResolventOf {n m s : ℕ} (pA qA pB qB pC qC : Fin n → ResRFNVar n m s)
    (v : Fin n) (σ : ResRFNVar n m s → Bool) :
    (resIsResolventOf pA qA pB qB pC qC v).eval σ = true ↔
      (σ (qA v) = true → σ (qC v) = true) ∧ (σ (pB v) = true → σ (pC v) = true) ∧
      ∀ i : Fin n, i ≠ v →
        (σ (pA i) = true → σ (pC i) = true) ∧ (σ (qA i) = true → σ (qC i) = true) ∧
        (σ (pB i) = true → σ (pC i) = true) ∧ (σ (qB i) = true → σ (qC i) = true) := by
  have himp : ∀ a b : Bool, (a = false ∨ b = true) ↔ (a = true → b = true) := by
    intro a b; cases a <;> cases b <;> simp
  simp only [resIsResolventOf, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    have hv := h v
    simp only [↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
      Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', himp] at hv
    refine ⟨hv.1, hv.2, fun i hi => ?_⟩
    have hi' := h i
    simp only [hi, ↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
      Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', himp] at hi'
    exact ⟨hi'.1.1, hi'.1.2, hi'.2.1, hi'.2.2⟩
  · rintro ⟨hqv, hpv, hne⟩ i
    by_cases hiv : i = v
    · subst hiv
      simp only [↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
        Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', himp]
      exact ⟨hqv, hpv⟩
    · simp only [hiv, ↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
        Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', himp]
      obtain ⟨h1, h2, h3, h4⟩ := hne i hiv
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- Boolean evaluation characterization of `resEmptyLineFormula`. -/
theorem eval_resEmptyLineFormula {n m s : ℕ} (t : Fin s) (σ : ResRFNVar n m s → Bool) :
    (resEmptyLineFormula t).eval σ = true ↔
      ∀ i : Fin n, σ (.posLine t i) = false ∧ σ (.negLine t i) = false := by
  simp only [resEmptyLineFormula, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, Proposition.eval_and_bool,
    Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
    Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_false, Bool.not_eq_true']

/-- `rfnResolution n m s hs` is a propositional tautology for all `n, m` and `s > 0`. -/
theorem eval_rfnResolution_eq_true {n m s : ℕ} (hs : 0 < s) (σ : ResRFNVar n m s → Bool) :
    (rfnResolution n m s hs).eval σ = true := by
  simp only [rfnResolution, Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.or_eq_true,
    Bool.not_eq_true']
  by_cases hVal : (resProofValidFormula n m s hs).eval σ = true
  · right
    by_cases hSat : (resCnfSatFormula n m s).eval σ = true
    · exfalso
      simp only [resProofValidFormula, Proposition.eval_and_bool, Bool.and_eq_true,
        eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff] at hVal
      obtain ⟨hSteps, hEmpty⟩ := hVal
      rw [eval_resEmptyLineFormula] at hEmpty
      simp only [resCnfSatFormula, eval_andList, List.all_eq_true, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff] at hSat
      have hInd : ∀ t : ℕ, (ht : t < s) →
          (resClauseSatOf (.posLine ⟨t, ht⟩) (.negLine ⟨t, ht⟩)).eval σ = true := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          have hst := hSteps ⟨t, ht⟩
          simp only [resStepValidFormula, Proposition.eval_or_bool, Bool.or_eq_true, eval_orList,
            List.any_eq_true, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hst
          rcases hst with ⟨_, ⟨j, rfl⟩, hSame⟩ | ⟨_, ⟨a, b, v, rfl⟩, hRes⟩
          · rw [eval_resSameClause] at hSame
            obtain ⟨i, hi⟩ := (eval_resClauseSatOf _ _ σ).1 (hSat j)
            exact (eval_resClauseSatOf _ _ σ).2 ⟨i,
              hi.imp (fun h => ⟨(hSame i).1 h.1, h.2⟩) (fun h => ⟨(hSame i).2 h.1, h.2⟩)⟩
          · obtain ⟨hqv, hpv, hne⟩ := (eval_resIsResolventOf _ _ _ _ _ _ _ σ).1 hRes
            cases hv : σ (.val v)
            · obtain ⟨i, hi⟩ := (eval_resClauseSatOf _ _ σ).1 (ih a.val a.isLt (a.isLt.trans ht))
              refine (eval_resClauseSatOf _ _ σ).2 ⟨i, ?_⟩
              by_cases hiv : i = v
              · subst hiv; rcases hi with ⟨_, htrue⟩ | ⟨hq, hfalse⟩
                · exact absurd (hv.symm.trans htrue) (by decide)
                · exact Or.inr ⟨hqv hq, hfalse⟩
              · exact hi.imp (fun h => ⟨(hne i hiv).1 h.1, h.2⟩)
                  (fun h => ⟨(hne i hiv).2.1 h.1, h.2⟩)
            · obtain ⟨i, hi⟩ := (eval_resClauseSatOf _ _ σ).1 (ih b.val b.isLt (b.isLt.trans ht))
              refine (eval_resClauseSatOf _ _ σ).2 ⟨i, ?_⟩
              by_cases hiv : i = v
              · subst hiv; rcases hi with ⟨hp, htrue⟩ | ⟨_, hfalse⟩
                · exact Or.inl ⟨hpv hp, htrue⟩
                · exact absurd (hv.symm.trans hfalse) (by decide)
              · exact hi.imp (fun h => ⟨(hne i hiv).2.2.1 h.1, h.2⟩)
                  (fun h => ⟨(hne i hiv).2.2.2 h.1, h.2⟩)
      obtain ⟨i, ⟨hp, _⟩ | ⟨hq, _⟩⟩ :=
        (eval_resClauseSatOf _ _ σ).1 (hInd (s - 1) (Nat.sub_lt hs Nat.one_pos))
      · exact absurd ((hEmpty i).1.symm.trans hp) (by decide)
      · exact absurd ((hEmpty i).2.symm.trans hq) (by decide)
    · left; exact Bool.eq_false_iff.2 hSat
  · left; exact Bool.eq_false_iff.2 hVal

/-! ### Formula size bounds and atom classification -/

private theorem scale_mul_le {s C a c B : ℕ} (hs : s ≤ C * a) (ha : a ≤ c * B) :
    s ≤ c * C * B :=
  hs.trans ((Nat.mul_le_mul_left C ha).trans (by ring_nf; exact le_rfl))

private theorem scale_mul_sq_coef_le {s C a b c B : ℕ}
    (hs : s ≤ C * a * b) (ha : a ≤ B) (hb : b ≤ c * B) : s ≤ c * C * B ^ 2 := by
  have h1 : a * b ≤ c * B ^ 2 :=
    (Nat.mul_le_mul ha hb).trans (by ring_nf; exact le_rfl)
  exact scale_mul_le (by rw [← mul_assoc]; exact hs) h1

private theorem forall_fin3_le {V : Type*} {a b c : Formula V} {M : ℕ}
    (h0 : a.size ≤ M) (h1 : b.size ≤ M) (h2 : c.size ≤ M) :
    ∀ k : Fin 3, (![a, b, c] k).size ≤ M :=
  fun k => by fin_cases k <;> assumption

private theorem forall_fin4_le {V : Type*} {a b c d : Formula V} {M : ℕ}
    (h0 : a.size ≤ M) (h1 : b.size ≤ M) (h2 : c.size ≤ M) (h3 : d.size ≤ M) :
    ∀ k : Fin 4, (![a, b, c, d] k).size ≤ M :=
  fun k => by fin_cases k <;> assumption

private theorem forall_fin5_le {V : Type*} {a b c d e : Formula V} {M : ℕ}
    (h0 : a.size ≤ M) (h1 : b.size ≤ M) (h2 : c.size ≤ M) (h3 : d.size ≤ M) (h4 : e.size ≤ M) :
    ∀ k : Fin 5, (![a, b, c, d, e] k).size ≤ M :=
  fun k => by fin_cases k <;> assumption

private theorem forall_fin6_le {V : Type*} {a b c d e f : Formula V} {M : ℕ}
    (h0 : a.size ≤ M) (h1 : b.size ≤ M) (h2 : c.size ≤ M)
    (h3 : d.size ≤ M) (h4 : e.size ≤ M) (h5 : f.size ≤ M) :
    ∀ k : Fin 6, (![a, b, c, d, e, f] k).size ≤ M :=
  fun k => by fin_cases k <;> assumption

/-- Linear size bound `≤ 12 * n + 1` on `resClauseSatOf`. -/
theorem size_resClauseSatOf_le {n m s : ℕ} (p q : Fin n → ResRFNVar n m s) :
    (resClauseSatOf p q).size ≤ 12 * n + 1 := by
  unfold resClauseSatOf
  refine (Frege.size_orList_le (M := 11) fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  simp only [Proposition.size]
  omega

/-- Bilinear size bound `≤ 14 * (m + 1) * (n + 1)` on `resCnfSatFormula`. -/
theorem size_resCnfSatFormula_le (n m s : ℕ) :
    (resCnfSatFormula n m s).size ≤ 14 * (m + 1) * (n + 1) := by
  unfold resCnfSatFormula
  refine (Frege.size_andList_le (M := 12 * n + 1) fun φ hφ => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact size_resClauseSatOf_le _ _
  · simp only [List.length_map, List.length_finRange]
    nlinarith

/-- Linear size bound `≤ 10 * n + 3` on `resSameClause`. -/
theorem size_resSameClause_le {n m s : ℕ} (pA qA pC qC : Fin n → ResRFNVar n m s) :
    (resSameClause pA qA pC qC).size ≤ 10 * n + 3 := by
  unfold resSameClause
  refine (Frege.size_andList_le (M := 9) fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  simp only [Proposition.size]
  omega

/-- Linear size bound `≤ 18 * n + 3` on `resIsResolventOf`. -/
theorem size_resIsResolventOf_le {n m s : ℕ}
    (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n) :
    (resIsResolventOf pA qA pB qB pC qC v).size ≤ 18 * n + 3 := by
  unfold resIsResolventOf
  refine (Frege.size_andList_le (M := 17) fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  split_ifs <;> simp only [Proposition.size] <;> omega

/-- Linear size bound `≤ 10 * n + 3` on `resEmptyLineFormula`. -/
theorem size_resEmptyLineFormula_le {n m s : ℕ} (t : Fin s) :
    (resEmptyLineFormula (n := n) (m := m) (s := s) t).size ≤ 10 * n + 3 := by
  unfold resEmptyLineFormula
  refine (Frege.size_andList_le (M := 9) fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  simp only [Proposition.size]
  omega

private theorem length_flatMap_le {α β : Type*} {l : List α} {f : α → List β} {k : ℕ}
    (hf : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    omega

private theorem length_resStep_right_le {n m s : ℕ} (t : Fin s) :
    ((List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf (n := n) (m := m) (s := s)
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v).length ≤ s * s * n := by
  refine (length_flatMap_le (k := t.val * n) fun a _ => ?_).trans ?_
  · refine (length_flatMap_le (k := n) fun b _ => ?_).trans (by simp)
    simp only [List.length_map, List.length_finRange]; exact le_rfl
  · rw [List.length_finRange]
    have ht : t.val ≤ s := Nat.le_of_lt t.isLt
    exact (Nat.mul_le_mul ht (Nat.mul_le_mul_right n ht)).trans (by ring_nf; exact le_rfl)

private theorem size_resStep_left_le {n m s : ℕ} (t : Fin s) :
    (orList ((List.finRange m).map fun j =>
      resSameClause (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
        (.posLine t) (.negLine t))).size ≤ 15 * (n + m + s + 1) ^ 4 := by
  refine (Frege.size_orList_le (M := 10 * n + 3) fun φ hφ => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ; exact size_resSameClause_le _ _ _ _
  · simp only [List.length_map, List.length_finRange]
    let N := n + m + s + 1
    have h1 : m * n ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    have h2 : m ≤ N ^ 2 :=
      (by dsimp only [N]; omega : m ≤ N).trans (Nat.le_self_pow (by decide) N)
    have h3 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by dsimp only [N]; omega)
    have h4 : m * (10 * n + 3 + 1) = 10 * (m * n) + 4 * m := by ring
    have h15 := Nat.mul_le_mul_left 15 (Nat.pow_le_pow_right (by dsimp only [N]; omega : 1 ≤ N)
      (by omega : 2 ≤ 4))
    change _ ≤ 15 * N ^ 4
    omega

private theorem size_resStep_right_le {n m s : ℕ} (t : Fin s) :
    (orList ((List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf (n := n) (m := m) (s := s)
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v)).size ≤ 24 * (n + m + s + 1) ^ 4 := by
  refine (Frege.size_orList_le (M := 18 * n + 3) fun φ hφ => ?_).trans ?_
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hφ
    obtain ⟨a, b, v, rfl⟩ := hφ; exact size_resIsResolventOf_le _ _ _ _ _ _ _
  · have hlen := length_resStep_right_le (n := n) (m := m) (s := s) t
    let N := n + m + s + 1
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1
    have h1 : s * s ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    have h2 : n * (18 * n + 4) ≤ 22 * N ^ 2 := by
      have hnn : n * n ≤ N ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
      have hn2 : n ≤ N ^ 2 :=
        (by dsimp only [N]; omega : n ≤ N).trans (Nat.le_self_pow (by decide) N)
      have heq : n * (18 * n + 4) = 18 * (n * n) + 4 * n := by ring
      omega
    have h3 : (s * s * n) * (18 * n + 4) ≤ 22 * N ^ 4 := by
      calc (s * s * n) * (18 * n + 4) = (s * s) * (n * (18 * n + 4)) := by ring
        _ ≤ N ^ 2 * (22 * N ^ 2) := Nat.mul_le_mul h1 h2
        _ = 22 * N ^ 4 := by ring
    have hmul : _ * (18 * n + 3 + 1) ≤ (s * s * n) * (18 * n + 4) := Nat.mul_le_mul_right _ hlen
    change _ ≤ 24 * N ^ 4
    omega

/-- Quartic size bound `≤ 40 * (n + m + s + 1) ^ 4` on `resStepValidFormula`. -/
theorem size_resStepValidFormula_le {n m s : ℕ} (t : Fin s) :
    (resStepValidFormula (n := n) (m := m) (s := s) t).size ≤ 40 * (n + m + s + 1) ^ 4 := by
  unfold resStepValidFormula
  simp only [Proposition.size]
  have hL := size_resStep_left_le (n := n) (m := m) (s := s) t
  have hR := size_resStep_right_le (n := n) (m := m) (s := s) t
  have h1N4 : 1 ≤ (n + m + s + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

/-- Quintic size bound `≤ 60 * (n + m + s + 1) ^ 5` on `resProofValidFormula`. -/
theorem size_resProofValidFormula_le (n m s : ℕ) (hs : 0 < s) :
    (resProofValidFormula n m s hs).size ≤ 60 * (n + m + s + 1) ^ 5 := by
  let N := n + m + s + 1
  let xs := (List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s))
  have hsteps := Frege.size_andList xs
  have hss := Frege.proofSize_le_mul (L := xs) (w := 40 * N ^ 4) fun φ hφ => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hφ
    exact size_resStepValidFormula_le t
  have hlen : xs.length = s := by simp [xs]
  rw [hlen] at hsteps hss
  have hempty := size_resEmptyLineFormula_le (n := n) (m := m) (s := s)
    ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hmul : s * (40 * N ^ 4) ≤ 40 * N ^ 5 := by
    calc s * (40 * N ^ 4) = 40 * (s * N ^ 4) := by ring
      _ ≤ 40 * (N * N ^ 4) :=
          Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ (by dsimp only [N]; omega))
      _ = 40 * N ^ 5 := by ring
  have hN5 : N ≤ N ^ 5 := Nat.le_self_pow (by decide) N
  change (Proposition.and (andList xs)
    (resEmptyLineFormula ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)).size ≤ 60 * N ^ 5
  simp only [Proposition.size]
  have : s + 3 + (10 * n + 3) + 1 ≤ 20 * N := by dsimp only [N]; omega
  omega

/-- Predicate distinguishing clause/proof-line literal-bit atoms from assignment and extension
atoms. -/
@[expose] def isResBitVar {n m s : ℕ} : ResRFNVar n m s → Bool
  | .posInit _ _ | .negInit _ _ | .posLine _ _ | .negLine _ _ => true
  | .val _ | .extValid | .extSat | .extLine _ => false

/-- Predicate distinguishing non-extension base atoms (literal bits and `val`) from `EF` extension
atoms (`extValid`, `extSat`, `extLine`). -/
@[expose] def isResBaseVar {n m s : ℕ} : ResRFNVar n m s → Bool
  | .val _ => true
  | v => isResBitVar v

/-- Every atom occurring in `resProofValidFormula n m s hs` is a clause/proof-line literal bit
(excluding `val` and all `EF` extension atoms). -/
theorem isResBitVar_of_mem_atoms_proofValid {n m s : ℕ} {hs : 0 < s}
    {v : ResRFNVar n m s} (hv : v ∈ (resProofValidFormula n m s hs).atoms) :
    isResBitVar v = true := by
  simp only [resProofValidFormula, Proposition.atoms, List.mem_append] at hv
  rcases hv with hSteps | hEmpty
  · simp only [mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and] at hSteps
    obtain ⟨_, ⟨t, rfl⟩, hvt⟩ := hSteps
    simp only [resStepValidFormula, Proposition.atoms, List.mem_append, mem_atoms_orList_iff,
      List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hvt
    rcases hvt with ⟨_, ⟨j, rfl⟩, hvs⟩ | ⟨_, ⟨a, b, w, rfl⟩, hvr⟩
    · simp only [resSameClause, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
        true_and] at hvs
      obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hvs
      simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hvi
      rcases hvi with (rfl | rfl) | (rfl | rfl) <;> rfl
    · simp only [resIsResolventOf, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
        true_and] at hvr
      obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hvr
      split_ifs at hvi
      · simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hvi
        rcases hvi with (rfl | rfl) | (rfl | rfl) <;> rfl
      · simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hvi
        rcases hvi with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> rfl
  · simp only [resEmptyLineFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
      true_and] at hEmpty
    obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hEmpty
    simp only [Proposition.atoms, List.append_nil, List.mem_append, List.mem_singleton] at hvi
    rcases hvi with rfl | rfl <;> rfl

/-- Every atom occurring in `resProofValidFormula n m s hs` is a non-extension base atom. -/
theorem isResBaseVar_of_mem_atoms_proofValid {n m s : ℕ} {hs : 0 < s}
    {v : ResRFNVar n m s} (hv : v ∈ (resProofValidFormula n m s hs).atoms) :
    isResBaseVar v = true := by
  have hb := isResBitVar_of_mem_atoms_proofValid hv
  cases v <;> simp_all [isResBitVar, isResBaseVar]

/-- Truth-assignment atoms `ResRFNVar.val i` never occur in `resProofValidFormula`. -/
theorem val_not_mem_atoms_proofValid {n m s : ℕ} {hs : 0 < s} (i : Fin n) :
    ResRFNVar.val i ∉ (resProofValidFormula n m s hs).atoms :=
  fun hv => by simpa [isResBitVar] using isResBitVar_of_mem_atoms_proofValid hv

/-- Every atom of `resClauseSatOf p q` is a base atom whenever `p` and `q` map into base atoms. -/
theorem isResBaseVar_of_mem_atoms_clauseSat {n m s : ℕ} {p q : Fin n → ResRFNVar n m s}
    (hp : ∀ i, isResBaseVar (p i) = true) (hq : ∀ i, isResBaseVar (q i) = true)
    {v : ResRFNVar n m s} (hv : v ∈ (resClauseSatOf p q).atoms) : isResBaseVar v = true := by
  simp only [resClauseSatOf, mem_atoms_orList_iff, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hv
  simp only [Proposition.atoms, List.append_nil, List.mem_append, List.mem_singleton] at hvi
  rcases hvi with (rfl | rfl) | (rfl | rfl)
  · exact hp i
  · rfl
  · exact hq i
  · rfl

/-- Every atom of `resCnfSatFormula n m s` is a non-extension base atom. -/
theorem isResBaseVar_of_mem_atoms_cnfSat {n m s : ℕ} {v : ResRFNVar n m s}
    (hv : v ∈ (resCnfSatFormula n m s).atoms) : isResBaseVar v = true := by
  simp only [resCnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
    true_and] at hv
  obtain ⟨_, ⟨j, rfl⟩, hvj⟩ := hv
  exact isResBaseVar_of_mem_atoms_clauseSat (fun _ => rfl) (fun _ => rfl) hvj

/-! ### Shared `Frege` schemas and polynomial-size transfer lemmas -/

private theorem frege_schema_resClause_same :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (f : Fin 5 → Formula V) (M : ℕ),
      (∀ i, (f i).size ≤ M) →
      ∃ L, Frege.IsProof Γ L ∧
        (imp (.and (imp (var 0) (var 2)) (imp (var 1) (var 3)))
          (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
            (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4)))))).subst f ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  let ψ : Formula (Fin 5) :=
    imp (.and (imp (var 0) (var 2)) (imp (var 1) (var 3)))
      (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
        (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4)))))
  have hψ : ∀ σ : Fin 5 → Bool, ψ.eval σ = true := fun σ => by
    simp only [ψ, Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_or_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  exact ⟨Frege.tautBound 5 ψ.size, fun Γ f M hf => Frege.derivesIn_tautSubst (Γ := Γ) ψ hψ f hf⟩

private theorem frege_schema_rfn_swap :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (a b c d : Formula V) (M : ℕ),
      a.size ≤ M → b.size ≤ M → c.size ≤ M → d.size ≤ M →
      ∃ L, Frege.IsProof Γ L ∧
        imp (imp a (imp b c)) (imp (Formula.iff c d) (imp a (imp b d))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  let ψ : Formula (Fin 4) :=
    imp (imp (var 0) (imp (var 1) (var 2)))
      (imp (Formula.iff (var 2) (var 3)) (imp (var 0) (imp (var 1) (var 3))))
  have hψ : ∀ σ : Fin 4 → Bool, ψ.eval σ = true := fun σ => by
    simp only [ψ, Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl
  exact ⟨Frege.tautBound 4 ψ.size, fun Γ a b c d M ha hb hc hd =>
    Frege.derivesIn_tautSubst (Γ := Γ) ψ hψ ![a, b, c, d] (forall_fin4_le ha hb hc hd)⟩

private theorem frege_res_orList_elim_pow3 {V : Type*} {Γ xs : List (Formula V)} {T : Formula V}
    {C_br n k₁ k₂ : ℕ}
    (hlen : xs.length = n)
    (h10 : 10 * ((orList xs).size + T.size + 3) ≤ k₁ * (n + 1) ^ 2)
    (h20 : 20 * (T.size + 3) ≤ k₂ * (n + 1) ^ 3)
    (hbr : ∀ x ∈ xs, ∃ L, Frege.IsProof Γ L ∧ imp x T ∈ L ∧ proofSize L ≤ C_br * (n + 1) ^ 2) :
    ∃ L, Frege.IsProof Γ L ∧ imp (orList xs) T ∈ L ∧
      proofSize L ≤ (C_br + k₁ + k₂) * (n + 1) ^ 3 := by
  obtain ⟨L, hL, hm, hsz⟩ := Frege.derivesIn_orList_elim_of_forall xs (C_br * (n + 1) ^ 2) hbr
  refine ⟨L, hL, hm, hsz.trans ?_⟩
  rw [hlen]
  have hmul : n * (C_br * (n + 1) ^ 2 + 10 * ((orList xs).size + T.size + 3)) ≤
      (C_br + k₁) * (n + 1) ^ 3 := by
    calc _ ≤ (n + 1) * (C_br * (n + 1) ^ 2 + k₁ * (n + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_left h10 _)
      _ = (C_br + k₁) * (n + 1) ^ 3 := by ring
  have hring : (C_br + k₁) * (n + 1) ^ 3 + k₂ * (n + 1) ^ 3 =
      (C_br + k₁ + k₂) * (n + 1) ^ 3 := by ring
  omega

private theorem frege_orList_elim_pow7 {V : Type*} {Γ xs : List (Formula V)} {T : Formula V}
    {C_b N : ℕ} (hN1 : 1 ≤ N) (hlen : xs.length ≤ N ^ 3)
    (hsz : (orList xs).size ≤ 40 * N ^ 4) (hT : T.size ≤ 5)
    (hbr : ∀ x ∈ xs, ∃ L, Frege.IsProof Γ L ∧ imp x T ∈ L ∧ proofSize L ≤ C_b * N ^ 3) :
    ∃ L, Frege.IsProof Γ L ∧ imp (orList xs) T ∈ L ∧ proofSize L ≤ (C_b + 800) * N ^ 7 := by
  obtain ⟨L, hL, hm, hszL⟩ := Frege.derivesIn_orList_elim_of_forall xs (C_b * N ^ 3) hbr
  refine ⟨L, hL, hm, hszL.trans ?_⟩
  have hN34 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1
  have h1N7 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
  have h2 : C_b * N ^ 3 + 10 * ((orList xs).size + T.size + 3) ≤ (C_b + 500) * N ^ 4 := by
    have hca : C_b * N ^ 3 ≤ C_b * N ^ 4 := Nat.mul_le_mul_left C_b hN34
    have hring : C_b * N ^ 4 + 500 * N ^ 4 = (C_b + 500) * N ^ 4 := by ring
    omega
  have h3 : xs.length * (C_b * N ^ 3 + 10 * ((orList xs).size + T.size + 3)) ≤
      (C_b + 500) * N ^ 7 := by
    calc _ ≤ N ^ 3 * ((C_b + 500) * N ^ 4) := Nat.mul_le_mul hlen h2
      _ = (C_b + 500) * N ^ 7 := by ring
  have hring : (C_b + 500) * N ^ 7 + 200 * N ^ 7 ≤ (C_b + 800) * N ^ 7 := by
    calc _ = (C_b + 700) * N ^ 7 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem res_branch3_sq_le {s x₁ x₂ x₃ c₁ c₂ c₃ c₄ C B : ℕ}
    (hs : s ≤ x₁ + x₂ + x₃ + c₄ * B) (h1 : x₁ ≤ c₁ * B) (h2 : x₂ ≤ c₂ * B) (h3 : x₃ ≤ c₃ * B)
    (hc : c₁ + c₂ + c₃ + c₄ ≤ C) : s ≤ C * B := by
  have hring : c₁ * B + c₂ * B + c₃ * B + c₄ * B = (c₁ + c₂ + c₃ + c₄) * B := by ring
  have hC : (c₁ + c₂ + c₃ + c₄) * B ≤ C * B := Nat.mul_le_mul_right B hc
  omega

private theorem exists_frege_resClauseSat_intro :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (p q : Fin n → ResRFNVar n m s) (i : Fin n),
      ∃ L, Frege.IsProof Γ L ∧
        imp (Proposition.or (Proposition.and (var (p i)) (var (.val i)))
          (Proposition.and (var (q i)) (Proposition.neg (var (.val i)))))
          (resClauseSatOf p q) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 2 := by
  refine ⟨14 * 25, fun {n m s} Γ p q i => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ :=
    Frege.derivesIn_listConnective_mem true Γ _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have hszC := size_resClauseSatOf_le p q
  exact ⟨L, hL, hm, scale_mul_sq_coef_le (by simpa using hsz) le_rfl
    (by change (resClauseSatOf p q).size + 1 ≤ _; omega)⟩

private theorem frege_res_orList_elim_flip_pow3 :
    ∃ C : ℕ, ∀ {V : Type*} {Γ xs : List (Formula V)} {H R : Formula V} {C_br n : ℕ},
      xs.length = n → (orList xs).size ≤ 12 * n + 1 → H.size ≤ 10 * n + 3 → R.size ≤ 12 * n + 1 →
      (∀ x ∈ xs, ∃ L, Frege.IsProof Γ L ∧ imp x (imp H R) ∈ L ∧
        proofSize L ≤ C_br * (n + 1) ^ 2) →
      ∃ L, Frege.IsProof Γ L ∧ imp H (imp (orList xs) R) ∈ L ∧
        proofSize L ≤ (C_br + C) * (n + 1) ^ 3 := by
  let ψfl : Formula (Fin 3) :=
    imp (imp (var 0) (imp (var 1) (var 2))) (imp (var 1) (imp (var 0) (var 2)))
  have hψfl : ∀ σ : Fin 3 → Bool, ψfl.eval σ = true := fun σ => by
    simp only [ψfl, Proposition.eval_imp_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl
  let Cfl := Frege.tautBound 3 ψfl.size
  refine ⟨15 * Cfl + 1000, fun {V} {Γ xs H R C_br n} hlen hxs hH hR hbr => ?_⟩
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
  have hTsz : (imp H R).size ≤ 22 * n + 5 := by simp only [Proposition.size]; omega
  obtain ⟨Lor, hLor, hmOr, hszOr⟩ := frege_res_orList_elim_pow3 (xs := xs) (n := n)
    (k₁ := 400) (k₂ := 500) hlen (by nlinarith) (by omega) hbr
  let Mf := 12 * n + 10
  obtain ⟨Lfl, hLfl, hmFl, hszFl⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψfl hψfl ![orList xs, H, R]
    (M := Mf) (forall_fin3_le (by dsimp only [Mf]; omega) (by dsimp only [Mf]; omega)
      (by dsimp only [Mf]; omega))
  have hmFl' : imp (imp (orList xs) (imp H R)) (imp H (imp (orList xs) R)) ∈ Lfl := hmFl
  obtain ⟨L, hL, hm, hsz⟩ :=
    Frege.DerivesIn.dMp ⟨Lfl, hLfl, hmFl', le_rfl⟩ ⟨Lor, hLor, hmOr, le_rfl⟩
  refine ⟨L, hL, hm, ?_⟩
  have hFl1 : proofSize Lfl ≤ 15 * Cfl * (n + 1) ^ 3 :=
    scale_mul_le hszFl (by dsimp only [Mf]; omega)
  simp only [Proposition.size] at hsz
  have hring : (C_br + 400 + 500) * (n + 1) ^ 3 + 15 * Cfl * (n + 1) ^ 3 + 100 * (n + 1) ^ 3 =
      (C_br + (15 * Cfl + 1000)) * (n + 1) ^ 3 := by ring
  omega

/-- Clause-subsumption soundness in `Frege`:
`resSameClause pA qA pC qC → resClauseSatOf pA qA → resClauseSatOf pC qC` in `O((n + 1) ^ 3)`
symbols. -/
theorem exists_frege_resSameClause_transfer :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pC qC : Fin n → ResRFNVar n m s),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resSameClause pA qA pC qC)
          (imp (resClauseSatOf pA qA) (resClauseSatOf pC qC)) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 3 := by
  obtain ⟨Coi, hCoi⟩ := exists_frege_resClauseSat_intro
  obtain ⟨Cs1, hCs1⟩ := frege_schema_resClause_same
  let ψs2 : Formula (Fin 5) :=
    imp (imp (var 0) (var 1))
      (imp (imp (var 1) (imp (var 2) (var 3)))
        (imp (imp (var 3) (var 4)) (imp (var 2) (imp (var 0) (var 4)))))
  have hψs2 : ∀ σ : Fin 5 → Bool, ψs2.eval σ = true := fun σ => by
    simp only [ψs2, Proposition.eval_imp_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Cs2 := Frege.tautBound 5 ψs2.size
  obtain ⟨Cfl, hCfl⟩ := frege_res_orList_elim_flip_pow3
  let C_branch : ℕ := 30 * (25 + Coi + 2 * Cs1 + Cs2 + 30)
  refine ⟨C_branch + Cfl, fun {n m s} Γ pA qA pC qC => ?_⟩
  let H := resSameClause pA qA pC qC
  let satC := resClauseSatOf pC qC
  have hHsz : H.size ≤ 10 * n + 3 := size_resSameClause_le pA qA pC qC
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le pC qC
  let condItems := (List.finRange n).map fun i =>
    Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))
  refine hCfl (by simp) (size_resClauseSatOf_le pA qA) hHsz hCsz fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  let cond_i := Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))
  let itemA_i := Proposition.or (Proposition.and (var (pA i)) (var (.val i)))
    (Proposition.and (var (qA i)) (Proposition.neg (var (.val i))))
  let itemC_i := Proposition.or (Proposition.and (var (pC i)) (var (.val i)))
    (Proposition.and (var (qC i)) (Proposition.neg (var (.val i))))
  obtain ⟨L1, hL1, hm1, hsz1⟩ := Frege.derivesIn_listConnective_mem false Γ condItems
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  obtain ⟨L2, hL2, hm2, hsz2⟩ := hCoi Γ pC qC i
  obtain ⟨L3, hL3, hm3, hsz3⟩ := hCs1 Γ ![var (pA i), var (qA i), var (pC i), var (qC i),
    var (.val i)] 1 (fun k => by fin_cases k <;> simp [Proposition.size])
  have hm3' : imp cond_i (imp itemA_i itemC_i) ∈ L3 := hm3
  let M := 12 * n + 15
  have hcond_sz : cond_i.size ≤ 10 := by simp only [cond_i, Proposition.size]; omega
  have hia_sz : itemA_i.size ≤ 12 := by simp only [itemA_i, Proposition.size]; omega
  have hic_sz : itemC_i.size ≤ 12 := by simp only [itemC_i, Proposition.size]; omega
  obtain ⟨L4, hL4, hm4, hsz4⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψs2 hψs2
    ![H, cond_i, itemA_i, itemC_i, satC] (M := M)
    (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
  have hm4' : imp (imp H cond_i)
      (imp (imp cond_i (imp itemA_i itemC_i))
        (imp (imp itemC_i satC) (imp itemA_i (imp H satC)))) ∈ L4 := hm4
  obtain ⟨L, hL, hm, hsz⟩ := Frege.DerivesIn.dMp3 ⟨L4, hL4, hm4', le_rfl⟩
    ⟨L1, hL1, hm1, le_rfl⟩ ⟨L3, hL3, hm3', le_rfl⟩ ⟨L2, hL2, hm2, le_rfl⟩
  refine ⟨L, hL, hm, ?_⟩
  have h1 : proofSize L1 ≤ 12 * 25 * (n + 1) ^ 2 :=
    scale_mul_sq_coef_le (by simpa [condItems] using hsz1) le_rfl (by change H.size + 1 ≤ _; omega)
  have h3 : proofSize L3 ≤ 2 * Cs1 * (n + 1) ^ 2 :=
    scale_mul_le hsz3 (by nlinarith : 1 + 1 ≤ 2 * (n + 1) ^ 2)
  have h4 : proofSize L4 ≤ 16 * Cs2 * (n + 1) ^ 2 :=
    scale_mul_le hsz4 (by dsimp only [M]; nlinarith)
  simp only [Proposition.size] at hsz
  have hsum : (12 * 25 + Coi + 2 * Cs1 + 16 * Cs2 + 250) * (n + 1) ^ 2 ≤
      C_branch * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [C_branch]; omega)
  have hring : 12 * 25 * (n + 1) ^ 2 + Coi * (n + 1) ^ 2 + 2 * Cs1 * (n + 1) ^ 2 +
      16 * Cs2 * (n + 1) ^ 2 + 250 * (n + 1) ^ 2 =
      (12 * 25 + Coi + 2 * Cs1 + 16 * Cs2 + 250) * (n + 1) ^ 2 := by ring
  nlinarith

private theorem res_pol_branch_size {n Cae Coi C3 C4 C5 s1 s2 s3 s4 s5 sP2 csz1 : ℕ}
    (h1 : s1 ≤ Cae * (n + 1) * (csz1 + 1)) (hc1 : csz1 ≤ 18 * n + 3)
    (h2 : s2 ≤ Coi * (n + 1) ^ 2) (h3 : s3 ≤ C3 * (1 + 1))
    (h4 : s4 ≤ C4 * (18 * n + 20 + 1)) (h5 : s5 ≤ C5 * (18 * n + 20 + 1))
    (hp : sP2 ≤ s1 + s2 + s3 + s4 + s5 + 400 * (n + 1) ^ 2) :
    sP2 ≤ (20 * Cae + Coi + 2 * C3 + 22 * C4 + 22 * C5 + 400) * (n + 1) ^ 2 := by
  have h1sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hnsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
  have hM : 18 * n + 20 + 1 ≤ 22 * (n + 1) ^ 2 := by omega
  have hL1 := scale_mul_sq_coef_le h1 le_rfl (by omega : csz1 + 1 ≤ 20 * (n + 1))
  have hL3 : s3 ≤ 2 * C3 * (n + 1) ^ 2 := scale_mul_le h3 (by omega : 1 + 1 ≤ 2 * (n + 1) ^ 2)
  have hL4 := scale_mul_le h4 hM
  have hL5 := scale_mul_le h5 hM
  have hring : 20 * Cae * (n + 1) ^ 2 + Coi * (n + 1) ^ 2 + 2 * C3 * (n + 1) ^ 2 +
      22 * C4 * (n + 1) ^ 2 + 22 * C5 * (n + 1) ^ 2 + 400 * (n + 1) ^ 2 =
      (20 * Cae + Coi + 2 * C3 + 22 * C4 + 22 * C5 + 400) * (n + 1) ^ 2 := by ring
  omega

private theorem exists_frege_resIsResolventOf_conj :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v i : Fin n),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resIsResolventOf pA qA pB qB pC qC v)
          (if i = v then
            Proposition.and (imp (var (qA i)) (var (qC i))) (imp (var (pB i)) (var (pC i)))
          else
            Proposition.and
              (Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i))))
              (Proposition.and (imp (var (pB i)) (var (pC i))) (imp (var (qB i)) (var (qC i))))) ∈
          L ∧
        proofSize L ≤ C * (n + 1) * ((resIsResolventOf pA qA pB qB pC qC v).size + 1) := by
  refine ⟨25, fun {n m s} Γ pA qA pB qB pC qC v i => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ :=
    Frege.derivesIn_listConnective_mem false Γ _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  exact ⟨L, hL, hm,
    by simpa only [List.length_map, List.length_finRange, resIsResolventOf] using hsz⟩

/-- Pivot-variable branch (`i = v`) of resolution soundness in `Frege` in `O((n + 1) ^ 2)`
symbols. -/
theorem exists_frege_resIsResolventOf_pol_pivot (pol : Bool) :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n),
      let pS := match pol with | true => pB | false => pA
      let qS := match pol with | true => qB | false => qA
      let pivLit : Formula (ResRFNVar n m s) :=
        match pol with | true => var (.val v) | false => Proposition.neg (var (.val v))
      let itemS := Proposition.or (Proposition.and (var (pS v)) (var (.val v)))
        (Proposition.and (var (qS v)) (Proposition.neg (var (.val v))))
      ∃ L, Frege.IsProof Γ L ∧
        imp itemS (imp pivLit (imp (resIsResolventOf pA qA pB qB pC qC v)
          (resClauseSatOf pC qC))) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 2 := by
  obtain ⟨Cae, hCae⟩ := exists_frege_resIsResolventOf_conj
  obtain ⟨Coi, hCoi⟩ := exists_frege_resClauseSat_intro
  let ψpolV : Formula (Fin 5) := match pol with
    | true => imp (imp (var 0) (var 2)) (imp (var 4)
        (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
          (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4))))))
    | false => imp (imp (var 1) (var 3)) (imp (Proposition.neg (var 4))
        (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
          (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4))))))
  have hψpolV : ∀ σ : Fin 5 → Bool, ψpolV.eval σ = true := fun σ => by
    dsimp only [ψpolV]
    cases pol <;>
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_or_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool] <;>
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let CpolV := Frege.tautBound 5 ψpolV.size
  let ψcV : Formula (Fin 6) := match pol with
    | true => imp (imp (var 0) (.and (var 1) (var 2)))
        (imp (imp (var 2) (imp (var 3) (imp (var 4) (var 5))))
          (imp (var 4) (imp (var 3) (imp (var 0) (var 5)))))
    | false => imp (imp (var 0) (.and (var 1) (var 2)))
        (imp (imp (var 1) (imp (var 3) (imp (var 4) (var 5))))
          (imp (var 4) (imp (var 3) (imp (var 0) (var 5)))))
  have hψcV : ∀ σ : Fin 6 → Bool, ψcV.eval σ = true := fun σ => by
    dsimp only [ψcV]
    cases pol <;>
      simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool] <;>
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;> rfl
  let CcV := Frege.tautBound 6 ψcV.size
  let ψlift2 : Formula (Fin 5) :=
    imp (imp (var 0) (imp (var 1) (imp (var 2) (var 3))))
      (imp (imp (var 3) (var 4)) (imp (var 0) (imp (var 1) (imp (var 2) (var 4)))))
  have hψlift2 : ∀ σ : Fin 5 → Bool, ψlift2.eval σ = true := fun σ => by
    simp only [ψlift2, Proposition.eval_imp_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Clift2 := Frege.tautBound 5 ψlift2.size
  refine ⟨20 * Cae + Coi + 2 * CpolV + 22 * CcV + 22 * Clift2 + 400,
    fun {n m s} Γ pA qA pB qB pC qC v => ?_⟩
  let pS := match pol with | true => pB | false => pA
  let qS := match pol with | true => qB | false => qA
  let pivLit : Formula (ResRFNVar n m s) :=
    match pol with | true => var (.val v) | false => Proposition.neg (var (.val v))
  let H := resIsResolventOf pA qA pB qB pC qC v
  let satC := resClauseSatOf pC qC
  let itemS := Proposition.or (Proposition.and (var (pS v)) (var (.val v)))
    (Proposition.and (var (qS v)) (Proposition.neg (var (.val v))))
  let itemC := Proposition.or (Proposition.and (var (pC v)) (var (.val v)))
    (Proposition.and (var (qC v)) (Proposition.neg (var (.val v))))
  let cQ := imp (var (qA v)) (var (qC v))
  let cP := imp (var (pB v)) (var (pC v))
  let sideImp := match pol with | true => cP | false => cQ
  have hHsz : H.size ≤ 18 * n + 3 := size_resIsResolventOf_le pA qA pB qB pC qC v
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le pC qC
  have hpiv_sz : pivLit.size ≤ 3 := by cases pol <;> simp [pivLit, Proposition.size]
  have hSsz : itemS.size ≤ 12 := by simp only [itemS, Proposition.size]; omega
  have hCisz : itemC.size ≤ 12 := by simp only [itemC, Proposition.size]; omega
  obtain ⟨L1, hL1, hm1, hsz1⟩ := hCae Γ pA qA pB qB pC qC v v
  simp only [↓reduceIte] at hm1
  obtain ⟨L2, hL2, hm2, hsz2⟩ := hCoi Γ pC qC v
  obtain ⟨L3, hL3, hm3, hsz3⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψpolV hψpolV
    ![var (pS v), var (qS v), var (pC v), var (qC v), var (.val v)] (M := 1)
    (forall_fin5_le le_rfl le_rfl le_rfl le_rfl le_rfl)
  have hm3' : imp sideImp (imp pivLit (imp itemS itemC)) ∈ L3 := by cases pol <;> exact hm3
  let M := 18 * n + 20
  obtain ⟨L4, hL4, hm4, hsz4⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψcV hψcV
    ![H, cQ, cP, pivLit, itemS, itemC] (M := M)
    (forall_fin6_le (by dsimp only [M]; omega) (by simp only [cQ, Proposition.size, M]; omega)
      (by simp only [cP, Proposition.size, M]; omega) (by dsimp only [M]; omega)
      (by dsimp only [M]; omega) (by dsimp only [M]; omega))
  have hm4' : imp (imp H (.and cQ cP))
      (imp (imp sideImp (imp pivLit (imp itemS itemC)))
        (imp itemS (imp pivLit (imp H itemC)))) ∈ L4 := by cases pol <;> exact hm4
  obtain ⟨L5, hL5, hm5, hsz5⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψlift2 hψlift2
    ![itemS, pivLit, H, itemC, satC] (M := M)
    (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
  have hm5' : imp (imp itemS (imp pivLit (imp H itemC)))
      (imp (imp itemC satC) (imp itemS (imp pivLit (imp H satC)))) ∈ L5 := hm5
  obtain ⟨P1, hP1, hmP1, hszP1⟩ :=
    Frege.DerivesIn.dMp2 ⟨L4, hL4, hm4', le_rfl⟩ ⟨L1, hL1, hm1, le_rfl⟩ ⟨L3, hL3, hm3', le_rfl⟩
  obtain ⟨P2, hP2, hmP2, hszP2⟩ :=
    Frege.DerivesIn.dMp2 ⟨L5, hL5, hm5', le_rfl⟩ ⟨P1, hP1, hmP1, le_rfl⟩ ⟨L2, hL2, hm2, le_rfl⟩
  refine ⟨P2, hP2, by cases pol <;> exact hmP2,
    res_pol_branch_size hsz1 hHsz hsz2 hsz3 hsz4 hsz5 ?_⟩
  have hside_sz : sideImp.size ≤ 3 := by cases pol <;> simp [sideImp, cP, cQ, Proposition.size]
  have h1sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hnsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
  simp only [Proposition.size] at hszP1 hszP2
  dsimp only [H, satC] at hHsz hCsz hszP1 hszP2
  omega

/-- Non-pivot branch (`i ≠ v`) of resolution soundness in `Frege` in `O((n + 1) ^ 2)` symbols. -/
theorem exists_frege_resIsResolventOf_pol_nonpivot (pol : Bool) :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v i : Fin n), i ≠ v →
      let pS := match pol with | true => pB | false => pA
      let qS := match pol with | true => qB | false => qA
      let pivLit : Formula (ResRFNVar n m s) :=
        match pol with | true => var (.val v) | false => Proposition.neg (var (.val v))
      let itemS := Proposition.or (Proposition.and (var (pS i)) (var (.val i)))
        (Proposition.and (var (qS i)) (Proposition.neg (var (.val i))))
      ∃ L, Frege.IsProof Γ L ∧
        imp itemS (imp pivLit (imp (resIsResolventOf pA qA pB qB pC qC v)
          (resClauseSatOf pC qC))) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 2 := by
  obtain ⟨Cae, hCae⟩ := exists_frege_resIsResolventOf_conj
  obtain ⟨Coi, hCoi⟩ := exists_frege_resClauseSat_intro
  obtain ⟨Csame, hCsame⟩ := frege_schema_resClause_same
  let ψcSide : Formula (Fin 5) := match pol with
    | true =>
      imp (imp (var 0) (.and (var 1) (var 2)))
        (imp (imp (var 2) (imp (var 3) (var 4))) (imp (var 3) (imp (var 0) (var 4))))
    | false =>
      imp (imp (var 0) (.and (var 1) (var 2)))
        (imp (imp (var 1) (imp (var 3) (var 4))) (imp (var 3) (imp (var 0) (var 4))))
  have hψcSide : ∀ σ : Fin 5 → Bool, ψcSide.eval σ = true := fun σ => by
    dsimp only [ψcSide]
    cases pol <;>
      simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool] <;>
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let CcSide := Frege.tautBound 5 ψcSide.size
  let ψlift : Formula (Fin 5) :=
    imp (imp (var 2) (imp (var 1) (var 3)))
      (imp (imp (var 3) (var 4)) (imp (var 2) (imp (var 0) (imp (var 1) (var 4)))))
  have hψlift : ∀ σ : Fin 5 → Bool, ψlift.eval σ = true := fun σ => by
    simp only [ψlift, Proposition.eval_imp_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Clift := Frege.tautBound 5 ψlift.size
  refine ⟨20 * Cae + Coi + 2 * Csame + 22 * CcSide + 22 * Clift + 400,
    fun {n m s} Γ pA qA pB qB pC qC v i hiv => ?_⟩
  let pS := match pol with | true => pB | false => pA
  let qS := match pol with | true => qB | false => qA
  let pivLit : Formula (ResRFNVar n m s) :=
    match pol with | true => var (.val v) | false => Proposition.neg (var (.val v))
  let H := resIsResolventOf pA qA pB qB pC qC v
  let satC := resClauseSatOf pC qC
  let itemS := Proposition.or (Proposition.and (var (pS i)) (var (.val i)))
    (Proposition.and (var (qS i)) (Proposition.neg (var (.val i))))
  let itemC := Proposition.or (Proposition.and (var (pC i)) (var (.val i)))
    (Proposition.and (var (qC i)) (Proposition.neg (var (.val i))))
  let cA := Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))
  let cB := Proposition.and (imp (var (pB i)) (var (pC i))) (imp (var (qB i)) (var (qC i)))
  let cS := match pol with | true => cB | false => cA
  have hHsz : H.size ≤ 18 * n + 3 := size_resIsResolventOf_le pA qA pB qB pC qC v
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le pC qC
  have hpiv_sz : pivLit.size ≤ 3 := by cases pol <;> simp [pivLit, Proposition.size]
  have hSsz : itemS.size ≤ 12 := by simp only [itemS, Proposition.size]; omega
  have hCisz : itemC.size ≤ 12 := by simp only [itemC, Proposition.size]; omega
  have hcA_sz : cA.size ≤ 10 := by simp only [cA, Proposition.size]; omega
  have hcB_sz : cB.size ≤ 10 := by simp only [cB, Proposition.size]; omega
  obtain ⟨L1, hL1, hm1, hsz1⟩ := hCae Γ pA qA pB qB pC qC v i
  simp only [hiv, ↓reduceIte] at hm1
  obtain ⟨L2, hL2, hm2, hsz2⟩ := hCoi Γ pC qC i
  obtain ⟨L3, hL3, hm3, hsz3⟩ := hCsame Γ
    ![var (pS i), var (qS i), var (pC i), var (qC i), var (.val i)] 1
    (forall_fin5_le le_rfl le_rfl le_rfl le_rfl le_rfl)
  have hm3' : imp cS (imp itemS itemC) ∈ L3 := by cases pol <;> exact hm3
  let M := 18 * n + 20
  obtain ⟨L4, hL4, hm4, hsz4⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψcSide hψcSide
    ![H, cA, cB, itemS, itemC] (M := M)
    (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
  have hm4' : imp (imp H (.and cA cB))
      (imp (imp cS (imp itemS itemC)) (imp itemS (imp H itemC))) ∈ L4 := by cases pol <;> exact hm4
  obtain ⟨L5, hL5, hm5, hsz5⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψlift hψlift
    ![pivLit, H, itemS, itemC, satC] (M := M)
    (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
  have hm5' : imp (imp itemS (imp H itemC))
      (imp (imp itemC satC) (imp itemS (imp pivLit (imp H satC)))) ∈ L5 := hm5
  obtain ⟨P1, hP1, hmP1, hszP1⟩ :=
    Frege.DerivesIn.dMp2 ⟨L4, hL4, hm4', le_rfl⟩ ⟨L1, hL1, hm1, le_rfl⟩ ⟨L3, hL3, hm3', le_rfl⟩
  obtain ⟨P2, hP2, hmP2, hszP2⟩ :=
    Frege.DerivesIn.dMp2 ⟨L5, hL5, hm5', le_rfl⟩ ⟨P1, hP1, hmP1, le_rfl⟩ ⟨L2, hL2, hm2, le_rfl⟩
  refine ⟨P2, hP2, by cases pol <;> exact hmP2,
    res_pol_branch_size hsz1 hHsz hsz2 hsz3 hsz4 hsz5 ?_⟩
  have hcS_sz : cS.size ≤ 10 := by cases pol <;> assumption
  have h1sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hnsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
  simp only [Proposition.size] at hszP1 hszP2
  dsimp only [H, satC] at hHsz hCsz hszP1 hszP2
  omega

/-- Polarity-generic pivot branch of resolution soundness in `Frege`:
derives `satB → var (.val v) → resIsResolventOf ... → satC` (`pol = true`) or
`satA → ¬var (.val v) → resIsResolventOf ... → satC` (`pol = false`) in `O((n + 1) ^ 3)` symbols. -/
theorem exists_frege_resIsResolventOf_pol (pol : Bool) :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resClauseSatOf (match pol with | true => pB | false => pA)
              (match pol with | true => qB | false => qA))
          (imp (match pol with | true => var (.val v) | false => Proposition.neg (var (.val v)))
            (imp (resIsResolventOf pA qA pB qB pC qC v) (resClauseSatOf pC qC))) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 3 := by
  obtain ⟨Cpiv, hCpiv⟩ := exists_frege_resIsResolventOf_pol_pivot pol
  obtain ⟨Cnp, hCnp⟩ := exists_frege_resIsResolventOf_pol_nonpivot pol
  let C_br := max Cpiv Cnp
  refine ⟨C_br + 1500, fun {n m s} Γ pA qA pB qB pC qC v => ?_⟩
  let pS := match pol with | true => pB | false => pA
  let qS := match pol with | true => qB | false => qA
  let pivLit : Formula (ResRFNVar n m s) :=
    match pol with | true => var (.val v) | false => Proposition.neg (var (.val v))
  let H := resIsResolventOf pA qA pB qB pC qC v
  let satS := resClauseSatOf pS qS
  let satC := resClauseSatOf pC qC
  have hHsz : H.size ≤ 18 * n + 3 := size_resIsResolventOf_le pA qA pB qB pC qC v
  have hSsz : satS.size ≤ 12 * n + 1 := size_resClauseSatOf_le pS qS
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le pC qC
  have hpiv_sz : pivLit.size ≤ 3 := by cases pol <;> simp [pivLit, Proposition.size]
  have hnsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
  have hT_sz : (imp pivLit (imp H satC)).size ≤ 34 * n + 12 := by
    simp only [Proposition.size]; omega
  obtain ⟨Lpol, hLpol, hmPol, hszPol⟩ := frege_res_orList_elim_pow3
    (xs := (List.finRange n).map fun i =>
      Proposition.or (Proposition.and (var (pS i)) (var (.val i)))
        (Proposition.and (var (qS i)) (Proposition.neg (var (.val i)))))
    (n := n) (C_br := C_br) (k₁ := 600) (k₂ := 900) (by simp)
    (by
      change 10 * (satS.size + (imp pivLit (imp H satC)).size + 3) ≤ _
      exact (by omega : 10 * (satS.size + (imp pivLit (imp H satC)).size + 3) ≤ 600 * (n + 1)).trans
        (Nat.mul_le_mul_left 600 hnsq))
    (by omega) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      by_cases hiv : i = v
      · subst hiv
        obtain ⟨L, hL, hm, hsz⟩ := hCpiv Γ pA qA pB qB pC qC i
        exact ⟨L, hL, by cases pol <;> exact hm,
          hsz.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
      · obtain ⟨L, hL, hm, hsz⟩ := hCnp Γ pA qA pB qB pC qC v i hiv
        exact ⟨L, hL, by cases pol <;> exact hm,
          hsz.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  exact ⟨Lpol, hLpol, by cases pol <;> exact hmPol, hszPol⟩

/-- Resolution-step soundness in `Frege`:
`resIsResolventOf pA qA pB qB pC qC v → satA → satB → satC` in `O((n + 1) ^ 3)` symbols. -/
theorem exists_frege_resIsResolventOf_transfer :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resIsResolventOf pA qA pB qB pC qC v)
          (imp (resClauseSatOf pA qA)
            (imp (resClauseSatOf pB qB) (resClauseSatOf pC qC))) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 3 := by
  obtain ⟨Cpos, hCpos⟩ := exists_frege_resIsResolventOf_pol true
  obtain ⟨Cneg, hCneg⟩ := exists_frege_resIsResolventOf_pol false
  let ψmerge : Formula (Fin 5) :=
    imp (imp (var 3) (imp (var 0) (imp (var 1) (var 4))))
      (imp (imp (var 2) (imp (Proposition.neg (var 0)) (imp (var 1) (var 4))))
        (imp (var 1) (imp (var 2) (imp (var 3) (var 4)))))
  have hψmerge : ∀ σ : Fin 5 → Bool, ψmerge.eval σ = true := fun σ => by
    simp only [ψmerge, Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_atom_bool,
      Proposition.eval_bot_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Cmerge := Frege.tautBound 5 ψmerge.size
  refine ⟨Cpos + Cneg + 25 * Cmerge + 500, fun {n m s} Γ pA qA pB qB pC qC v => ?_⟩
  let H := resIsResolventOf pA qA pB qB pC qC v
  let satA := resClauseSatOf pA qA
  let satB := resClauseSatOf pB qB
  let satC := resClauseSatOf pC qC
  have hszs : H.size ≤ 18 * n + 3 ∧ satA.size ≤ 12 * n + 1 ∧
      satB.size ≤ 12 * n + 1 ∧ satC.size ≤ 12 * n + 1 :=
    ⟨size_resIsResolventOf_le pA qA pB qB pC qC v, size_resClauseSatOf_le pA qA,
      size_resClauseSatOf_le pB qB, size_resClauseSatOf_le pC qC⟩
  obtain ⟨Lpos, hLpos, hmPos, hszPos⟩ := hCpos Γ pA qA pB qB pC qC v
  obtain ⟨Lneg, hLneg, hmNeg, hszNeg⟩ := hCneg Γ pA qA pB qB pC qC v
  let Mm := 18 * n + 10
  obtain ⟨Lm, hLm, hmm, hszm⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψmerge hψmerge
    ![var (.val v), H, satA, satB, satC] (M := Mm)
    (forall_fin5_le (by simp only [Proposition.size, Mm]; omega) (by dsimp only [Mm]; omega)
      (by dsimp only [Mm]; omega) (by dsimp only [Mm]; omega) (by dsimp only [Mm]; omega))
  have hmm' : imp (imp satB (imp (var (.val v)) (imp H satC)))
      (imp (imp satA (imp (Proposition.neg (var (.val v))) (imp H satC)))
        (imp H (imp satA (imp satB satC)))) ∈ Lm := hmm
  obtain ⟨L, hL, hm, hsz⟩ :=
    Frege.DerivesIn.dMp2 ⟨Lm, hLm, hmm', le_rfl⟩ ⟨Lpos, hLpos, hmPos, le_rfl⟩
      ⟨Lneg, hLneg, hmNeg, le_rfl⟩
  refine ⟨L, hL, hm, ?_⟩
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
  have hM_le : proofSize Lm ≤ 25 * Cmerge * (n + 1) ^ 3 :=
    scale_mul_le hszm (by dsimp only [Mm]; omega)
  simp only [Proposition.size] at hsz
  rcases hszs with ⟨hHsz, hAsz, hBsz, hCsz⟩
  dsimp only [H, satA, satB, satC] at hsz hHsz hAsz hBsz hCsz
  exact res_branch3_sq_le (x₁ := proofSize Lpos) (x₂ := proofSize Lneg) (x₃ := proofSize Lm)
    (c₄ := 500) (B := (n + 1) ^ 3) (by omega) hszPos hszNeg hM_le le_rfl

/-- Empty-clause contradiction in `Frege`:
`resEmptyLineFormula t → resClauseSatOf (.posLine t) (.negLine t) → ⊥` in `O((n + 1) ^ 3)`
symbols. -/
theorem exists_frege_resEmptyLine_contra :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s))) (t : Fin s),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resEmptyLineFormula t)
          (imp (resClauseSatOf (.posLine t) (.negLine t)) ⊥) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 3 := by
  let ψe1 : Formula (Fin 3) :=
    imp (.and (Proposition.neg (var 0)) (Proposition.neg (var 1)))
      (imp (.or (.and (var 0) (var 2)) (.and (var 1) (Proposition.neg (var 2)))) ⊥)
  have hψe1 : ∀ σ : Fin 3 → Bool, ψe1.eval σ = true := fun σ => by
    simp only [ψe1, Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_or_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl
  let Ce1 := Frege.tautBound 3 ψe1.size
  let ψe2 : Formula (Fin 3) :=
    imp (imp (var 0) (var 1)) (imp (imp (var 1) (imp (var 2) ⊥)) (imp (var 2) (imp (var 0) ⊥)))
  have hψe2 : ∀ σ : Fin 3 → Bool, ψe2.eval σ = true := fun σ => by
    simp only [ψe2, Proposition.eval_imp_bool, Proposition.eval_atom_bool,
      Proposition.eval_bot_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl
  let Ce2 := Frege.tautBound 3 ψe2.size
  obtain ⟨Cfl, hCfl⟩ := frege_res_orList_elim_flip_pow3
  let C_br : ℕ := 30 * (25 + 2 * Ce1 + Ce2 + 30)
  refine ⟨C_br + Cfl, fun {n m s} Γ t => ?_⟩
  let E := resEmptyLineFormula (n := n) (m := m) (s := s) t
  have hEsz : E.size ≤ 10 * n + 3 := size_resEmptyLineFormula_le t
  let condItems : List (Formula (ResRFNVar n m s)) := (List.finRange n).map fun i =>
    Proposition.and (Proposition.neg (var (.posLine t i)))
      (Proposition.neg (var (.negLine t i)))
  refine hCfl (by simp) (size_resClauseSatOf_le _ _) hEsz
    (by simp [Proposition.size]) fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  let cond_i : Formula (ResRFNVar n m s) :=
    Proposition.and (Proposition.neg (var (.posLine t i)))
      (Proposition.neg (var (.negLine t i)))
  let item_i : Formula (ResRFNVar n m s) :=
    Proposition.or (Proposition.and (var (.posLine t i)) (var (.val i)))
      (Proposition.and (var (.negLine t i)) (Proposition.neg (var (.val i))))
  obtain ⟨L1, hL1, hm1, hsz1⟩ := Frege.derivesIn_listConnective_mem false Γ condItems
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  obtain ⟨L2, hL2, hm2, hsz2⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψe1 hψe1
    ![var (.posLine t i), var (.negLine t i), var (.val i)] (M := 1)
    (forall_fin3_le le_rfl le_rfl le_rfl)
  obtain ⟨L3, hL3, hm3, hsz3⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψe2 hψe2
    ![E, cond_i, item_i] (M := 12 * n + 15)
    (forall_fin3_le (by omega) (by simp only [cond_i, Proposition.size]; omega)
      (by simp only [item_i, Proposition.size]; omega))
  have hm1' : imp E cond_i ∈ L1 := hm1
  have hm2' : imp cond_i (imp item_i ⊥) ∈ L2 := hm2
  have hm3' : imp (imp E cond_i) (imp (imp cond_i (imp item_i ⊥)) (imp item_i (imp E ⊥))) ∈
      L3 := hm3
  obtain ⟨L, hL, hm, hsz⟩ :=
    Frege.DerivesIn.dMp2 ⟨L3, hL3, hm3', le_rfl⟩ ⟨L1, hL1, hm1', le_rfl⟩ ⟨L2, hL2, hm2', le_rfl⟩
  refine ⟨L, hL, hm, ?_⟩
  simp only [Proposition.size, cond_i, item_i] at hsz
  have h1sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hnsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
  exact res_branch3_sq_le (x₁ := proofSize L1) (x₂ := proofSize L2) (x₃ := proofSize L3)
    (c₄ := 200) (B := (n + 1) ^ 2) (by omega)
    (scale_mul_sq_coef_le (by simpa [condItems] using hsz1) le_rfl
      (by change E.size + 1 ≤ 12 * (n + 1); omega))
    (scale_mul_le hsz2 (by omega : 1 + 1 ≤ 2 * (n + 1) ^ 2))
    (scale_mul_le (c := 16) (B := (n + 1) ^ 2) hsz3 (by omega))
    (by dsimp only [C_br]; omega)

/-! ### Fresh extension basis `resExtBase` and polynomial-size `EF` proof of `RFN(Res)` -/

private theorem ef_isProof_ext_list {V : Type*} {φ : Formula V}
    (xs : List (V × Formula V))
    (hNodup : (xs.map Prod.fst).Nodup)
    (hFresh : ∀ p ∈ xs, p.1 ∉ φ.atoms ∧ ∀ q ∈ xs, p.1 ∉ q.2.atoms) :
    IsProof ([] : List (Formula V)) φ (xs.map fun p => Formula.iff (var p.1) p.2) := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup ⊢
    obtain ⟨hNotMem, hNodup'⟩ := hNodup
    have hp := hFresh p List.mem_cons_self
    have hprev := ih hNodup' fun q hq =>
      ⟨(hFresh q (List.mem_cons_of_mem _ hq)).1,
        fun r hr => (hFresh q (List.mem_cons_of_mem _ hq)).2 r (List.mem_cons_of_mem _ hr)⟩
    refine hprev.ext (hp.2 p List.mem_cons_self) (by simp) hp.1 fun χ hχ => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hχ
    intro hmem
    rcases Formula.mem_atoms_iff.1 hmem with hleft | hright
    · simp only [Proposition.atoms, List.mem_singleton] at hleft
      exact hNotMem (List.mem_map.2 ⟨q, hq, hleft.symm⟩)
    · exact hp.2 q (List.mem_cons_of_mem _ hq) hright

/-- Extension pairs `(extAtom, definingFormula)` for `resExtBase`. -/
@[expose] def resExtPairs (n m s : ℕ) (hs : 0 < s) :
    List (ResRFNVar n m s × Formula (ResRFNVar n m s)) :=
  (.extValid, resProofValidFormula n m s hs) ::
  (.extSat, resCnfSatFormula n m s) ::
  ((List.finRange s).map fun t => (.extLine t, resClauseSatOf (.posLine t) (.negLine t)))

/-- The `2 + s` fresh `EF` extension definitions abbreviating `resProofValidFormula`,
`resCnfSatFormula`, and each proof line's clause satisfaction. -/
@[expose] def resExtBase (n m s : ℕ) (hs : 0 < s) : List (Formula (ResRFNVar n m s)) :=
  (resExtPairs n m s hs).map fun p => Formula.iff (var p.1) p.2

/-- `resExtBase n m s hs` is a valid closed `EF` extension prefix for `rfnResolution n m s hs`. -/
theorem isProof_resExtBase (n m s : ℕ) (hs : 0 < s) :
    IsProof ([] : List (Formula (ResRFNVar n m s))) (rfnResolution n m s hs)
      (resExtBase n m s hs) := by
  refine ef_isProof_ext_list (resExtPairs n m s hs) ?_ ?_
  · simp only [resExtPairs, List.map_cons, List.map_map, Function.comp_def,
      List.nodup_cons, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | ⟨t, h⟩) <;> cases h
    · rintro ⟨t, h⟩; cases h
    · exact (List.nodup_finRange s).map fun _ _ h => ResRFNVar.extLine.inj h
  · intro p hp
    have hp_not_base : isResBaseVar p.1 = false := by
      simp only [resExtPairs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with rfl | rfl | ⟨t, rfl⟩ <;> rfl
    have hq_base : ∀ q ∈ resExtPairs n m s hs, ∀ v ∈ q.2.atoms, isResBaseVar v = true := by
      intro q hq v hv
      simp only [resExtPairs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with rfl | rfl | ⟨t, rfl⟩
      · exact isResBaseVar_of_mem_atoms_proofValid (hs := hs) hv
      · exact isResBaseVar_of_mem_atoms_cnfSat hv
      · exact isResBaseVar_of_mem_atoms_clauseSat (fun _ => rfl) (fun _ => rfl) hv
    refine ⟨fun hmem => ?_, fun q hq hmem => ?_⟩
    · simp only [rfnResolution, Proposition.atoms, List.append_nil, List.mem_append] at hmem
      have htrue : isResBaseVar p.1 = true := hmem.elim
        (isResBaseVar_of_mem_atoms_proofValid (hs := hs)) isResBaseVar_of_mem_atoms_cnfSat
      rw [hp_not_base] at htrue; cases htrue
    · have htrue := hq_base q hq p.1 hmem
      rw [hp_not_base] at htrue; cases htrue

/-- Quintic symbol-size bound `≤ 250 * (n + m + s + 1) ^ 5` on `resExtBase`. -/
theorem proofSize_resExtBase_le (n m s : ℕ) (hs : 0 < s) :
    proofSize (resExtBase n m s hs) ≤ 250 * (n + m + s + 1) ^ 5 := by
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN2 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
  simp only [resExtBase, resExtPairs, List.map_cons, List.map_map,
    Function.comp_def, proofSize_cons, Formula.size_iff, Proposition.size]
  have hV := size_resProofValidFormula_le n m s hs
  have hS := size_resCnfSatFormula_le n m s
  have hLine := Frege.proofSize_le_mul (w := 24 * n + 7)
    (L := (List.finRange s).map fun t =>
      Formula.iff (var (ResRFNVar.extLine (n := n) (m := m) (s := s) t))
        (resClauseSatOf (.posLine t) (.negLine t))) fun φ hφ => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hφ
    have hcl := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
    simp only [Formula.size_iff, Proposition.size]
    omega
  simp only [List.length_map, List.length_finRange] at hLine
  have hV2 : 2 * (resProofValidFormula n m s hs).size ≤ 120 * N ^ 5 := by dsimp only [N]; omega
  have hS2 : 2 * (resCnfSatFormula n m s).size ≤ 2 * (14 * (m + 1) * (n + 1)) :=
    Nat.mul_le_mul_left 2 hS
  have h1 : 2 * (14 * (m + 1) * (n + 1)) + s * (24 * n + 7) + 10 ≤
      100 * N ^ 2 := by dsimp only [N]; nlinarith
  have h2 : 100 * N ^ 2 ≤ 100 * N ^ 5 := Nat.mul_le_mul_left 100 hN2
  dsimp only [N] at hV2 h1 h2 ⊢
  omega

/-- Initial-clause half of the inductive step: given `resExtBase n m s hs`, derive in `Frege` that
if line `t` subsumes some initial clause, then `extValid → extSat → extLine t`. -/
theorem exists_frege_resStep_left :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (t : Fin s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      ∃ L, Frege.IsProof Γ L ∧
        imp (orList ((List.finRange m).map fun j =>
          resSameClause (n := n) (m := m) (s := s)
            (.posInit j) (.negInit j) (.posLine t) (.negLine t)))
          (imp (var .extValid) (imp (var .extSat) (var (.extLine t)))) ∈ L ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 7 := by
  obtain ⟨Csame, hCsame⟩ := exists_frege_resSameClause_transfer
  let ψinit : Formula (Fin 5) :=
    imp (Formula.iff (var 0) (var 1)) (imp (imp (var 1) (var 2))
      (imp (imp (var 3) (imp (var 2) (var 4))) (imp (var 3) (imp (var 0) (var 4)))))
  have hψinit : ∀ σ : Fin 5 → Bool, ψinit.eval σ = true := fun σ => by
    simp only [ψinit, Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Cinit := Frege.tautBound 5 ψinit.size
  let ψwrap1 : Formula (Fin 5) :=
    imp (imp (var 0) (imp (var 1) (var 2)))
      (imp (Formula.iff (var 3) (var 2)) (imp (var 0) (imp (var 4) (imp (var 1) (var 3)))))
  have hψwrap1 : ∀ σ : Fin 5 → Bool, ψwrap1.eval σ = true := fun σ => by
    simp only [ψwrap1, Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Cwrap1 := Frege.tautBound 5 ψwrap1.size
  let C_b : ℕ := 20 * (25 + Csame + Cinit + Cwrap1 + 100)
  refine ⟨C_b + 800, fun {n m s} hs t Γ hExtΓ => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let invT : Formula (ResRFNVar n m s) :=
    imp (var .extValid) (imp (var .extSat) (var (.extLine t)))
  have hExtSat_mem : Formula.iff (var .extSat) (resCnfSatFormula n m s) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  have hExtLine_mem : Formula.iff (var (.extLine t))
      (resClauseSatOf (.posLine t) (.negLine t)) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  let cnfItems := (List.finRange m).map fun j =>
    resClauseSatOf (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
  have hlenL : m ≤ N ^ 3 :=
    (by dsimp only [N]; omega : m ≤ N).trans (Nat.le_self_pow (by decide) N)
  refine frege_orList_elim_pow7 hN1 (by simpa using hlenL)
    ((size_resStep_left_le t).trans (Nat.mul_le_mul_right _ (by omega))) le_rfl fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  let H := resSameClause (n := n) (m := m) (s := s) (.posInit j) (.negInit j) (.posLine t)
    (.negLine t)
  let satJ := resClauseSatOf (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
  let satT := resClauseSatOf (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
  obtain ⟨L1, hL1, hm1, hsz1⟩ := Frege.derivesIn_listConnective_mem false Γ cnfItems
    (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
  have hm1' : imp (resCnfSatFormula n m s) satJ ∈ L1 := hm1
  obtain ⟨L2, hL2, hm2, hsz2⟩ := hCsame Γ (.posInit j) (.negInit j) (.posLine t) (.negLine t)
  let Mi := 15 * N ^ 2
  have h1N2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
  have hJ_sz := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
  have hT_sz := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
  have hH_sz := size_resSameClause_le (n := n) (m := m) (s := s)
    (.posInit j) (.negInit j) (.posLine t) (.negLine t)
  have hnN2 : n + 1 ≤ N ^ 2 := by dsimp only [N]; nlinarith
  have hS_Mi : (resCnfSatFormula n m s).size + 1 ≤ Mi := by
    have hS_sz := size_resCnfSatFormula_le n m s
    have hmnN2 : (m + 1) * (n + 1) ≤ N ^ 2 := by dsimp only [N]; nlinarith
    have h14 : 14 * (m + 1) * (n + 1) ≤ 14 * N ^ 2 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 14 hmnN2
    dsimp only [Mi]; omega
  obtain ⟨L3, hL3, hm3, hsz3⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψinit hψinit
    ![var .extSat, resCnfSatFormula n m s, satJ, H, satT] (M := Mi)
    (forall_fin5_le (by simp only [Proposition.size, Mi]; omega) (by omega)
      (by dsimp only [satJ, Mi]; omega) (by dsimp only [H, Mi]; omega)
      (by dsimp only [satT, Mi]; omega))
  have hm3' : imp (Formula.iff (var .extSat) (resCnfSatFormula n m s))
      (imp (imp (resCnfSatFormula n m s) satJ)
        (imp (imp H (imp satJ satT)) (imp H (imp (var .extSat) satT)))) ∈ L3 := hm3
  obtain ⟨L4, hL4, hm4, hsz4⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψwrap1 hψwrap1
    ![H, var .extSat, satT, var (.extLine t), var .extValid] (M := Mi)
    (forall_fin5_le (by dsimp only [H, Mi]; omega) (by simp only [Proposition.size, Mi]; omega)
      (by dsimp only [satT, Mi]; omega) (by simp only [Proposition.size, Mi]; omega)
      (by simp only [Proposition.size, Mi]; omega))
  have hm4' : imp (imp H (imp (var .extSat) satT))
      (imp (Formula.iff (var (.extLine t)) satT) (imp H invT)) ∈ L4 := hm4
  obtain ⟨P1, hP1, hmP1, hszP1⟩ := Frege.DerivesIn.dMp3 ⟨L3, hL3, hm3', le_rfl⟩
    (Frege.DerivesIn.dHyp hExtSat_mem) ⟨L1, hL1, hm1', le_rfl⟩ ⟨L2, hL2, hm2, le_rfl⟩
  obtain ⟨P2, hP2, hmP2, hszP2⟩ := Frege.DerivesIn.dMp2 ⟨L4, hL4, hm4', le_rfl⟩
    ⟨P1, hP1, hmP1, le_rfl⟩ (Frege.DerivesIn.dHyp hExtLine_mem)
  refine ⟨P2, hP2, hmP2, ?_⟩
  have hN23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N3 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
  have h1 : proofSize L1 ≤ 15 * 25 * N ^ 3 := by
    simp only [cnfItems, List.length_map, List.length_finRange] at hsz1
    have ha : (m + 1) * ((resCnfSatFormula n m s).size + 1) ≤ 15 * N ^ 3 :=
      (Nat.mul_le_mul (by dsimp only [N]; omega : m + 1 ≤ N) hS_Mi).trans
        (by dsimp only [Mi]; ring_nf; exact le_rfl)
    exact scale_mul_le (by rw [← mul_assoc]; exact hsz1) ha
  have h2 : proofSize L2 ≤ Csame * N ^ 3 :=
    hsz2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N]; omega) 3))
  have hMi3 : Mi + 1 ≤ 16 * N ^ 3 :=
    (by dsimp only [Mi]; omega : Mi + 1 ≤ 16 * N ^ 2).trans (Nat.mul_le_mul_left 16 hN23)
  have h3 : proofSize L3 ≤ 16 * Cinit * N ^ 3 := scale_mul_le hsz3 hMi3
  have h4 : proofSize L4 ≤ 16 * Cwrap1 * N ^ 3 := scale_mul_le hsz4 hMi3
  simp only [invT, Formula.size_iff, Proposition.size] at hszP1 hszP2
  have htot : (15 * 25 + Csame + 16 * Cinit + 16 * Cwrap1 + 500) * N ^ 3 ≤ C_b * N ^ 3 :=
    Nat.mul_le_mul_right _ (by dsimp only [C_b]; omega)
  have hring : 15 * 25 * N ^ 3 + Csame * N ^ 3 + 16 * Cinit * N ^ 3 + 16 * Cwrap1 * N ^ 3 +
      500 * N ^ 3 = (15 * 25 + Csame + 16 * Cinit + 16 * Cwrap1 + 500) * N ^ 3 := by ring
  dsimp only [satJ, satT, H, Mi] at hS_Mi hJ_sz hT_sz hH_sz hszP1 hszP2
  change proofSize P2 ≤ C_b * N ^ 3
  clear * - hszP1 hszP2 h1 h2 h3 h4 hS_Mi hJ_sz hT_sz hH_sz hnN2 hN23 h1N3 htot hring
  omega

/-- Single resolvent branch `(a, b, v)` for the inductive resolution step: derives
`resIsResolventOf a b k v → extValid → extSat → extLine k` in `O((n + m + s + 1) ^ 3)` symbols. -/
theorem exists_frege_resStep_right_branch :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s) (a b : Fin k) (v : Fin n)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      (∀ u : Fin k,
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨u.val, u.isLt.trans hk⟩))) ∈ Γ) →
      ∃ L, Frege.IsProof Γ L ∧
        imp (resIsResolventOf (n := n) (m := m) (s := s)
              (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
              (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
              (.posLine ⟨k, hk⟩) (.negLine ⟨k, hk⟩) v)
          (imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨k, hk⟩)))) ∈ L ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 3 := by
  obtain ⟨Cres, hCres⟩ := exists_frege_resIsResolventOf_transfer
  let ψres1 : Formula (Fin 5) :=
    imp (imp (var 0) (imp (var 1) (imp (var 2) (var 3))))
      (imp (Formula.iff (var 4) (var 3)) (imp (var 0) (imp (var 1) (imp (var 2) (var 4)))))
  have hψres1 : ∀ σ : Fin 5 → Bool, ψres1.eval σ = true := fun σ => by
    simp only [ψres1, Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Cres1 := Frege.tautBound 5 ψres1.size
  obtain ⟨Cswap, hCswap⟩ := frege_schema_rfn_swap
  let ψres3 : Formula (Fin 5) :=
    imp (imp (var 0) (imp (var 1) (imp (var 2) (var 3))))
      (imp (var 0) (imp (imp (var 4) (var 1)) (imp (imp (var 4) (var 2)) (imp (var 4) (var 3)))))
  have hψres3 : ∀ σ : Fin 5 → Bool, ψres3.eval σ = true := fun σ => by
    simp only [ψres3, Proposition.eval_imp_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Cres3 := Frege.tautBound 5 ψres3.size
  let ψres4 : Formula (Fin 5) :=
    imp (imp (var 0) (imp (var 1) (imp (var 2) (var 3))))
      (imp (imp (var 4) (var 1)) (imp (imp (var 4) (var 2)) (imp (var 0) (imp (var 4) (var 3)))))
  have hψres4 : ∀ σ : Fin 5 → Bool, ψres4.eval σ = true := fun σ => by
    simp only [ψres4, Proposition.eval_imp_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  let Cres4 := Frege.tautBound 5 ψres4.size
  let C_b : ℕ := Cres + 25 * (Cres1 + 2 * Cswap + Cres3 + 3 * Cres4 + 200) + 100
  refine ⟨C_b, fun {n m s} hs k hk a b v Γ hExtΓ hPrev => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let t : Fin s := ⟨k, hk⟩
  let a' : Fin s := ⟨a.val, a.isLt.trans hk⟩
  let b' : Fin s := ⟨b.val, b.isLt.trans hk⟩
  let H := resIsResolventOf (n := n) (m := m) (s := s)
    (.posLine a') (.negLine a') (.posLine b') (.negLine b') (.posLine t) (.negLine t) v
  let satA := resClauseSatOf (n := n) (m := m) (s := s) (.posLine a') (.negLine a')
  let satB := resClauseSatOf (n := n) (m := m) (s := s) (.posLine b') (.negLine b')
  let satT := resClauseSatOf (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
  have hExtLine : ∀ u : Fin s,
      Formula.iff (var (.extLine u)) (resClauseSatOf (.posLine u) (.negLine u)) ∈ Γ := fun u =>
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  obtain ⟨L1, hL1, hm1, hsz1⟩ :=
    hCres Γ (.posLine a') (.negLine a') (.posLine b') (.negLine b') (.posLine t) (.negLine t) v
  let Mr := 21 * N
  have hHM : H.size ≤ Mr := (size_resIsResolventOf_le ..).trans (by dsimp only [Mr, N]; omega)
  have hAM : satA.size ≤ Mr := (size_resClauseSatOf_le ..).trans (by dsimp only [Mr, N]; omega)
  have hBM : satB.size ≤ Mr := (size_resClauseSatOf_le ..).trans (by dsimp only [Mr, N]; omega)
  have hTM : satT.size ≤ Mr := (size_resClauseSatOf_le ..).trans (by dsimp only [Mr, N]; omega)
  have h1M : (1 : ℕ) ≤ Mr := by dsimp only [Mr, N]; omega
  obtain ⟨L2, hL2, hm2, hsz2⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψres1 hψres1
    ![H, satA, satB, satT, var (.extLine t)] (M := Mr)
    (forall_fin5_le hHM hAM hBM hTM h1M)
  have hm2' : imp (imp H (imp satA (imp satB satT)))
      (imp (Formula.iff (var (.extLine t)) satT)
        (imp H (imp satA (imp satB (var (.extLine t)))))) ∈ L2 := hm2
  obtain ⟨L3, hL3, hm3, hsz3⟩ := hCswap Γ (var .extValid) (var .extSat) (var (.extLine a')) satA
    Mr h1M h1M h1M hAM
  obtain ⟨L4, hL4, hm4, hsz4⟩ := hCswap Γ (var .extValid) (var .extSat) (var (.extLine b')) satB
    Mr h1M h1M h1M hBM
  obtain ⟨L5, hL5, hm5, hsz5⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψres3 hψres3
    ![H, satA, satB, var (.extLine t), var .extSat] (M := Mr)
    (forall_fin5_le hHM hAM hBM h1M h1M)
  have hm5' : imp (imp H (imp satA (imp satB (var (.extLine t)))))
      (imp H (imp (imp (var .extSat) satA)
        (imp (imp (var .extSat) satB) (imp (var .extSat) (var (.extLine t)))))) ∈ L5 := hm5
  obtain ⟨L6, hL6, hm6, hsz6⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψres4 hψres4
    ![H, imp (var .extSat) satA, imp (var .extSat) satB,
      imp (var .extSat) (var (.extLine t)), var .extValid] (M := 2 * Mr + 1)
    (forall_fin5_le (hHM.trans (by omega)) (by simp only [Proposition.size]; omega)
      (by simp only [Proposition.size]; omega) (by simp only [Proposition.size]; omega)
      (by simp only [Proposition.size]; omega))
  have hm6' : imp (imp H (imp (imp (var .extSat) satA)
        (imp (imp (var .extSat) satB) (imp (var .extSat) (var (.extLine t))))))
      (imp (imp (var .extValid) (imp (var .extSat) satA))
        (imp (imp (var .extValid) (imp (var .extSat) satB))
          (imp H (imp (var .extValid) (imp (var .extSat) (var (.extLine t))))))) ∈ L6 := hm6
  obtain ⟨P1, hP1, hmP1, hszP1⟩ := Frege.DerivesIn.dMp2 ⟨L2, hL2, hm2', le_rfl⟩
    ⟨L1, hL1, hm1, le_rfl⟩ (Frege.DerivesIn.dHyp (hExtLine t))
  obtain ⟨P2, hP2, hmP2, hszP2⟩ := Frege.DerivesIn.dMp2 ⟨L3, hL3, hm3, le_rfl⟩
    (Frege.DerivesIn.dHyp (hPrev a)) (Frege.DerivesIn.dHyp (hExtLine a'))
  obtain ⟨P3, hP3, hmP3, hszP3⟩ := Frege.DerivesIn.dMp2 ⟨L4, hL4, hm4, le_rfl⟩
    (Frege.DerivesIn.dHyp (hPrev b)) (Frege.DerivesIn.dHyp (hExtLine b'))
  obtain ⟨P4, hP4, hmP4, hszP4⟩ :=
    Frege.DerivesIn.dMp ⟨L5, hL5, hm5', le_rfl⟩ ⟨P1, hP1, hmP1, le_rfl⟩
  obtain ⟨P5, hP5, hmP5, hszP5⟩ := Frege.DerivesIn.dMp3 ⟨L6, hL6, hm6', le_rfl⟩
    ⟨P4, hP4, hmP4, le_rfl⟩ ⟨P2, hP2, hmP2, le_rfl⟩ ⟨P3, hP3, hmP3, le_rfl⟩
  refine ⟨P5, hP5, hmP5, ?_⟩
  have hN13 : N ≤ N ^ 3 := Nat.le_self_pow (by decide) N
  have hMr1 : Mr + 1 ≤ 25 * N ^ 3 := by dsimp only [Mr]; omega
  have hMr2 : 2 * Mr + 1 + 1 ≤ 75 * N ^ 3 := by dsimp only [Mr]; omega
  have h1 : proofSize L1 ≤ Cres * N ^ 3 :=
    hsz1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
  have h2 := scale_mul_le hsz2 hMr1
  have h3 := scale_mul_le hsz3 hMr1
  have h4 := scale_mul_le hsz4 hMr1
  have h5 := scale_mul_le hsz5 hMr1
  have h6 := scale_mul_le hsz6 hMr2
  have h7 : 200 * (Mr + 1) ≤ 5000 * N ^ 3 := by omega
  have hring : Cres * N ^ 3 + 25 * Cres1 * N ^ 3 + 25 * Cswap * N ^ 3 + 25 * Cswap * N ^ 3 +
      25 * Cres3 * N ^ 3 + 75 * Cres4 * N ^ 3 + 5000 * N ^ 3 ≤ C_b * N ^ 3 := by
    calc _ = (Cres + 25 * (Cres1 + 2 * Cswap + Cres3 + 3 * Cres4 + 200)) * N ^ 3 := by ring
      _ ≤ C_b * N ^ 3 := Nat.mul_le_mul_right _ (Nat.le_add_right _ 100)
  simp only [Formula.size_iff, Proposition.size]
    at hszP1 hszP2 hszP3 hszP4 hszP5
  dsimp only [satA, satB, satT] at hAM hBM hTM hszP1 hszP2 hszP3 hszP4 hszP5
  change proofSize P5 ≤ C_b * N ^ 3
  clear * - hszP1 hszP2 hszP3 hszP4 hszP5 h1 h2 h3 h4 h5 h6 h7 hring hHM hAM hBM hTM h1M
  linarith

/-- Resolution half of the inductive step: given `resExtBase n m s hs` and the invariants for
`a < k`, derive in `Frege` that if line `k` is a resolvent of two earlier lines, then
`extValid → extSat → extLine k`. -/
theorem exists_frege_resStep_right :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      (∀ a : Fin k,
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨a.val, a.isLt.trans hk⟩))) ∈ Γ) →
      ∃ L, Frege.IsProof Γ L ∧
        imp (orList ((List.finRange k).flatMap fun a =>
          (List.finRange k).flatMap fun b =>
            (List.finRange n).map fun v =>
              resIsResolventOf (n := n) (m := m) (s := s)
                (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
                (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
                (.posLine ⟨k, hk⟩) (.negLine ⟨k, hk⟩) v))
          (imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨k, hk⟩)))) ∈ L ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 7 := by
  obtain ⟨C_b, hC_b⟩ := exists_frege_resStep_right_branch
  refine ⟨C_b + 800, fun {n m s} hs k hk Γ hExtΓ hPrev => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let t : Fin s := ⟨k, hk⟩
  let rightItems := (List.finRange k).flatMap fun a =>
    (List.finRange k).flatMap fun b =>
      (List.finRange n).map fun v =>
        resIsResolventOf (n := n) (m := m) (s := s)
          (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
          (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
          (.posLine t) (.negLine t) v
  have hlenR : rightItems.length ≤ N ^ 3 := by
    have hsN : s ≤ N := by dsimp only [N]; omega
    have hnN : n ≤ N := by dsimp only [N]; omega
    calc rightItems.length ≤ s * s * n := length_resStep_right_le t
      _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hsN hsN) hnN
      _ = N ^ 3 := by ring
  refine frege_orList_elim_pow7 hN1 hlenR
    ((size_resStep_right_le t).trans (Nat.mul_le_mul_right _ (by omega))) le_rfl fun x hx => ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨a, b, v, rfl⟩ := hx
  exact hC_b hs k hk a b v Γ hExtΓ hPrev

/-- Single inductive step in `Frege`: given `resExtBase n m s hs` and the constant-size line truth
invariants `extValid → extSat → extLine a` for all `a < k`, derive `extValid → extSat → extLine k`
in `O((n + m + s + 1) ^ 7)` `Frege` symbols. -/
theorem exists_frege_resStep_ind :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      (∀ a : Fin k,
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨a.val, a.isLt.trans hk⟩))) ∈ Γ) →
      ∃ L, Frege.IsProof Γ L ∧
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨k, hk⟩))) ∈ L ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 7 := by
  obtain ⟨Cleft, hCleft⟩ := exists_frege_resStep_left
  obtain ⟨Cright, hCright⟩ := exists_frege_resStep_right
  let ψext : Formula (Fin 4) :=
    imp (Formula.iff (var 0) (.and (var 1) (var 2)))
      (imp (imp (var 1) (var 3)) (imp (var 0) (var 3)))
  have hψext : ∀ σ : Fin 4 → Bool, ψext.eval σ = true := fun σ => by
    simp only [ψext, Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl
  let Cext := Frege.tautBound 4 ψext.size
  let ψfin : Formula (Fin 4) :=
    imp (imp (var 0) (var 1))
      (imp (imp (var 1) (imp (var 0) (imp (var 2) (var 3))))
        (imp (var 0) (imp (var 2) (var 3))))
  have hψfin : ∀ σ : Fin 4 → Bool, ψfin.eval σ = true := fun σ => by
    simp only [ψfin, Proposition.eval_imp_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl
  let Cfin := Frege.tautBound 4 ψfin.size
  refine ⟨65 * 25 + 61 * Cext + 41 * Cfin + Cleft + Cright + 2000,
    fun {n m s} hs k hk Γ hExtΓ hPrev => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let stepItems := (List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s))
  let t : Fin s := ⟨k, hk⟩
  let invT : Formula (ResRFNVar n m s) :=
    imp (var .extValid) (imp (var .extSat) (var (.extLine t)))
  have hExtValid_mem : Formula.iff (var .extValid) (resProofValidFormula n m s hs) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  obtain ⟨L_aelim, hL_aelim, hm_aelim, hsz_aelim⟩ :=
    Frege.derivesIn_listConnective_mem false Γ stepItems
      (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
  let Mv := 60 * N ^ 5
  have hPV := size_resProofValidFormula_le n m s hs
  let stepF := resStepValidFormula (n := n) (m := m) (s := s) t
  have hStepSz : stepF.size ≤ 40 * N ^ 4 := size_resStepValidFormula_le t
  have hN45 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hAndSteps_sz : (andList stepItems).size ≤ Mv := by
    simp only [resProofValidFormula, Proposition.size] at hPV
    dsimp only [stepItems, Mv, N]; omega
  have hEmpLast_sz : (resEmptyLineFormula (n := n) (m := m) (s := s)
      ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩).size ≤ Mv := by
    simp only [resProofValidFormula, Proposition.size] at hPV
    dsimp only [Mv, N]; omega
  obtain ⟨L_ext, hL_ext, hm_ext, hsz_ext⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψext hψext
    ![var .extValid, andList stepItems,
      resEmptyLineFormula (n := n) (m := m) (s := s) ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩,
      stepF] (M := Mv)
    (forall_fin4_le (by simp only [Proposition.size, Mv]; omega) hAndSteps_sz hEmpLast_sz
      (by dsimp only [Mv]; omega))
  have hm_ext' : imp (Formula.iff (var .extValid) (resProofValidFormula n m s hs))
      (imp (imp (andList stepItems) stepF) (imp (var .extValid) stepF)) ∈ L_ext := hm_ext
  obtain ⟨L_vstep, hL_vstep, hm_vstep, hsz_vstep⟩ := Frege.DerivesIn.dMp2
    ⟨L_ext, hL_ext, hm_ext', le_rfl⟩ (Frege.DerivesIn.dHyp hExtValid_mem)
    ⟨L_aelim, hL_aelim, hm_aelim, le_rfl⟩
  obtain ⟨Lleft, hLleft, hmLeft, hszLeft⟩ := hCleft hs t Γ hExtΓ
  obtain ⟨Lright, hLright, hmRight, hszRight⟩ := hCright hs k hk Γ hExtΓ hPrev
  obtain ⟨Lfin, hLfin, hmFin, hszFin⟩ := Frege.derivesIn_tautSubst (Γ := Γ) ψfin hψfin
    ![var .extValid, stepF, var .extSat, var (.extLine t)] (M := 40 * N ^ 4)
    (forall_fin4_le (by simp only [Proposition.size]; omega) hStepSz
      (by simp only [Proposition.size]; omega) (by simp only [Proposition.size]; omega))
  have hmFin' : imp (imp (var .extValid) stepF) (imp (imp stepF invT) invT) ∈ Lfin := hmFin
  obtain ⟨Lstep, hLstep, hmStep, hszStep⟩ := Frege.DerivesIn.dMp2
    (Frege.DerivesIn.dAx (Frege.IsAxiom.orElim _ _ invT))
    ⟨Lleft, hLleft, hmLeft, le_rfl⟩ ⟨Lright, hLright, hmRight, le_rfl⟩
  obtain ⟨Lout, hLout, hmOut, hszOut⟩ := Frege.DerivesIn.dMp2 ⟨Lfin, hLfin, hmFin', le_rfl⟩
    ⟨L_vstep, hL_vstep, hm_vstep, le_rfl⟩ ⟨Lstep, hLstep, hmStep, le_rfl⟩
  refine ⟨Lout, hLout, hmOut, ?_⟩
  have hN47 : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by omega)
  have hN57 : N ^ 5 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by omega)
  have hN67 : N ^ 6 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N7 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
  have hL_aelim_le : proofSize L_aelim ≤ 65 * 25 * N ^ 7 := by
    have ha : (s + 1) * ((andList stepItems).size + 1) ≤ 65 * N ^ 7 :=
      ((Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [Mv] at hAndSteps_sz; omega) :
        _ ≤ N * (65 * N ^ 5)).trans (by ring_nf; exact le_rfl)).trans (Nat.mul_le_mul_left 65 hN67)
    simp only [stepItems, List.length_map, List.length_finRange] at hsz_aelim
    exact scale_mul_le (by rw [← mul_assoc]; exact hsz_aelim) ha
  have hL_ext_le : proofSize L_ext ≤ 61 * Cext * N ^ 7 :=
    scale_mul_le hsz_ext (by dsimp only [Mv]; omega)
  have hLfin_le : proofSize Lfin ≤ 41 * Cfin * N ^ 7 :=
    scale_mul_le hszFin (by omega)
  have hLeftSz : _ ≤ 15 * N ^ 4 := size_resStep_left_le (n := n) (m := m) (s := s) t
  have hRightSz : _ ≤ 24 * N ^ 4 := size_resStep_right_le (n := n) (m := m) (s := s) t
  simp only [Formula.size_iff, Proposition.size, invT]
    at hsz_vstep hszStep hszOut
  dsimp only [t, stepF, Mv] at hStepSz hLeftSz hRightSz hAndSteps_sz hsz_vstep hszStep hszOut
  have hring : 65 * 25 * N ^ 7 + 61 * Cext * N ^ 7 + 41 * Cfin * N ^ 7 + Cleft * N ^ 7 +
      Cright * N ^ 7 + 2000 * N ^ 7 =
      (65 * 25 + 61 * Cext + 41 * Cfin + Cleft + Cright + 2000) * N ^ 7 := by ring
  have hPV' : (resProofValidFormula n m s hs).size ≤ 60 * N ^ 5 := hPV
  have hszL' : proofSize Lleft ≤ Cleft * N ^ 7 := hszLeft
  have hszR' : proofSize Lright ≤ Cright * N ^ 7 := hszRight
  change proofSize Lout ≤ (65 * 25 + 61 * Cext + 41 * Cfin + Cleft + Cright + 2000) * N ^ 7
  clear * - hsz_vstep hszStep hszOut hL_aelim_le hL_ext_le hLfin_le hszL' hszR'
    hAndSteps_sz hPV' hStepSz hLeftSz hRightSz hN47 hN57 h1N7 hring
  omega

/-- Inductive `Frege` derivation from `resExtBase n m s hs` of all line invariants
`extValid → extSat → extLine t` (`t : Fin s`) in `O((n + m + s + 1) ^ 8)` symbols. -/
theorem exists_frege_resStep_all :
    ∃ C : ℕ, ∀ (n m s : ℕ) (hs : 0 < s),
      ∃ L, Frege.IsProof (resExtBase n m s hs) L ∧
        (∀ t : Fin s,
          imp (var .extValid) (imp (var .extSat) (var (.extLine t))) ∈ L) ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 8 := by
  obtain ⟨Cstep, hCstep⟩ := exists_frege_resStep_ind
  refine ⟨Cstep, fun n m s hs => ?_⟩
  let N := n + m + s + 1
  let Γ := resExtBase n m s hs
  let inv (t : Fin s) : Formula (ResRFNVar n m s) :=
    imp (var .extValid) (imp (var .extSat) (var (.extLine t)))
  have hInd : ∀ k (hk : k ≤ s), ∃ L, Frege.IsProof Γ L ∧
      (∀ t : Fin k, inv ⟨t.val, t.isLt.trans_le hk⟩ ∈ L) ∧
      proofSize L ≤ k * (Cstep * N ^ 7) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], .nil, fun t => t.elim0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨Lk, hLk, hmLk, hszLk⟩ := ih (Nat.le_of_succ_le hk)
      let Δ := (List.finRange k).map fun a => inv ⟨a.val, a.isLt.trans_le (Nat.le_of_succ_le hk)⟩
      obtain ⟨Step, hStep, hmStep, hszStep⟩ := hCstep hs k hk (Γ ++ Δ)
        (fun χ hχ => List.mem_append_left _ hχ)
        (fun a => List.mem_append_right _ (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩))
      obtain ⟨L', ⟨M', rfl, hM', hM'_sz⟩, hM'_mem⟩ :=
        Frege.GrowsSize.cut hLk (fun δ hδ => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hδ
          exact hmLk a) ⟨Step, hStep, hmStep, hszStep⟩
      refine ⟨M' ++ Lk, hM', fun t => ?_, ?_⟩
      · by_cases hlt : t.val < k
        · exact List.mem_append_right _ (hmLk ⟨t.val, hlt⟩)
        · have heq : t.val = k := by have := t.isLt; omega
          have hfin : (⟨t.val, t.isLt.trans_le hk⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext heq
          rw [hfin]
          exact hM'_mem
      · simp only [proofSize_append, Nat.add_mul, one_mul]
        have hM'_sz' : proofSize M' ≤ Cstep * N ^ 7 := hM'_sz
        clear * - hM'_sz' hszLk
        omega
  obtain ⟨Ls, hLs, hmLs, hszLs⟩ := hInd s le_rfl
  refine ⟨Ls, hLs, hmLs, ?_⟩
  change proofSize Ls ≤ Cstep * N ^ 8
  calc proofSize Ls ≤ s * (Cstep * N ^ 7) := hszLs
    _ ≤ N * (Cstep * N ^ 7) := Nat.mul_le_mul_right _ (by dsimp only [N]; omega)
    _ = Cstep * N ^ 8 := by ring

private theorem frege_schema_rfn_end :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (a b c d e : Formula V) (M : ℕ),
      a.size ≤ M → b.size ≤ M → c.size ≤ M → d.size ≤ M → e.size ≤ M →
      ∃ L, Frege.IsProof Γ L ∧ imp (Formula.iff a (.and b c))
        (imp (imp a (imp d e)) (imp (imp c (imp e ⊥)) (imp a (imp d ⊥)))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  let ψ : Formula (Fin 5) :=
    imp (Formula.iff (var 0) (.and (var 1) (var 2)))
      (imp (imp (var 0) (imp (var 3) (var 4))) (imp (imp (var 2) (imp (var 4) ⊥))
        (imp (var 0) (imp (var 3) ⊥))))
  have hψ : ∀ σ : Fin 5 → Bool, ψ.eval σ = true := fun σ => by
    simp only [ψ, Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_atom_bool, Proposition.eval_bot_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
  exact ⟨Frege.tautBound 5 ψ.size, fun Γ a b c d e M ha hb hc hd he =>
    Frege.derivesIn_tautSubst (Γ := Γ) ψ hψ ![a, b, c, d, e] (forall_fin5_le ha hb hc hd he)⟩

private theorem frege_schema_rfn_unw :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (a b c d : Formula V) (M : ℕ),
      a.size ≤ M → b.size ≤ M → c.size ≤ M → d.size ≤ M →
      ∃ L, Frege.IsProof Γ L ∧
        imp (Formula.iff a b) (imp (Formula.iff c d) (imp (imp a (imp c ⊥)) (imp b (imp d ⊥)))) ∈
          L ∧ proofSize L ≤ C * (M + 1) := by
  let ψ : Formula (Fin 4) :=
    imp (Formula.iff (var 0) (var 1))
      (imp (Formula.iff (var 2) (var 3))
        (imp (imp (var 0) (imp (var 2) ⊥)) (imp (var 1) (imp (var 3) ⊥))))
  have hψ : ∀ σ : Fin 4 → Bool, ψ.eval σ = true := fun σ => by
    simp only [ψ, Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_atom_bool, Proposition.eval_bot_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl
  exact ⟨Frege.tautBound 4 ψ.size, fun Γ a b c d M ha hb hc hd =>
    Frege.derivesIn_tautSubst (Γ := Γ) ψ hψ ![a, b, c, d] (forall_fin4_le ha hb hc hd)⟩

/-- **Explicit polynomial-symbol-size `EF` proof of `RFN(Resolution)`**: for all `n, m` and `s > 0`,
`rfnResolution n m s hs` has a closed `EF` proof of total symbol size `≤ C * (n + m + s + 1) ^ 8`,
using `2 + s` fresh extension atoms to keep every inductive line truth invariant of constant
formula size. -/
theorem derivableInSize_rfnResolution :
    ∃ C : ℕ, ∀ (n m s : ℕ) (hs : 0 < s),
      DerivableInSize ([] : List (Formula (ResRFNVar n m s)))
        (rfnResolution n m s hs) (C * (n + m + s + 1) ^ 8) := by
  obtain ⟨Call, hCall⟩ := exists_frege_resStep_all
  obtain ⟨Cemp, hCemp⟩ := exists_frege_resEmptyLine_contra
  obtain ⟨Cend, hCend⟩ := frege_schema_rfn_end
  obtain ⟨Cunw, hCunw⟩ := frege_schema_rfn_unw
  obtain ⟨Cswap, hCswap⟩ := frege_schema_rfn_swap
  refine ⟨Call + Cemp + 65 * (Cswap + Cend + 3 * Cunw + 200) + 500, fun n m s hs => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let Γ := resExtBase n m s hs
  obtain ⟨Ls, hLs, hmLs, hszLs⟩ := hCall n m s hs
  let last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  let satLast := resClauseSatOf (n := n) (m := m) (s := s) (.posLine last) (.negLine last)
  let empLast := resEmptyLineFormula (n := n) (m := m) (s := s) last
  let stepAnd := andList ((List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s)))
  obtain ⟨Lemp, hLemp, hmEmp, hszEmp⟩ := hCemp Γ last
  have hPV := size_resProofValidFormula_le n m s hs
  have hCS := size_resCnfSatFormula_le n m s
  have hSatLast := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine last) (.negLine last)
  have hEmpLast := size_resEmptyLineFormula_le (n := n) (m := m) (s := s) last
  let Mbig := 60 * N ^ 5
  have hN25 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
  have hN58 : N ^ 5 ≤ N ^ 8 := Nat.pow_le_pow_right hN1 (by omega)
  have hN38 : N ^ 3 ≤ N ^ 8 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hnN5 : n + 1 ≤ N ^ 5 := (by dsimp only [N]; omega : n + 1 ≤ N).trans
    (Nat.le_self_pow (by decide) N)
  have hmnN2 : (m + 1) * (n + 1) ≤ N ^ 2 := by dsimp only [N]; nlinarith
  have hstepAnd_sz : stepAnd.size ≤ Mbig := by
    simp only [resProofValidFormula, Proposition.size] at hPV
    dsimp only [stepAnd, Mbig, N]; omega
  have hCS_sz : (resCnfSatFormula n m s).size ≤ Mbig := by
    have h14 : 14 * (m + 1) * (n + 1) ≤ 14 * N ^ 2 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 14 hmnN2
    dsimp only [Mbig]; omega
  have hSat_sz : satLast.size ≤ Mbig := by dsimp only [satLast, Mbig]; omega
  have hEmp_sz : empLast.size ≤ Mbig := by dsimp only [empLast, Mbig]; omega
  have h1M : (1 : ℕ) ≤ Mbig := by dsimp only [Mbig]; omega
  obtain ⟨Lswap, hLswap, hmSwap, hszSwap⟩ := hCswap Γ
    (var .extValid) (var .extSat) (var (.extLine last)) satLast Mbig h1M h1M h1M hSat_sz
  obtain ⟨Lend, hLend, hmEnd, hszEnd⟩ := hCend Γ
    (var .extValid) stepAnd empLast (var .extSat) satLast Mbig h1M hstepAnd_sz hEmp_sz h1M hSat_sz
  obtain ⟨Lunw, hLunw, hmUnw, hszUnw⟩ := hCunw Γ
    (var .extValid) (.and stepAnd empLast) (var .extSat) (resCnfSatFormula n m s) (2 * Mbig + 1)
    (by simp only [Proposition.size]; omega) (by simp only [Proposition.size]; omega)
    (by simp only [Proposition.size]; omega) (by omega)
  have hEvΓ : Formula.iff (var .extValid) (.and stepAnd empLast) ∈ Γ :=
    List.mem_map.2 ⟨(.extValid, resProofValidFormula n m s hs), List.mem_cons_self, rfl⟩
  have hEsΓ : Formula.iff (var .extSat) (resCnfSatFormula n m s) ∈ Γ :=
    List.mem_map.2 ⟨(.extSat, resCnfSatFormula n m s),
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hElΓ : Formula.iff (var (.extLine last)) satLast ∈ Γ :=
    List.mem_map.2 ⟨(.extLine last, satLast),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨last, List.mem_finRange last, rfl⟩)), rfl⟩
  obtain ⟨P1, hP1, hmP1, hsz1⟩ := Frege.DerivesIn.dMp2 ⟨Lswap, hLswap, hmSwap, le_rfl⟩
    ⟨Ls, hLs, hmLs last, le_rfl⟩ (Frege.DerivesIn.dHyp hElΓ)
  obtain ⟨P2, hP2, hmP2, hsz2⟩ := Frege.DerivesIn.dMp3 ⟨Lend, hLend, hmEnd, le_rfl⟩
    (Frege.DerivesIn.dHyp hEvΓ) ⟨P1, hP1, hmP1, le_rfl⟩ ⟨Lemp, hLemp, hmEmp, le_rfl⟩
  obtain ⟨Lfin, hLfin, hmFin, hsz3⟩ := Frege.DerivesIn.dMp3 ⟨Lunw, hLunw, hmUnw, le_rfl⟩
    (Frege.DerivesIn.dHyp hEvΓ) (Frege.DerivesIn.dHyp hEsΓ) ⟨P2, hP2, hmP2, le_rfl⟩
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ :=
    EF.IsProof.cut_frege (Γ := []) (Δ := Γ) (by rw [List.nil_append]; exact hLfin)
      (isProof_resExtBase n m s hs) (fun χ hχ => hχ)
  refine ⟨M' ++ Γ, hM', hM'_mem _ hmFin, ?_⟩
  have hMbig1 : Mbig + 1 ≤ 65 * N ^ 8 := by dsimp only [Mbig]; omega
  have hMbig2 : 2 * Mbig + 1 + 1 ≤ 195 * N ^ 8 := by dsimp only [Mbig]; omega
  have hLemp_le : proofSize Lemp ≤ Cemp * N ^ 8 :=
    hszEmp.trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by dsimp only [N]; omega) 3).trans hN38))
  have hSw_le := scale_mul_le hszSwap hMbig1
  have hEn_le := scale_mul_le hszEnd hMbig1
  have hUn_le := scale_mul_le hszUnw hMbig2
  have h200_le : 200 * (Mbig + 1) ≤ 13000 * N ^ 8 := by
    dsimp only [Mbig]; clear * - h1N5 hN58; omega
  have hΓ_le : proofSize Γ ≤ 250 * N ^ 8 :=
    (proofSize_resExtBase_le n m s hs).trans (Nat.mul_le_mul_left 250 hN58)
  have hsum : Call * N ^ 8 + Cemp * N ^ 8 + 65 * Cswap * N ^ 8 + 65 * Cend * N ^ 8 +
      195 * Cunw * N ^ 8 + 13000 * N ^ 8 + 250 * N ^ 8 ≤
      (Call + Cemp + 65 * (Cswap + Cend + 3 * Cunw + 200) + 500) * N ^ 8 := by
    generalize N ^ 8 = P
    calc _ = (Call + Cemp + 65 * (Cswap + Cend + 3 * Cunw + 200) + 250) * P := by ring
      _ ≤ _ := Nat.mul_le_mul_right P (by omega)
  simp only [proofSize_append, Formula.size_iff, Proposition.size]
    at hsz1 hsz2 hsz3 ⊢
  have hLs_le : proofSize Ls ≤ Call * N ^ 8 := hszLs
  change proofSize M' + proofSize Γ ≤
    (Call + Cemp + 65 * (Cswap + Cend + 3 * Cunw + 200) + 500) * N ^ 8
  clear * - hM'_sz hsz1 hsz2 hsz3 hLs_le hLemp_le hSw_le hEn_le hUn_le h200_le hΓ_le hsum
    hstepAnd_sz hEmp_sz hCS_sz hSat_sz h1M
  linarith

end Cslib.Logic.PL.EF
