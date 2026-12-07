/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Polynomial-size Frege refutations of Tseitin formulas and exponential separation from resolution

This module proves that propositional **Frege** systems (and therefore **Extended Frege**) refute
every unsatisfiable bounded-degree Tseitin formula `CNF.tseitinFormula ends χ` in **polynomial
number of lines and polynomial total symbol size** (`Frege.proofSize`), and combines this upper
bound with `CslibFrontier.Logics.Propositional.Resolution.TseitinExpander` to establish an
unconditional **exponential separation between `Frege` (and `EF`) and `Resolution`**
[Cook and Reckhow][CookReckhow1979] [Tseitin][Tseitin1983] [Urquhart][Urquhart1987]
[Ben-Sasson and Wigderson][BenSassonWigderson2001] [Jukna][Jukna2012].

## Proof overview

1. **Balanced masked XOR trees (`maskedXor`):**
   Over the fixed edge list `es = univ.toList` of length `m = |E|`, a balanced binary tree of
   `φ ⊕ ψ := (φ → ¬ψ) ∧ (¬φ → ψ)` parameterized by a bit-mask `p : E → Bool` has polynomial formula
   size `(maskedXor p es).size ≤ 10 * (m + 1) ^ 3`. Combining two masks pointwise via
   `((A ⊕ B) ⊕ (C ⊕ D)) ↔ ((A ⊕ C) ⊕ (B ⊕ D))` with automatic leaf cancellation `x ⊕ x ↔ ⊥` uses
   `O(m)` Frege lines of maximum formula size `O(m ^ 3)`, using quantitative Kalmár completeness
   (`Frege.derivableInSizeAndWidth_of_valid`) for the constant-size propositional schemas.
2. **Vertex parity extraction and handshake refutation:**
   For each vertex `v` of degree `d ≤ k` and each assignment `f` to its incident edges, the
   corresponding signed literal context `Δ_f` either matches `χ v` (in which case `maskedXor`
   evaluates to `boolConst (χ v)` in `O(m)` lines and `O(m ^ 3)` width) or violates `χ v` (in
   which case `imps Δ_f ⊥` is already a clause hypothesis of `CNF.parityOnEq`). Discharging `Δ_f`
   by `DerivableInSizeAndWidth.deduction` and eliminating the `d` literals via binary case splits
   derives vertex `v`'s parity tree in `O(2 ^ d * (d + 1) * (m + 1))` lines of width `O(m ^ 3)`.
   Folding across all `|V|` vertices cancels every non-loop edge twice
   (`Tseitin.parityOn_univ_parityOn_incidence_eq_false`) while accumulating
   `parityOn univ χ = true`, deriving `⊥` in `O(|V| * 2 ^ k * (k + 1) * |E|)` lines and
   `O(|V| * 2 ^ k * (k + 1) * |E| ^ 4)` total symbol size
   (`Frege.exists_isProof_bot_tseitinFormula`).
3. **Unconditional exponential separation:**
   Instantiating on the `120`-regular expander family of `Tseitin.exists_expander_tseitinFormula`
   (`n ≥ 4392000`, `m ≤ 120 * n`) yields `O(n ^ 2)`-line, `O(n ^ 5)`-symbol-size `Frege` and `EF`
   refutations on the exact same constant-width CNF family whose `Resolution` refutations require
   at least `exp (n / (960 * 36000 ^ 2))` lines
   (`CNF.exists_expander_tseitin_frege_poly_and_resolution_exp`).

## Main results

* `Cslib.Logic.PL.Frege.exists_isProof_bot_tseitinFormula`: polynomial-line and
  polynomial-symbol-size `Frege` refutations of odd-charge Tseitin formulas on bounded-degree
  multigraphs.
* `Cslib.Logic.PL.EF.refutableInSize_tseitinFormula`: polynomial-symbol-size `EF` refutations of
  odd-charge Tseitin formulas.
* `Cslib.Logic.PL.CNF.exists_expander_tseitin_frege_poly_and_resolution_exp`: unconditional
  exponential separation of `Frege` (lines and symbol size) and `EF` from `Resolution` on
  constant-width expander Tseitin formulas.

## Scope

The polynomial `Frege` upper bound holds for bounded-degree multigraphs (`k = O(1)`), matching the
constant-degree CNF encoding `CNF.tseitinFormula` whose own clause count is `O(|V| * 2 ^ k)`.

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
* [A. Urquhart, *Hard examples for resolution*][Urquhart1987]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Logic.PL

open Finset Frege Frege.Formula

namespace Frege

/-! ### 1. Private XOR / Boolean-constant connectives and 4-variable schema instantiation -/

section Schemas

variable {V : Type*}

/-- Propositional exclusive-or connective `(φ → ¬ψ) ∧ (¬φ → ψ)`. -/
@[expose] def xor (φ ψ : Formula V) : Formula V :=
  .and (imp φ (Proposition.neg ψ)) (imp (Proposition.neg φ) ψ)

/-- Propositional Boolean constant (`⊤` for `true`, `⊥` for `false`). -/
@[expose] def boolConst (b : Bool) : Formula V :=
  if b then ⊤ else ⊥

private theorem eval_xor (σ : V → Bool) (φ ψ : Formula V) :
    (xor φ ψ).eval σ = (φ.eval σ ^^ ψ.eval σ) := by
  simp only [xor, Proposition.neg, Proposition.eval_and_bool, Proposition.eval_imp_bool,
    Proposition.eval_bot_bool]
  cases φ.eval σ <;> cases ψ.eval σ <;> rfl

private theorem eval_boolConst (σ : V → Bool) (b : Bool) :
    (boolConst b : Formula V).eval σ = b := by
  cases b <;> rfl

/-- Formula size of `xor φ ψ`. -/
theorem size_xor (φ ψ : Formula V) :
    (xor φ ψ).size = 2 * φ.size + 2 * ψ.size + 7 := by
  simp only [xor, Proposition.neg, Bot.bot, Proposition.size]
  omega

private theorem size_boolConst (b : Bool) :
    (boolConst b : Formula V).size = if b then 3 else 1 := by
  cases b <;> rfl

/-- Upper bound on the formula size of `boolConst b`. -/
theorem size_boolConst_le (b : Bool) : (boolConst b : Formula V).size ≤ 3 := by
  rw [size_boolConst]
  cases b <;> decide

/-- Symbol size of a substituted formula: if every substituted atom has size at most `M`, then
`(φ.subst f).size ≤ φ.size * (M + 1)`. -/
theorem size_subst_le {α β : Type*} {f : α → Formula β} {M : ℕ}
    (hf : ∀ a, (f a).size ≤ M) (φ : Formula α) :
    (φ.subst f).size ≤ φ.size * (M + 1) := by
  induction φ with
  | atom a =>
    simp only [Proposition.subst, Proposition.size, one_mul]
    have := hf a
    omega
  | falsum =>
    simp only [Proposition.subst, Proposition.size, one_mul]
    omega
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Proposition.subst, Proposition.size]
    calc (A.subst f).size + (B.subst f).size + 1
        ≤ A.size * (M + 1) + B.size * (M + 1) + (M + 1) := by omega
      _ = (A.size + B.size + 1) * (M + 1) := by ring

/-- Instantiate any 4-variable propositional tautology of symbol size `≤ 210` via quantitative
Kalmár completeness (`derivableInSizeAndWidth_of_valid`). -/
private theorem tpl_valid {V : Type*} {Γ : List (Formula V)}
    (T : Formula (Fin 4)) (hsz : T.size ≤ 210)
    (hT : ∀ a b c d : Bool, T.eval ![a, b, c, d] = true)
    (A B D F : Formula V) {M : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hD : D.size ≤ M) (hF : F.size ≤ M) :
    DerivableInSizeAndWidth Γ (T.subst ![A, B, D, F]) 35000000 (700000 * (M + 1)) := by
  let atoms : List (Fin 4) := [0, 1, 2, 3]
  have hvalid : ∀ v : Fin 4 → Bool, T.eval v = true := fun v => by
    have hv : v = ![v 0, v 1, v 2, v 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact hT (v 0) (v 1) (v 2) (v 3)
  have hf : ∀ i : Fin 4, (![A, B, D, F] i).size ≤ M := fun i => by fin_cases i <;> assumption
  have hps : proofSize (atoms.map ![A, B, D, F]) ≤ 4 * M := by
    simp only [atoms, List.map_cons, List.map_nil, proofSize_cons, proofSize_nil]
    change A.size + (B.size + (D.size + (F.size + 0))) ≤ 4 * M
    omega
  have hts : (T.subst ![A, B, D, F]).size ≤ 210 * (M + 1) :=
    (size_subst_le hf T).trans (Nat.mul_le_mul_right (M + 1) hsz)
  have hlen : atoms.length = 4 := rfl
  have h := derivableInSizeAndWidth_of_valid (Γ := Γ) atoms (by decide) ![A, B, D, F] T
    (fun a _ => by fin_cases a <;> decide) hvalid
  rw [hlen] at h
  exact h.mono (by omega) (by omega)

private abbrev f0 : Formula (Fin 4) := var 0
private abbrev f1 : Formula (Fin 4) := var 1
private abbrev f2 : Formula (Fin 4) := var 2
private abbrev f3 : Formula (Fin 4) := var 3

private abbrev tEm : Formula (Fin 4) := imp (imp f0 f1) (imp (imp (Proposition.neg f0) f1) f1)
private abbrev tIffT : Formula (Fin 4) :=
  imp (Formula.iff f0 f1) (imp (Formula.iff f1 f2) (Formula.iff f0 f2))
private abbrev tXorEx : Formula (Fin 4) :=
  Formula.iff (xor (xor f0 f1) (xor f2 f3)) (xor (xor f0 f2) (xor f1 f3))
private abbrev tXorCong : Formula (Fin 4) :=
  imp (Formula.iff f0 f1) (imp (Formula.iff f2 f3) (Formula.iff (xor f0 f2) (xor f1 f3)))
private abbrev tXorLeaf (b₁ b₂ : Bool) : Formula (Fin 4) :=
  Formula.iff (xor (if b₁ then f0 else ⊥) (if b₂ then f0 else ⊥)) (if b₁ ^^ b₂ then f0 else ⊥)
private abbrev tLitIff (b : Bool) : Formula (Fin 4) :=
  imp (Formula.signed b f0) (Formula.iff f0 (boolConst b))
private abbrev tXorConst (b₁ b₂ : Bool) : Formula (Fin 4) :=
  imp (Formula.iff f0 (boolConst b₁))
    (imp (Formula.iff f1 (boolConst b₂)) (Formula.iff (xor f0 f1) (boolConst (b₁ ^^ b₂))))
private abbrev tStepConst (b₁ b₂ : Bool) : Formula (Fin 4) :=
  imp (Formula.iff f0 (boolConst b₁))
    (imp (Formula.iff f1 (boolConst b₂))
      (imp (Formula.iff (xor f0 f1) f2) (Formula.iff f2 (boolConst (b₁ ^^ b₂)))))
private abbrev tContra : Formula (Fin 4) :=
  imp (Formula.iff f0 ⊤) (imp (Formula.iff f0 ⊥) ⊥)

private theorem tpl_em {V : Type*} {Γ : List (Formula V)} (A B : Formula V) {M : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) :
    DerivableInSizeAndWidth Γ (imp (imp A B) (imp (imp (Proposition.neg A) B) B))
      35000000 (700000 * (M + 1)) :=
  tpl_valid tEm (by simp only [Proposition.size]; omega)
    (fun a b _ _ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
        Proposition.eval_atom_bool, Matrix.cons_val_zero, Matrix.cons_val_one]
      cases a <;> cases b <;> rfl)
    A B A A hA hB hA hA

private theorem tpl_iffTrans {V : Type*} {Γ : List (Formula V)} (A B D : Formula V) {M : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hD : D.size ≤ M) :
    DerivableInSizeAndWidth Γ
      (imp (Formula.iff A B) (imp (Formula.iff B D) (Formula.iff A D)))
      35000000 (700000 * (M + 1)) :=
  tpl_valid tIffT (by simp only [Formula.size_iff, Proposition.size]; omega)
    (fun a b c _ => by
      simp only [Proposition.eval_imp_bool, Formula.eval_iff, Proposition.eval_atom_bool,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      cases a <;> cases b <;> cases c <;> rfl)
    A B D A hA hB hD hA

private theorem tpl_xorExchange {V : Type*} {Γ : List (Formula V)} (A B D F : Formula V) {M : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hD : D.size ≤ M) (hF : F.size ≤ M) :
    DerivableInSizeAndWidth Γ
      (Formula.iff (xor (xor A B) (xor D F)) (xor (xor A D) (xor B F)))
      35000000 (700000 * (M + 1)) :=
  tpl_valid tXorEx (by simp only [Formula.size_iff, size_xor, Proposition.size]; omega)
    (fun a b c d => by
      simp only [Formula.eval_iff, eval_xor, Proposition.eval_atom_bool,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      cases a <;> cases b <;> cases c <;> cases d <;> rfl)
    A B D F hA hB hD hF

private theorem tpl_xorCongr {V : Type*} {Γ : List (Formula V)} (A B D F : Formula V) {M : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hD : D.size ≤ M) (hF : F.size ≤ M) :
    DerivableInSizeAndWidth Γ
      (imp (Formula.iff A B) (imp (Formula.iff D F) (Formula.iff (xor A D) (xor B F))))
      35000000 (700000 * (M + 1)) :=
  tpl_valid tXorCong (by simp only [Formula.size_iff, size_xor, Proposition.size]; omega)
    (fun a b c d => by
      simp only [Proposition.eval_imp_bool, Formula.eval_iff, eval_xor, Proposition.eval_atom_bool,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      cases a <;> cases b <;> cases c <;> cases d <;> rfl)
    A B D F hA hB hD hF

private theorem tpl_xorLeaf {V : Type*} {Γ : List (Formula V)} (b₁ b₂ : Bool) (A : Formula V)
    {M : ℕ} (hA : A.size ≤ M) :
    DerivableInSizeAndWidth Γ
      (Formula.iff (xor (if b₁ then A else ⊥) (if b₂ then A else ⊥))
        (if b₁ ^^ b₂ then A else ⊥))
      35000000 (700000 * (M + 1)) := by
  have hsz : (tXorLeaf b₁ b₂).size ≤ 210 := by
    cases b₁ <;> cases b₂ <;>
      simp only [Formula.size_iff, size_xor, Proposition.size, Bot.bot, Bool.false_eq_true,
        Bool.xor_false, Bool.false_xor, Bool.xor_self, ↓reduceIte] <;> omega
  have hT : ∀ a b c d : Bool, (tXorLeaf b₁ b₂).eval ![a, b, c, d] = true := fun a _ _ _ => by
    cases b₁ <;> cases b₂ <;> cases a <;>
      simp only [Formula.eval_iff, eval_xor, Proposition.eval_atom_bool, Proposition.eval_bot_bool,
        Matrix.cons_val_zero, Bool.false_eq_true, Bool.xor_false, Bool.false_xor, Bool.xor_self,
        ↓reduceIte] <;> rfl
  have h := tpl_valid (Γ := Γ) (tXorLeaf b₁ b₂) hsz hT A A A A hA hA hA hA
  cases b₁ <;> cases b₂ <;> exact h

private theorem tpl_litIff {V : Type*} {Γ : List (Formula V)} (b : Bool) (A : Formula V)
    {M : ℕ} (hA : A.size ≤ M) :
    DerivableInSizeAndWidth Γ (imp (Formula.signed b A) (Formula.iff A (boolConst b)))
      35000000 (700000 * (M + 1)) := by
  have hsz : (tLitIff b).size ≤ 210 := by
    cases b <;>
      simp only [Proposition.size, Formula.size_iff, size_boolConst, Formula.signed,
        Bool.false_eq_true, ↓reduceIte] <;> omega
  have hT : ∀ a b' c d : Bool, (tLitIff b).eval ![a, b', c, d] = true := fun a _ _ _ => by
    cases b <;> cases a <;>
      simp only [Proposition.eval_imp_bool, Formula.eval_signed, Formula.eval_iff, eval_boolConst,
        Proposition.eval_atom_bool, Matrix.cons_val_zero] <;> rfl
  have h := tpl_valid (Γ := Γ) (tLitIff b) hsz hT A A A A hA hA hA hA
  cases b <;> exact h

private theorem tpl_xorConst {V : Type*} {Γ : List (Formula V)} (b₁ b₂ : Bool) (A B : Formula V)
    {M : ℕ} (hA : A.size ≤ M) (hB : B.size ≤ M) :
    DerivableInSizeAndWidth Γ
      (imp (Formula.iff A (boolConst b₁))
        (imp (Formula.iff B (boolConst b₂)) (Formula.iff (xor A B) (boolConst (b₁ ^^ b₂)))))
      35000000 (700000 * (M + 1)) := by
  have hsz : (tXorConst b₁ b₂).size ≤ 210 := by
    cases b₁ <;> cases b₂ <;>
      simp only [Proposition.size, Formula.size_iff, size_xor, size_boolConst,
        Bool.false_eq_true, Bool.xor_false, Bool.false_xor, Bool.xor_self, ↓reduceIte] <;> omega
  have hT : ∀ a b c d : Bool, (tXorConst b₁ b₂).eval ![a, b, c, d] = true := fun a b _ _ => by
    cases b₁ <;> cases b₂ <;> cases a <;> cases b <;>
      simp only [Proposition.eval_imp_bool, Formula.eval_iff, eval_xor, eval_boolConst,
        Proposition.eval_atom_bool, Matrix.cons_val_zero, Matrix.cons_val_one] <;> rfl
  have h := tpl_valid (Γ := Γ) (tXorConst b₁ b₂) hsz hT A B A A hA hB hA hA
  cases b₁ <;> cases b₂ <;> exact h

/-- Frege schema combining `A ↔ boolConst b₁`, `B ↔ boolConst b₂`, and `(xor A B) ↔ D` into
`D ↔ boolConst (b₁ ^^ b₂)`. -/
theorem tpl_stepConst {V : Type*} {Γ : List (Formula V)} (b₁ b₂ : Bool)
    (A B D : Formula V) {M : ℕ} (hA : A.size ≤ M) (hB : B.size ≤ M) (hD : D.size ≤ M) :
    DerivableInSizeAndWidth Γ
      (imp (Formula.iff A (boolConst b₁))
        (imp (Formula.iff B (boolConst b₂))
          (imp (Formula.iff (xor A B) D) (Formula.iff D (boolConst (b₁ ^^ b₂))))))
      35000000 (700000 * (M + 1)) := by
  have hsz : (tStepConst b₁ b₂).size ≤ 210 := by
    cases b₁ <;> cases b₂ <;>
      simp only [Proposition.size, Formula.size_iff, size_xor, size_boolConst,
        Bool.false_eq_true, Bool.xor_false, Bool.false_xor, Bool.xor_self, ↓reduceIte] <;> omega
  have hT : ∀ a b c d : Bool, (tStepConst b₁ b₂).eval ![a, b, c, d] = true := fun a b c _ => by
    cases b₁ <;> cases b₂ <;> cases a <;> cases b <;> cases c <;>
      simp only [Proposition.eval_imp_bool, Formula.eval_iff, eval_xor, eval_boolConst,
        Proposition.eval_atom_bool, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] <;> rfl
  have h := tpl_valid (Γ := Γ) (tStepConst b₁ b₂) hsz hT A B D A hA hB hD hA
  cases b₁ <;> cases b₂ <;> exact h

/-- Frege schema deriving `⊥` from `A ↔ ⊤` and `A ↔ ⊥`. -/
theorem tpl_contra {V : Type*} {Γ : List (Formula V)} (A : Formula V) {M : ℕ}
    (hA : A.size ≤ M) :
    DerivableInSizeAndWidth Γ (imp (Formula.iff A ⊤) (imp (Formula.iff A ⊥) ⊥))
      35000000 (700000 * (M + 1)) :=
  tpl_valid tContra
    (by simp only [Proposition.size, Formula.size_iff, Top.top, Proposition.verum, Bot.bot]; omega)
    (fun a _ _ _ => by
      simp only [Proposition.eval_imp_bool, Formula.eval_iff, Proposition.eval_atom_bool,
        Top.top, Proposition.verum, Proposition.eval_bot_bool, Matrix.cons_val_zero]
      cases a <;> rfl)
    A A A A hA hA hA hA

end Schemas

/-! ### 2. Balanced masked XOR trees (`maskedXor`) and linear-line homomorphism -/

section MaskedXor

variable {E : Type*}

/-- Balanced binary XOR tree over a fixed edge list `es`, keeping `var e` where `p e = true` and
`⊥` where `p e = false`. -/
def maskedXor (p : E → Bool) (es : List E) : Formula E :=
  match es with
  | [] => ⊥
  | [e] => if p e then var e else ⊥
  | a :: b :: rest =>
    let l := a :: b :: rest
    let mid := l.length / 2
    xor (maskedXor p (l.take mid)) (maskedXor p (l.drop mid))
termination_by es.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

theorem maskedXor_nil (p : E → Bool) : maskedXor p [] = ⊥ := by
  unfold maskedXor
  rfl

theorem maskedXor_singleton (p : E → Bool) (e : E) :
    maskedXor p [e] = if p e then var e else ⊥ := by
  unfold maskedXor
  rfl

theorem maskedXor_cons_cons (p : E → Bool) (a b : E) (rest : List E) :
    let l := a :: b :: rest
    maskedXor p l = xor (maskedXor p (l.take (l.length / 2)))
      (maskedXor p (l.drop (l.length / 2))) := by
  intro l
  conv_lhs => unfold maskedXor

private theorem size_maskedXor_pair (p : E → Bool) (a b : E) :
    (maskedXor p [a, b]).size = 11 := by
  rw [maskedXor_cons_cons, size_xor]
  have hta : ([a, b].take ([a, b].length / 2)) = [a] := by simp
  have hdb : ([a, b].drop ([a, b].length / 2)) = [b] := by simp
  rw [hta, hdb]
  have h1 : (maskedXor p [a]).size = 1 := by rw [maskedXor_singleton]; cases p a <;> rfl
  have h2 : (maskedXor p [b]).size = 1 := by rw [maskedXor_singleton]; cases p b <;> rfl
  rw [h1, h2]

private theorem two_mul_cube_split_le {n : ℕ} (hn : 4 ≤ n) :
    2 * ((n / 2 + 1) ^ 3 + (n - n / 2 + 1) ^ 3) + 1 ≤ (n + 1) ^ 3 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : n / 2 = k := by omega
    have hr : n - n / 2 = k := by omega
    have hk2 : 2 ≤ k := by omega
    have hk_sq : 4 ≤ k ^ 2 := by nlinarith
    have hk3 : 6 * k + 4 ≤ 4 * k ^ 3 := by
      have : k ^ 3 = k * k ^ 2 := by ring
      nlinarith
    rw [hr, hm, hk]
    have e1 : (k + k + 1) ^ 3 = 8 * k ^ 3 + 12 * k ^ 2 + 6 * k + 1 := by ring
    have e2 : 2 * ((k + 1) ^ 3 + (k + 1) ^ 3) + 1 = 4 * k ^ 3 + 12 * k ^ 2 + 12 * k + 5 := by ring
    omega
  · have hm : n / 2 = k := by omega
    have hr : n - n / 2 = k + 1 := by omega
    have hk2 : 2 ≤ k := by omega
    have hk_sq : 4 ≤ k ^ 2 := by nlinarith
    have hk3 : 6 * k + 11 ≤ 4 * k ^ 3 + 6 * k ^ 2 := by
      have : k ^ 3 = k * k ^ 2 := by ring
      nlinarith
    rw [hr, hm, hk]
    have e1 : (2 * k + 1 + 1) ^ 3 = 8 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8 := by ring
    have e2 : 2 * ((k + 1) ^ 3 + (k + 1 + 1) ^ 3) + 1 =
        4 * k ^ 3 + 18 * k ^ 2 + 30 * k + 19 := by ring
    omega

theorem size_maskedXor_le (p : E → Bool) (es : List E) :
    (maskedXor p es).size ≤ 10 * (es.length + 1) ^ 3 := by
  induction hn : es.length using Nat.strong_induction_on generalizing es with
  | ind n ih =>
    match es with
    | [] =>
      subst hn
      simp [maskedXor_nil, Bot.bot, Proposition.size]
    | [e] =>
      subst hn
      cases hp : p e <;> simp [maskedXor_singleton, hp, Bot.bot, Proposition.size]
    | [a, b] =>
      subst hn
      rw [size_maskedXor_pair]
      simp
    | [a, b, c] =>
      subst hn
      rw [maskedXor_cons_cons, size_xor]
      have hta : ([a, b, c].take ([a, b, c].length / 2)) = [a] := by simp
      have hdb : ([a, b, c].drop ([a, b, c].length / 2)) = [b, c] := by simp
      rw [hta, hdb, size_maskedXor_pair]
      have h1 : (maskedXor p [a]).size = 1 := by rw [maskedXor_singleton]; cases p a <;> rfl
      rw [h1]
      simp
    | a :: b :: c :: d :: rest =>
      subst hn
      set l := a :: b :: c :: d :: rest
      set mid := l.length / 2
      have hge4 : 4 ≤ l.length := by simp [l]
      have ihL := ih (l.take mid).length (by simp [mid, l]; omega) (l.take mid) rfl
      have ihR := ih (l.drop mid).length (by simp [mid, l]; omega) (l.drop mid) rfl
      rw [maskedXor_cons_cons, size_xor]
      have hlenL : (l.take mid).length = mid := by simp [mid]; omega
      have hlenR : (l.drop mid).length = l.length - mid := by simp [mid]
      rw [hlenL] at ihL
      rw [hlenR] at ihR
      have hcube := two_mul_cube_split_le hge4
      dsimp only [l, mid] at ihL ihR hcube ⊢
      omega

/-- Number of nodes in a full binary tree with `n` leaves (with `1` for the empty leaf). -/
def treeNodes (n : ℕ) : ℕ := if n = 0 then 1 else 2 * n - 1

theorem treeNodes_le (n : ℕ) : treeNodes n ≤ 2 * n + 1 := by
  unfold treeNodes
  split_ifs <;> omega

private theorem treeNodes_split {L R n : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hsum : L + R = n) :
    treeNodes L + treeNodes R + 1 = treeNodes n := by
  unfold treeNodes
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

private theorem maskedXor_split_facts {l L R : List E} (hl : 2 ≤ l.length)
    (hL : L = l.take (l.length / 2)) (hR : R = l.drop (l.length / 2)) :
    L.length < l.length ∧ R.length < l.length ∧
      treeNodes L.length + treeNodes R.length + 1 = treeNodes l.length ∧
      (∀ p : E → Bool, (maskedXor p L).size ≤ 10 * (l.length + 1) ^ 3) ∧
      (∀ p : E → Bool, (maskedXor p R).size ≤ 10 * (l.length + 1) ^ 3) := by
  subst hL hR
  have h1 : 1 ≤ (l.take (l.length / 2)).length := by simp; omega
  have h2 : 1 ≤ (l.drop (l.length / 2)).length := by simp; omega
  have h3 : (l.take (l.length / 2)).length < l.length := by simp; omega
  have h4 : (l.drop (l.length / 2)).length < l.length := by simp; omega
  have h5 : (l.take (l.length / 2)).length + (l.drop (l.length / 2)).length = l.length := by
    simp; omega
  refine ⟨h3, h4, treeNodes_split h1 h2 h5,
    fun p => (size_maskedXor_le p _).trans
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3)),
    fun p => (size_maskedXor_le p _).trans
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3))⟩

private theorem maskedXor_xor_combine {Γ : List (Formula E)} {l L R : List E}
    (p₁ p₂ : E → Bool) (hL_lt : L.length < l.length) (hR_lt : R.length < l.length)
    (htn : treeNodes L.length + treeNodes R.length + 1 = treeNodes l.length)
    (hsL : ∀ p, (maskedXor p L).size ≤ 10 * (l.length + 1) ^ 3)
    (hsR : ∀ p, (maskedXor p R).size ≤ 10 * (l.length + 1) ^ 3)
    (ihL : DerivableInSizeAndWidth Γ
      (Formula.iff (xor (maskedXor p₁ L) (maskedXor p₂ L))
        (maskedXor (fun e => p₁ e ^^ p₂ e) L))
      (110000000 * treeNodes L.length) (120000000 * (L.length + 1) ^ 3 + 40000000))
    (ihR : DerivableInSizeAndWidth Γ
      (Formula.iff (xor (maskedXor p₁ R) (maskedXor p₂ R))
        (maskedXor (fun e => p₁ e ^^ p₂ e) R))
      (110000000 * treeNodes R.length) (120000000 * (R.length + 1) ^ 3 + 40000000)) :
    DerivableInSizeAndWidth Γ
      (Formula.iff
        (xor (xor (maskedXor p₁ L) (maskedXor p₁ R)) (xor (maskedXor p₂ L) (maskedXor p₂ R)))
        (xor (maskedXor (fun e => p₁ e ^^ p₂ e) L) (maskedXor (fun e => p₁ e ^^ p₂ e) R)))
      (110000000 * treeNodes l.length) (120000000 * (l.length + 1) ^ 3 + 40000000) := by
  set M := 10 * (l.length + 1) ^ 3
  have hL1 : (maskedXor p₁ L).size ≤ M := hsL p₁
  have hR1 : (maskedXor p₁ R).size ≤ M := hsR p₁
  have hL2 : (maskedXor p₂ L).size ≤ M := hsL p₂
  have hR2 : (maskedXor p₂ R).size ≤ M := hsR p₂
  have hL12 : (maskedXor (fun e => p₁ e ^^ p₂ e) L).size ≤ M := hsL _
  have hR12 : (maskedXor (fun e => p₁ e ^^ p₂ e) R).size ≤ M := hsR _
  have hex := tpl_xorExchange (Γ := Γ) (maskedXor p₁ L) (maskedXor p₁ R)
    (maskedXor p₂ L) (maskedXor p₂ R) hL1 hR1 hL2 hR2
  have hcong := ((tpl_xorCongr (Γ := Γ)
    (xor (maskedXor p₁ L) (maskedXor p₂ L)) (maskedXor (fun e => p₁ e ^^ p₂ e) L)
    (xor (maskedXor p₁ R) (maskedXor p₂ R)) (maskedXor (fun e => p₁ e ^^ p₂ e) R)
    (M := 4 * M + 7) (by simp only [size_xor]; omega) (by omega)
    (by simp only [size_xor]; omega) (by omega)).mp ihL).mp ihR
  have htr := ((tpl_iffTrans (Γ := Γ)
    (xor (xor (maskedXor p₁ L) (maskedXor p₁ R)) (xor (maskedXor p₂ L) (maskedXor p₂ R)))
    (xor (xor (maskedXor p₁ L) (maskedXor p₂ L)) (xor (maskedXor p₁ R) (maskedXor p₂ R)))
    (xor (maskedXor (fun e => p₁ e ^^ p₂ e) L) (maskedXor (fun e => p₁ e ^^ p₂ e) R))
    (M := 16 * M + 40) (by simp only [size_xor]; omega)
    (by simp only [size_xor]; omega) (by simp only [size_xor]; omega)).mp hex).mp hcong
  have hcL : (L.length + 1) ^ 3 ≤ (l.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hcR : (R.length + 1) ^ 3 ≤ (l.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  refine htr.mono (by rw [← htn]; omega) ?_
  dsimp only [M]
  refine max_le (max_le (by omega) (by omega))
    (max_le (max_le (by omega) (by omega)) (by omega))

/-- Pointwise XOR of two `maskedXor` trees over `es` reduces to the XOR-masked tree in `O(|es|)`
Frege lines of width `O(|es| ^ 3)`. -/
theorem maskedXor_xor_iff {Γ : List (Formula E)} (p₁ p₂ : E → Bool) (es : List E) :
    DerivableInSizeAndWidth Γ
      (Formula.iff (xor (maskedXor p₁ es) (maskedXor p₂ es))
        (maskedXor (fun e => p₁ e ^^ p₂ e) es))
      (110000000 * treeNodes es.length)
      (120000000 * (es.length + 1) ^ 3 + 40000000) := by
  induction hn : es.length using Nat.strong_induction_on generalizing es with
  | ind n ih =>
    match es with
    | [] =>
      subst hn
      rw [maskedXor_nil, maskedXor_nil, maskedXor_nil]
      have h := tpl_xorLeaf (Γ := Γ) false false (⊥ : Formula E) (M := 1) le_rfl
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at h
      exact h.mono (by simp only [treeNodes, List.length_nil, ↓reduceIte]; omega)
        (by simp only [List.length_nil]; omega)
    | [e] =>
      subst hn
      rw [maskedXor_singleton, maskedXor_singleton, maskedXor_singleton]
      exact (tpl_xorLeaf (Γ := Γ) (p₁ e) (p₂ e) (var e) (M := 1) le_rfl).mono
        (by simp only [treeNodes, List.length_singleton, Nat.one_ne_zero, ↓reduceIte]; omega)
        (by simp only [List.length_singleton]; omega)
    | a :: b :: rest =>
      subst hn
      set l := a :: b :: rest
      set L := l.take (l.length / 2)
      set R := l.drop (l.length / 2)
      obtain ⟨hL_lt, hR_lt, htn, hsL_all, hsR_all⟩ :=
        maskedXor_split_facts (l := l) (L := L) (R := R) (by simp [l]) rfl rfl
      rw [maskedXor_cons_cons p₁, maskedXor_cons_cons p₂,
        maskedXor_cons_cons (fun e => p₁ e ^^ p₂ e)]
      exact maskedXor_xor_combine p₁ p₂ hL_lt hR_lt htn hsL_all hsR_all
        (ih L.length hL_lt L rfl) (ih R.length hR_lt R rfl)

/-! ### 3. Vertex parity extraction from `CNF.parityOnEq` via `deduction` and case splitting -/

/-- Under literal hypotheses `Δ` fixing every `e ∈ B` to `τ e`, `maskedXor (· ∈ B) es` provably
evaluates to `boolConst (parityOn (B ∩ es.toFinset) τ)` in `Γ ++ Δ`. -/
private theorem eval_maskedXor_in_ctx [DecidableEq E] {Γ Δ : List (Formula E)}
    (B : Finset E) (τ : E → Bool)
    (hB : ∀ e ∈ B, Formula.signed (τ e) (var e) ∈ Δ) (es : List E) (hnd : es.Nodup) :
    DerivableInSizeAndWidth (Γ ++ Δ)
      (Formula.iff (maskedXor (fun e => decide (e ∈ B)) es)
        (boolConst (parityOn (B ∩ es.toFinset) τ)))
      (36000000 * treeNodes es.length) (7000000 * (es.length + 1) ^ 3 + 1000000) := by
  induction hn : es.length using Nat.strong_induction_on generalizing es with
  | ind n ih =>
    match es with
    | [] =>
      subst hn
      rw [maskedXor_nil, show B ∩ ([] : List E).toFinset = ∅ by simp, parityOn_empty]
      exact (DerivableInSizeAndWidth.iff_refl ⊥).mono
        (by simp only [treeNodes, List.length_nil, ↓reduceIte]; omega)
        (by simp only [Proposition.size, List.length_nil]; omega)
    | [e] =>
      subst hn
      rw [maskedXor_singleton]
      by_cases he : e ∈ B
      · have hcap : B ∩ ([e] : List E).toFinset = {e} := by ext x; simp [he]
        rw [hcap, parityOn_singleton, decide_eq_true he, ite_eq_left rfl]
        have hhyp := DerivableInSizeAndWidth.hyp (List.mem_append_right Γ (hB e he))
        have hlit := tpl_litIff (Γ := Γ ++ Δ) (τ e) (var e) (M := 1) le_rfl
        have hs : (Formula.signed (τ e) (var e)).size ≤ 3 := Formula.size_signed_le _ _
        exact (hlit.mp hhyp).mono
          (by simp only [treeNodes, List.length_singleton, Nat.one_ne_zero, ↓reduceIte]; omega)
          (by simp only [List.length_singleton]; omega)
      · have hcap : B ∩ ([e] : List E).toFinset = ∅ := by
          ext x
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_inter,
            mem_singleton, notMem_empty, iff_false, not_and]
          intro hx hxe
          subst hxe
          exact he hx
        rw [hcap, parityOn_empty, decide_eq_false he, ite_eq_right (by decide)]
        exact (DerivableInSizeAndWidth.iff_refl ⊥).mono
          (by simp only [treeNodes, List.length_singleton, Nat.one_ne_zero, ↓reduceIte]; omega)
          (by simp only [Proposition.size, List.length_singleton]; omega)
    | a :: b :: rest =>
      subst hn
      set l := a :: b :: rest
      set L := l.take (l.length / 2)
      set R := l.drop (l.length / 2)
      obtain ⟨hL_lt, hR_lt, htn, hsL_all, hsR_all⟩ :=
        maskedXor_split_facts (l := l) (L := L) (R := R) (by simp [l]) rfl rfl
      have hLR : L ++ R = l := List.take_append_drop (l.length / 2) l
      have hnd_app : (L ++ R).Nodup := hLR ▸ hnd
      have hdisj : Disjoint (B ∩ L.toFinset) (B ∩ R.toFinset) :=
        Finset.disjoint_left.2 fun x hxL hxR => by
          simp only [Finset.mem_inter, List.mem_toFinset] at hxL hxR
          exact (List.nodup_append.1 hnd_app).2.2 x hxL.2 x hxR.2 rfl
      have hunion : B ∩ l.toFinset = (B ∩ L.toFinset) ∪ (B ∩ R.toFinset) := by
        rw [← Finset.inter_union_distrib_left, ← List.toFinset_append, hLR]
      rw [hunion, parityOn_union hdisj, maskedXor_cons_cons]
      have ihL := ih L.length hL_lt L (List.nodup_append.1 hnd_app).1 rfl
      have ihR := ih R.length hR_lt R (List.nodup_append.1 hnd_app).2.1 rfl
      have hres := ((tpl_xorConst (Γ := Γ ++ Δ) (parityOn (B ∩ L.toFinset) τ)
        (parityOn (B ∩ R.toFinset) τ) (maskedXor (fun x => decide (x ∈ B)) L)
        (maskedXor (fun x => decide (x ∈ B)) R) (hsL_all _) (hsR_all _)).mp ihL).mp ihR
      have hcL : (L.length + 1) ^ 3 ≤ (l.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hcR : (R.length + 1) ^ 3 ≤ (l.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      exact hres.mono (by rw [← htn]; omega) (max_le (max_le (by omega) (by omega)) (by omega))

/-- The all-false `maskedXor` tree over a nodup edge list is provably equivalent to `⊥`. -/
theorem maskedXor_false_iff_bot {Γ : List (Formula E)} (es : List E)
    (hnd : es.Nodup) :
    DerivableInSizeAndWidth Γ (Formula.iff (maskedXor (fun _ => false) es) ⊥)
      (36000000 * treeNodes es.length) (7000000 * (es.length + 1) ^ 3 + 1000000) := by
  classical
  have h := eval_maskedXor_in_ctx (Γ := Γ) (Δ := []) (∅ : Finset E) (fun _ => false)
    (fun _ hx => (Finset.notMem_empty _ hx).elim) es hnd
  have hmask : (fun e : E => decide (e ∈ (∅ : Finset E))) = fun _ => false :=
    funext fun _ => decide_eq_false (Finset.notMem_empty _)
  simpa only [List.append_nil, hmask, Finset.empty_inter, parityOn_empty, boolConst,
    Bool.false_eq_true, ↓reduceIte] using h

/-- Modus-ponens peeling of `imps Δ₁ φ` when every antecedent of `Δ₁` lies in the context `Δ₂`. -/
private theorem derivable_imps_elim {Γ Δ₁ Δ₂ : List (Formula E)} {φ : Formula E} {n w : ℕ}
    (hsub : Δ₁ ⊆ Δ₂) (h : DerivableInSizeAndWidth (Γ ++ Δ₂) (imps Δ₁ φ) n w) :
    DerivableInSizeAndWidth (Γ ++ Δ₂) φ (n + 2 * Δ₁.length) (max w (proofSize Δ₁)) := by
  induction Δ₁ generalizing n w with
  | nil => exact h.mono (by simp) (by simp)
  | cons a Δ₁ ih =>
    have ha := DerivableInSizeAndWidth.hyp
      (List.mem_append_right Γ (hsub List.mem_cons_self))
    have hstep := h.mp ha
    have hrec := ih (fun x hx => hsub (List.mem_cons_of_mem a hx)) hstep
    refine hrec.mono (by simp only [List.length_cons]; omega) ?_
    simp only [proofSize_cons]
    omega

private theorem proofSize_signed_vars_le (A : List E) (f : E → Bool) :
    proofSize (A.map fun e => Formula.signed (f e) (var e)) ≤ 3 * A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha : (Formula.signed (f a) (var a)).size ≤ 3 := Formula.size_signed_le _ _
    simp only [List.map_cons, proofSize_cons, List.length_cons]
    omega

/-- Eliminate a nodup list of signed variable hypotheses via binary classical case splitting. -/
private theorem caseSplit_elim {Γ : List (Formula E)} (A : List E) (hnd : A.Nodup)
    (φ : Formula E) {L₀ W₀ : ℕ}
    (hleaf : ∀ v : E → Bool,
      DerivableInSizeAndWidth Γ
        (imps (A.map fun e => Formula.signed (v e) (var e)) φ) L₀ W₀) :
    DerivableInSizeAndWidth Γ φ (2 ^ A.length * (L₀ + 35000002))
      (max W₀ (700000 * (φ.size + 4 * A.length + 2))) := by
  classical
  induction A generalizing L₀ W₀ with
  | nil =>
    simpa only [List.map_nil, imps_nil, List.length_nil, pow_zero, one_mul] using
      (hleaf (fun _ => false)).mono (by omega) (le_max_left _ _)
  | cons a A ih =>
    obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.1 hnd
    have hstep (v : E → Bool) :
        DerivableInSizeAndWidth Γ (imps (A.map fun e => Formula.signed (v e) (var e)) φ)
          (2 * L₀ + 35000002) (max W₀ (700000 * (φ.size + 4 * A.length + 2))) := by
      have hbranch (b : Bool) :
          DerivableInSizeAndWidth Γ
            (imp (Formula.signed b (var a))
              (imps (A.map fun e => Formula.signed (v e) (var e)) φ)) L₀ W₀ := by
        let vb : E → Bool := fun x => if x = a then b else v x
        have hmb : A.map (fun e => Formula.signed (vb e) (var e)) =
            A.map (fun e => Formula.signed (v e) (var e)) :=
          List.map_congr_left fun e he => by
            have hne : e ≠ a := fun h => ha_not (h ▸ he)
            simp [vb, hne]
        simpa only [List.map_cons, imps_cons, vb, ↓reduceIte, hmb] using hleaf vb
      set ψ := imps (A.map fun e => Formula.signed (v e) (var e)) φ
      have hψ : ψ.size ≤ φ.size + 4 * A.length + 1 := by
        have hps := proofSize_signed_vars_le A v
        simp only [ψ, Formula.size_imps, List.length_map]
        omega
      have hem := tpl_em (Γ := Γ) (var a) ψ (M := φ.size + 4 * A.length + 1)
        (by simp [Proposition.size]) hψ
      exact ((hem.mp (hbranch true)).mp (hbranch false)).mono (by omega) (by omega)
    refine (ih hnd' hstep).mono ?_ ?_
    · rw [List.length_cons, pow_succ]
      have : 2 ^ A.length * (2 * L₀ + 35000002 + 35000002) ≤
          2 ^ A.length * 2 * (L₀ + 35000002) := by
        have : 2 * L₀ + 35000002 + 35000002 ≤ 2 * (L₀ + 35000002) := by omega
        calc 2 ^ A.length * (2 * L₀ + 35000002 + 35000002)
            ≤ 2 ^ A.length * (2 * (L₀ + 35000002)) := Nat.mul_le_mul_left _ this
          _ = 2 ^ A.length * 2 * (L₀ + 35000002) := by ring
      exact this
    · simp only [List.length_cons]
      omega

/-- Every excluded clause of `CNF.parityOnEq B c` translates via `Clause.toFormula` directly to
`imps (B.toList.map (fun e => Formula.signed (f e) (var e))) ⊥`. -/
private theorem toFormula_exclude_eq_imps [DecidableEq E] (B : Finset E) (f : E → Bool) :
    (Clause.exclude B (fun e => decide (e ∈ B.filter fun x => f x = true))).toFormula =
      imps (B.toList.map fun e => Formula.signed (f e) (var e)) ⊥ := by
  set y : E → Bool := fun e => decide (e ∈ B.filter fun x => f x = true)
  have hnd : (Clause.exclude B y).Nodup := by
    rw [Clause.exclude]
    exact (Finset.nodup_toList B).map fun e₁ e₂ h => by
      simpa using congrArg Prod.fst h
  rw [Clause.toFormula, List.dedup_eq_self.2 hnd, Clause.exclude, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have heB : e ∈ B := Finset.mem_toList.1 he
  have hye : y e = f e := by
    cases hfe : f e <;> simp [y, heB, hfe]
  cases hfe : f e <;> simp [Literal.negFormula, Formula.signed, hye, hfe]

private theorem le_succ_cube (m : ℕ) : m ≤ (m + 1) ^ 3 :=
  calc m ≤ m + 1 := Nat.le_succ m
    _ = (m + 1) * 1 := (mul_one _).symm
    _ ≤ (m + 1) * (m + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m))
    _ = (m + 1) ^ 3 := by ring

/-- One branch of vertex parity extraction: derive `ψ` in `Γ ++ Δ_f` whether `f` matches `c` or is
excluded by a clause of `CNF.parityOnEq B c`. -/
private theorem derives_vertex_parity_leaf [DecidableEq E] [Fintype E]
    {Γ : List (Formula E)} (B : Finset E) (c : Bool)
    (hΓ : ∀ d ∈ CNF.parityOnEq B c, d.toFormula ∈ Γ) (f : E → Bool) :
    let es := (univ : Finset E).toList
    let m := Fintype.card E
    let Δ := B.toList.map fun e => Formula.signed (f e) (var e)
    DerivableInSizeAndWidth (Γ ++ Δ)
      (Formula.iff (maskedXor (fun e => decide (e ∈ B)) es) (boolConst c))
      (36000000 * (2 * m + 1)) (7000000 * (m + 1) ^ 3 + 1000000) := by
  intro es m Δ
  have hd_le_m : #B ≤ m := Finset.card_le_univ B
  have hlen_es : es.length = m := Finset.length_toList univ
  have hfin_es : es.toFinset = univ := by ext x; simp [es]
  by_cases hpar : parityOn B f = c
  · have hB_mem : ∀ e ∈ B, Formula.signed (f e) (var e) ∈ Δ := fun e he =>
      List.mem_map.2 ⟨e, Finset.mem_toList.2 he, rfl⟩
    have hev := eval_maskedXor_in_ctx (Γ := Γ) B f hB_mem es (Finset.nodup_toList univ)
    have hcap : B ∩ es.toFinset = B := by rw [hfin_es, Finset.inter_univ]
    rw [hcap, hpar, hlen_es] at hev
    exact hev.mono (Nat.mul_le_mul_left _ (treeNodes_le m)) le_rfl
  · let A : Finset E := B.filter fun x => f x = true
    have hA_par : parityOn B (fun e => decide (e ∈ A)) ≠ c := by
      have hcongr : parityOn B (fun e => decide (e ∈ A)) = parityOn B f :=
        parityOn_congr fun e he => by cases hfe : f e <;> simp [A, he, hfe]
      rwa [hcongr]
    have hd_mem : Clause.exclude B (fun e => decide (e ∈ A)) ∈ CNF.parityOnEq B c := by
      rw [CNF.parityOnEq]
      exact List.mem_map.2 ⟨A, Finset.mem_toList.2
        (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hA_par⟩), rfl⟩
    have hmem : imps Δ ⊥ ∈ Γ := toFormula_exclude_eq_imps B f ▸ hΓ _ hd_mem
    have hbot := derivable_imps_elim (fun _ h => h)
      (DerivableInSizeAndWidth.hyp (List.mem_append_left Δ hmem))
    set ψ := Formula.iff (maskedXor (fun e => decide (e ∈ B)) es) (boolConst c)
    have hψ_sz : ψ.size ≤ 20 * (m + 1) ^ 3 + 9 := by
      have h1 := size_maskedXor_le (fun e => decide (e ∈ B)) es
      have h2 := size_boolConst_le (V := E) c
      rw [hlen_es] at h1
      simp only [ψ, Formula.size_iff]
      omega
    have hps : proofSize Δ ≤ 3 * #B := by
      simpa only [Finset.length_toList] using proofSize_signed_vars_le B.toList f
    have hΔ_len : Δ.length = #B := by simp [Δ]
    have hres := (DerivableInSizeAndWidth.exFalso (Γ := Γ ++ Δ) ψ).mp hbot
    have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
    have hdm3 : #B ≤ (m + 1) ^ 3 := hd_le_m.trans (le_succ_cube m)
    refine hres.mono (by omega) ?_
    simp only [Formula.size_imps, Bot.bot, Proposition.size]
    omega

/-- From the clauses of `CNF.parityOnEq B c` (contained in `Γ`), derive the balanced parity tree
equivalence `maskedXor (· ∈ B) es ↔ boolConst c` in `O(2 ^ #B * (#B + 1) * (|E| + 1))` Frege
lines of width `O((|E| + 1) ^ 3)`. -/
private theorem derives_vertex_parity [DecidableEq E] [Fintype E]
    {Γ : List (Formula E)} (B : Finset E) (c : Bool)
    (hΓ : ∀ d ∈ CNF.parityOnEq B c, d.toFormula ∈ Γ) :
    let es := (univ : Finset E).toList
    let d := #B
    let m := Fintype.card E
    DerivableInSizeAndWidth Γ
      (Formula.iff (maskedXor (fun e => decide (e ∈ B)) es) (boolConst c))
      (2 ^ d * (400000000 * (d + 1) * (2 * m + 1)))
      (170000000 * (m + 1) ^ 3 + 25000000) := by
  intro es d m
  set ψ := Formula.iff (maskedXor (fun e => decide (e ∈ B)) es) (boolConst c)
  have hd_le_m : d ≤ m := Finset.card_le_univ B
  have hlen_es : es.length = m := Finset.length_toList univ
  have hm3 : m ≤ (m + 1) ^ 3 := le_succ_cube m
  have hleaf (f : E → Bool) :
      DerivableInSizeAndWidth Γ
        (imps (B.toList.map fun e => Formula.signed (f e) (var e)) ψ)
        (360000000 * (d + 1) * (2 * m + 1))
        (170000000 * (m + 1) ^ 3 + 25000000) := by
    have h := (derives_vertex_parity_leaf B c hΓ f).deduction
    have hps : proofSize (B.toList.map fun e => Formula.signed (f e) (var e)) ≤ 3 * d := by
      simpa only [Finset.length_toList] using proofSize_signed_vars_le B.toList f
    refine h.mono ?_ ?_
    · simp only [List.length_map, Finset.length_toList]
      dsimp only [d, m]
      have : 10 * (#B + 1) * (36000000 * (2 * Fintype.card E + 1)) =
          360000000 * (#B + 1) * (2 * Fintype.card E + 1) := by ring
      omega
    · simp only [List.length_map, Finset.length_toList]
      dsimp only [d, m] at hps hd_le_m hm3 ⊢
      omega
  have helim := caseSplit_elim B.toList (Finset.nodup_toList B) ψ hleaf
  have hψ_sz : ψ.size ≤ 20 * (m + 1) ^ 3 + 9 := by
    have h1 := size_maskedXor_le (fun e => decide (e ∈ B)) es
    have h2 := size_boolConst_le (V := E) c
    rw [hlen_es] at h1
    simp only [ψ, Formula.size_iff]
    omega
  refine helim.mono ?_ ?_
  · simp only [Finset.length_toList]
    refine Nat.mul_le_mul_left (2 ^ d) ?_
    have hpos : 1 ≤ (d + 1) * (2 * m + 1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have h1 : 35000002 ≤ 40000000 * ((d + 1) * (2 * m + 1)) :=
      (by omega : 35000002 ≤ 40000000).trans (Nat.le_mul_of_pos_right _ hpos)
    have h2 : 360000000 * (d + 1) * (2 * m + 1) + 40000000 * ((d + 1) * (2 * m + 1)) =
        400000000 * (d + 1) * (2 * m + 1) := by ring
    omega
  · simp only [Finset.length_toList]
    omega

end MaskedXor

/-! ### 4. Handshake summation across vertices and main Tseitin upper bound -/

/-- For every edge `e`, the number of vertices `v` with `e ∈ Multigraph.incidence ends v` is even,
so the XOR over all `v : V` of `decide (e ∈ Multigraph.incidence ends v)` is `false`. -/
private theorem parityOn_univ_mem_incidence {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) (e : E) :
    parityOn (univ : Finset V) (fun v => decide (e ∈ Multigraph.incidence ends v)) = false := by
  have h := Tseitin.parityOn_univ_parityOn_incidence_eq_false (ends := ends)
    (fun e' => decide (e' = e))
  refine (parityOn_congr fun v _ => ?_).trans h
  rw [parityOn_eq_sum]
  by_cases hv : e ∈ Multigraph.incidence ends v
  · rw [Finset.sum_eq_single e]
    · simp only [hv, decide_true]
    · intro e' _ hne
      simp only [hne, decide_false]
      rfl
    · intro hnot
      exact (hnot hv).elim
  · rw [Finset.sum_eq_zero]
    · simp only [hv, decide_false]
      rfl
    · intro e' he'
      have hne : e' ≠ e := fun h => hv (h ▸ he')
      simp only [hne, decide_false]
      rfl

private theorem foldl_xor_eq_parityOn {α : Type*} (s : Finset α) (f : α → Bool) :
    s.toList.foldl (fun acc x => acc ^^ f x) false = parityOn s f := by
  classical
  have haux : ∀ (l : List α) (b : Bool), l.Nodup →
      l.foldl (fun acc x => acc ^^ f x) b = (b ^^ parityOn l.toFinset f) := by
    intro l
    induction l with
    | nil =>
      intro b _
      simp
    | cons a t ih =>
      intro b hnd
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.1 hnd
      rw [List.foldl_cons, ih _ hnd', List.toFinset_cons,
        parityOn_insert (by simpa using ha), Bool.xor_assoc]
  have hfin : s.toList.toFinset = s := by ext x; simp
  simpa [hfin] using haux s.toList false (Finset.nodup_toList s)

/-- Folding vertex parity equations over any prefix `vs` of vertices. -/
private theorem fold_vertex_parities {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) (χ : V → Bool) {k : ℕ}
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ k) (vs : List V) :
    let Γ := (CNF.tseitinFormula ends χ).map Clause.toFormula
    let es := (univ : Finset E).toList
    let m := Fintype.card E
    let prefMask (e : E) : Bool :=
      vs.foldl (fun acc v => acc ^^ decide (e ∈ Multigraph.incidence ends v)) false
    let prefCharge : Bool := vs.foldl (fun acc v => acc ^^ χ v) false
    let lv := 2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) + 150000000 * (2 * m + 1)
    DerivableInSizeAndWidth Γ (Formula.iff (maskedXor prefMask es) (boolConst prefCharge))
      (36000000 * (2 * m + 1) + vs.length * lv) (170000000 * (m + 1) ^ 3 + 40000000) := by
  intro Γ es m prefMask prefCharge lv
  have hlen_es : es.length = m := Finset.length_toList univ
  have hΓ_v (v : V) : ∀ d ∈ CNF.parityOnEq (Multigraph.incidence ends v) (χ v), d.toFormula ∈ Γ :=
    fun d hd => List.mem_map_of_mem (CNF.mem_tseitinFormula.2 ⟨v, hd⟩)
  induction vs using List.reverseRecOn with
  | nil =>
    have h0 := maskedXor_false_iff_bot (Γ := Γ) es (Finset.nodup_toList univ)
    rw [hlen_es] at h0
    simpa only [prefMask, prefCharge, List.foldl_nil, List.length_nil, zero_mul, add_zero,
      boolConst, Bool.false_eq_true, ↓reduceIte] using
      h0.mono (Nat.mul_le_mul_left _ (treeNodes_le m)) (by dsimp only [m]; omega)
  | append_singleton vs v ih =>
    have hv_deg : #(Multigraph.incidence ends v) ≤ k := hdeg v
    have hvert := derives_vertex_parity (Multigraph.incidence ends v) (χ v) (hΓ_v v)
    let p_vs : E → Bool :=
      fun e => vs.foldl (fun acc u => acc ^^ decide (e ∈ Multigraph.incidence ends u)) false
    let p_v : E → Bool := fun e => decide (e ∈ Multigraph.incidence ends v)
    let p_next : E → Bool :=
      fun e => (vs ++ [v]).foldl
        (fun acc u => acc ^^ decide (e ∈ Multigraph.incidence ends u)) false
    have hcomb0 := maskedXor_xor_iff (Γ := Γ) p_vs p_v es
    rw [hlen_es] at hcomb0
    have hcomb := hcomb0.mono (Nat.mul_le_mul_left _ (treeNodes_le m)) le_rfl
    have hmask_eq : (fun e => p_vs e ^^ p_v e) = p_next := funext fun e => by
      simp [p_vs, p_v, p_next]
    rw [hmask_eq] at hcomb
    set M := 10 * (m + 1) ^ 3
    have hsc := tpl_stepConst (Γ := Γ) (vs.foldl (fun acc u => acc ^^ χ u) false) (χ v)
      (maskedXor p_vs es) (maskedXor p_v es) (maskedXor p_next es)
      (by simpa [hlen_es] using size_maskedXor_le p_vs es)
      (by simpa [hlen_es] using size_maskedXor_le p_v es)
      (by simpa [hlen_es] using size_maskedXor_le p_next es)
    have hstep := ((hsc.mp ih).mp hvert).mp hcomb
    have hch_eq : (vs.foldl (fun acc u => acc ^^ χ u) false ^^ χ v) =
        (vs ++ [v]).foldl (fun acc u => acc ^^ χ u) false := by simp
    rw [hch_eq] at hstep
    refine hstep.mono ?_
      (max_le (max_le (max_le (by omega) le_rfl) (by dsimp only [m]; omega)) (by omega))
    have hpow : 2 ^ #(Multigraph.incidence ends v) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hv_deg
    have hvl : 2 ^ #(Multigraph.incidence ends v) *
        (400000000 * (#(Multigraph.incidence ends v) + 1) * (2 * m + 1)) ≤
        2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) :=
      Nat.mul_le_mul hpow (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    have h35 : 35000003 ≤ 40000000 * (2 * m + 1) := by omega
    rw [List.length_append, List.length_singleton, Nat.add_mul vs.length 1 lv, one_mul]
    calc 35000000 + (36000000 * (2 * m + 1) + vs.length * lv) + 1 +
            2 ^ #(Multigraph.incidence ends v) *
              (400000000 * (#(Multigraph.incidence ends v) + 1) * (2 * m + 1)) + 1 +
            110000000 * (2 * m + 1) + 1
        = 36000000 * (2 * m + 1) + vs.length * lv +
            (2 ^ #(Multigraph.incidence ends v) *
              (400000000 * (#(Multigraph.incidence ends v) + 1) * (2 * m + 1)) +
              (110000000 * (2 * m + 1) + 35000003)) := by ring
      _ ≤ 36000000 * (2 * m + 1) + vs.length * lv +
            (2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) +
              (110000000 * (2 * m + 1) + 40000000 * (2 * m + 1))) :=
          Nat.add_le_add_left (Nat.add_le_add hvl (Nat.add_le_add_left h35 _)) _
      _ = 36000000 * (2 * m + 1) + (vs.length * lv + lv) := by dsimp only [lv]; ring

private theorem tseitin_line_bound (n m k : ℕ) :
    35000000 + (36000000 * (2 * m + 1) +
      n * (2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) + 150000000 * (2 * m + 1))) + 1 +
    36000000 * (2 * m + 1) + 1 ≤
      2000000000 * (n + 1) * (2 ^ k * (k + 1) + 1) * (m + 1) := by
  have hrest0 : 35000000 + 36000000 * (2 * m + 1) + 1 + 36000000 * (2 * m + 1) + 1 ≤
      900000000 * 1 * (m + 1) := by omega
  set Kk := 2 ^ k * (k + 1) + 1
  have h2m : 2 * m + 1 ≤ 2 * (m + 1) := by omega
  have hlv : 2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) + 150000000 * (2 * m + 1) ≤
      1100000000 * Kk * (m + 1) := by
    have ha : 2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) ≤ 800000000 * Kk * (m + 1) := by
      calc 2 ^ k * (400000000 * (k + 1) * (2 * m + 1))
          ≤ 2 ^ k * (400000000 * (k + 1) * (2 * (m + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2m)
        _ = 800000000 * (2 ^ k * (k + 1)) * (m + 1) := by ring
        _ ≤ 800000000 * Kk * (m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hb : 150000000 * (2 * m + 1) ≤ 300000000 * Kk * (m + 1) := by
      calc 150000000 * (2 * m + 1)
          ≤ 150000000 * (2 * (m + 1)) := Nat.mul_le_mul_left _ h2m
        _ = 300000000 * 1 * (m + 1) := by ring
        _ ≤ 300000000 * Kk * (m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos _))
    calc _ ≤ 800000000 * Kk * (m + 1) + 300000000 * Kk * (m + 1) := Nat.add_le_add ha hb
      _ = 1100000000 * Kk * (m + 1) := by ring
  have hnlv : n * (2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) + 150000000 * (2 * m + 1)) ≤
      1100000000 * (n + 1) * Kk * (m + 1) := by
    calc _ ≤ n * (1100000000 * Kk * (m + 1)) := Nat.mul_le_mul_left n hlv
      _ = 1100000000 * n * Kk * (m + 1) := by ring
      _ ≤ 1100000000 * (n + 1) * Kk * (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ n)))
  have hrest : 35000000 + 36000000 * (2 * m + 1) + 1 + 36000000 * (2 * m + 1) + 1 ≤
      900000000 * (n + 1) * Kk * (m + 1) := by
    have hpos : 1 ≤ (n + 1) * Kk := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos _)
    calc _ ≤ 900000000 * 1 * (m + 1) := hrest0
      _ ≤ 900000000 * ((n + 1) * Kk) * (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpos)
      _ = 900000000 * (n + 1) * Kk * (m + 1) := by ring
  calc 35000000 + (36000000 * (2 * m + 1) +
          n * (2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) + 150000000 * (2 * m + 1))) + 1 +
          36000000 * (2 * m + 1) + 1
      = (35000000 + 36000000 * (2 * m + 1) + 1 + 36000000 * (2 * m + 1) + 1) +
          n * (2 ^ k * (400000000 * (k + 1) * (2 * m + 1)) + 150000000 * (2 * m + 1)) := by ring
    _ ≤ 900000000 * (n + 1) * Kk * (m + 1) + 1100000000 * (n + 1) * Kk * (m + 1) :=
        Nat.add_le_add hrest hnlv
    _ = 2000000000 * (n + 1) * Kk * (m + 1) := by ring

/-- **Polynomial-line and polynomial-symbol-size `Frege` refutations of odd-charge Tseitin
formulas** [Urquhart][Urquhart1987] [Cook and Reckhow][CookReckhow1979]: there is a universal
constant `C` (independent of `V`, `E`, `ends`, `χ`, and `k`) such that whenever every vertex of
`ends : E → Sym2 V` has at most `k` non-loop incident edges and the total charge `parityOn univ χ`
is odd, `(CNF.tseitinFormula ends χ).map Clause.toFormula` has a `Frege` refutation `L` with
`L.length ≤ C * (|V| + 1) * (2 ^ k * (k + 1) + 1) * (|E| + 1)` and
`proofSize L ≤ C * (|V| + 1) * (2 ^ k * (k + 1) + 1) * (|E| + 1) ^ 4`. -/
theorem exists_isProof_bot_tseitinFormula :
    ∃ C : ℕ, ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V) (χ : V → Bool) {k : ℕ},
      (∀ v, #(Multigraph.incidence ends v) ≤ k) →
      parityOn (univ : Finset V) χ = true →
      ∃ L, IsProof ((CNF.tseitinFormula ends χ).map Clause.toFormula) L ∧
        (⊥ : Formula E) ∈ L ∧
        L.length ≤ C * (Fintype.card V + 1) * (2 ^ k * (k + 1) + 1) * (Fintype.card E + 1) ∧
        proofSize L ≤
          C * (Fintype.card V + 1) * (2 ^ k * (k + 1) + 1) * (Fintype.card E + 1) ^ 4 := by
  refine ⟨2000000000 * 250000000, fun {V E} _ _ _ _ ends χ {k} hdeg hχ => ?_⟩
  set Γ := (CNF.tseitinFormula ends χ).map Clause.toFormula
  set es := (univ : Finset E).toList
  set m := Fintype.card E
  set n := Fintype.card V
  have hlen_es : es.length = m := Finset.length_toList univ
  have hfold := fold_vertex_parities ends χ hdeg (univ : Finset V).toList
  have hmask_false :
      (fun e => (univ : Finset V).toList.foldl
        (fun acc v => acc ^^ decide (e ∈ Multigraph.incidence ends v)) false) = fun _ => false :=
    funext fun e => by rw [foldl_xor_eq_parityOn, parityOn_univ_mem_incidence]
  have hcharge_true : (univ : Finset V).toList.foldl (fun acc v => acc ^^ χ v) false = true := by
    rw [foldl_xor_eq_parityOn, hχ]
  rw [hmask_false, hcharge_true, Finset.length_toList, Finset.card_univ] at hfold
  have hbot_eq0 := maskedXor_false_iff_bot (Γ := Γ) es (Finset.nodup_toList univ)
  rw [hlen_es] at hbot_eq0
  have hbot_eq := hbot_eq0.mono (Nat.mul_le_mul_left _ (treeNodes_le m)) le_rfl
  have hcontra := tpl_contra (Γ := Γ) (maskedXor (fun _ => false) es)
    (M := 10 * (m + 1) ^ 3) (by simpa [hlen_es] using size_maskedXor_le _ es)
  have hbot := (hcontra.mp hfold).mp hbot_eq
  have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
  have hwidth_bound :
      max (max (700000 * (10 * (m + 1) ^ 3 + 1)) (170000000 * (m + 1) ^ 3 + 40000000))
        (7000000 * (m + 1) ^ 3 + 1000000) ≤ 250000000 * (m + 1) ^ 3 :=
    max_le (max_le (by omega) (by omega)) (by omega)
  obtain ⟨L, hL, hmem, hlen, hps⟩ :=
    (hbot.mono (tseitin_line_bound n m k) hwidth_bound).exists_proofSize_le
  refine ⟨L, hL, hmem, ?_, ?_⟩
  · exact hlen.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))))
  · exact hps.trans_eq (by ring)

end Frege

namespace EF

/-- **Polynomial-symbol-size `EF` refutations of odd-charge Tseitin formulas**: immediate
corollary of `Frege.exists_isProof_bot_tseitinFormula` via `Frege.IsProof.toEF`. -/
theorem refutableInSize_tseitinFormula :
    ∃ C : ℕ, ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V) (χ : V → Bool) {k : ℕ},
      (∀ v, #(Multigraph.incidence ends v) ≤ k) →
      parityOn (univ : Finset V) χ = true →
      EF.RefutableInSize ((CNF.tseitinFormula ends χ).map Clause.toFormula)
        (C * (Fintype.card V + 1) * (2 ^ k * (k + 1) + 1) * (Fintype.card E + 1) ^ 4) := by
  obtain ⟨C, hC⟩ := Frege.exists_isProof_bot_tseitinFormula
  refine ⟨C, fun {V E} _ _ _ _ ends χ {k} hdeg hχ => ?_⟩
  obtain ⟨L, hL, hbot, -, hsym⟩ := hC ends χ hdeg hχ
  exact ⟨L, hL.toEF ⊥, hbot, hsym⟩

end EF

/-! ### 5. Unconditional exponential separation of `Frege` (and `EF`) from `Resolution` -/

namespace CNF

/-- **Unconditional exponential separation of `Frege` (and `EF`) over `Resolution`**
[Urquhart][Urquhart1987] [Ben-Sasson and Wigderson][BenSassonWigderson2001] [Jukna][Jukna2012]:
there exist constants `C_line, C_sym` such that for every `n ≥ 4392000`, there exist `m ≤ 120 * n`
and an unsatisfiable CNF `φ : CNF (Fin m)` with at most `2 ^ 120 * n` clauses of width at most
`120` that simultaneously admits:
1. a `Frege` refutation `L` with `L.length ≤ C_line * n ^ 2` lines and
   `Frege.proofSize L ≤ C_sym * n ^ 5` total symbols (and hence
   `EF.RefutableInSize _ (C_sym * n ^ 5)`),
2. while every `Resolution` refutation of `φ` requires at least `exp (n / (960 * 36000 ^ 2))`
   lines. -/
theorem exists_expander_tseitin_frege_poly_and_resolution_exp :
    ∃ C_line C_sym : ℕ, ∀ n ≥ 4392000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      (∃ L, Frege.IsProof (φ.map Clause.toFormula) L ∧ (⊥ : Frege.Formula (Fin m)) ∈ L ∧
        L.length ≤ C_line * n ^ 2 ∧ Frege.proofSize L ≤ C_sym * n ^ 5) ∧
      EF.RefutableInSize (φ.map Clause.toFormula) (C_sym * n ^ 5) ∧
      (∀ s, φ.RefutableInSize s → Real.exp ((n : ℝ) / (960 * 36000 ^ 2)) ≤ s) := by
  obtain ⟨C, hC⟩ := Frege.exists_isProof_bot_tseitinFormula
  refine ⟨C * 2 * (2 ^ 120 * 121 + 1) * 121,
    C * 2 * (2 ^ 120 * 121 + 1) * 121 ^ 4, fun n hn => ?_⟩
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hχ : parityOn (univ : Finset (Fin n)) χ = true := by
    by_contra hne
    exact hunsat ((satisfiable_tseitinFormula_iff hG).2 (Bool.eq_false_iff.2 hne))
  obtain ⟨L, hL, hbot, hLl, hLs⟩ := hC ends χ hdeg hχ
  simp only [Fintype.card_fin] at hLl hLs
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hm1 : m + 1 ≤ 121 * n := by omega
  have hLl' : L.length ≤ C * 2 * (2 ^ 120 * 121 + 1) * 121 * n ^ 2 := by
    calc L.length ≤ C * (n + 1) * (2 ^ 120 * (120 + 1) + 1) * (m + 1) := hLl
      _ ≤ C * (2 * n) * (2 ^ 120 * 121 + 1) * (121 * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hn1)) hm1
      _ = C * 2 * (2 ^ 120 * 121 + 1) * 121 * n ^ 2 := by ring
  have hLs' : Frege.proofSize L ≤ C * 2 * (2 ^ 120 * 121 + 1) * 121 ^ 4 * n ^ 5 := by
    calc Frege.proofSize L ≤ C * (n + 1) * (2 ^ 120 * (120 + 1) + 1) * (m + 1) ^ 4 := hLs
      _ ≤ C * (2 * n) * (2 ^ 120 * 121 + 1) * (121 * n) ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hn1))
            (Nat.pow_le_pow_left hm1 4)
      _ = C * 2 * (2 ^ 120 * 121 + 1) * 121 ^ 4 * n ^ 5 := by ring
  exact ⟨m, hm, tseitinFormula ends χ, hlen, hw, hunsat, ⟨L, hL, hbot, hLl', hLs'⟩,
    ⟨L, hL.toEF ⊥, hbot, hLs'⟩, fun _ hs =>
      Tseitin.exp_div_le_of_refutableInSize hn hm hG hdeg he hs⟩

end CNF

end Cslib.Logic.PL
