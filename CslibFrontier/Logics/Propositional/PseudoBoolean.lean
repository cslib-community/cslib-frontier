/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Tactic.Ring

/-!
# Pseudo-Boolean constraints

A *pseudo-Boolean constraint* `∑ᵢ aᵢ ℓᵢ ≥ d` has natural coefficients `aᵢ` on literals `ℓᵢ` and a
natural degree `d`; a literal counts `1` when true and `0` when false
(`Cslib.Logic.PL.PBConstr`). This is the normalized form in which the VeriPB proof checker
[Bogaerts, Gocht, McCreesh and Nordström][BogaertsGochtMcCreeshNordstrom2023] stores constraints.
The definitions here are computable and written with structural recursion on lists, so that the
kernel can evaluate them.

A constraint is *normalized* (`Cslib.Logic.PL.PBConstr.normalize`) through its linear form: the
literal `¬x` is `1 - x`, so the constraint is `∑ᵥ cᵥ xᵥ ≥ D` with integer `cᵥ` and `D`
(`Cslib.Logic.PL.PBConstr.toLinear`); terms on the same variable are merged and terms with
coefficient `0` dropped, and the result is turned back into literals with positive coefficients,
the degree rising by the coefficients of the negative literals and clamped at `0`. Normalization
changes no satisfying assignment (`Cslib.Logic.PL.PBConstr.holds_normalize`) and introduces no
variable (`Cslib.Logic.PL.PBConstr.mem_vars_of_mem_vars_normalize`).

The rules of the cutting-planes fragment of VeriPB [Gocht and Nordström][GochtNordstrom2021] are
sound (`Cslib.Logic.PL.PBConstr.Holds.add`, …): addition, multiplication by a natural, division by
a positive natural with every coefficient and the degree rounded up, saturation of every
coefficient at the degree, weakening (dropping a variable and lowering the degree by its
coefficients), and the literal axioms `ℓ ≥ 0`. The negation of `∑ aᵢ ℓᵢ ≥ d` is
`∑ aᵢ ¬ℓᵢ ≥ ∑ aᵢ - d + 1` (`Cslib.Logic.PL.PBConstr.holds_negate`).

## Main definitions

* `Cslib.Logic.PL.PBConstr`, `Cslib.Logic.PL.PBConstr.Holds`: constraints and their satisfaction.
* `Cslib.Logic.PL.PBConstr.normalize`: the normal form.
* `Cslib.Logic.PL.PBConstr.vars`: the variables of the terms of a constraint.
* `Cslib.Logic.PL.PBConstr.add`, `Cslib.Logic.PL.PBConstr.mul`, `Cslib.Logic.PL.PBConstr.div`,
  `Cslib.Logic.PL.PBConstr.saturate`, `Cslib.Logic.PL.PBConstr.weaken`,
  `Cslib.Logic.PL.PBConstr.litAxiom`, `Cslib.Logic.PL.PBConstr.negate`: the rules.
* `Cslib.Logic.PL.PBConstr.IsContradiction`: a constraint whose coefficients sum to less than its
  degree, which no assignment satisfies.
* `Cslib.Logic.PL.Clause.toPB`: a clause as the constraint `∑ ℓ ≥ 1` over its distinct literals.
* `Cslib.Logic.PL.PBConstr.toLinearImpl`, `Cslib.Logic.PL.PBConstr.normalizeImpl`,
  `Cslib.Logic.PL.PBConstr.addImpl`, `Cslib.Logic.PL.PBConstr.mulImpl`,
  `Cslib.Logic.PL.PBConstr.divImpl`, `Cslib.Logic.PL.PBConstr.saturateImpl`,
  `Cslib.Logic.PL.PBConstr.weakenImpl`, `Cslib.Logic.PL.PBConstr.negateImpl`: compiled linear-time
  backends for normalization and the cutting-planes rules.

## Main results

* `Cslib.Logic.PL.PBConstr.holds_normalize`, `Cslib.Logic.PL.PBConstr.holds_negate`,
  `Cslib.Logic.PL.PBConstr.Holds.add`, `Cslib.Logic.PL.PBConstr.Holds.mul`,
  `Cslib.Logic.PL.PBConstr.Holds.div`, `Cslib.Logic.PL.PBConstr.Holds.saturate`,
  `Cslib.Logic.PL.PBConstr.Holds.weaken`: soundness of normalization, negation, and the
  cutting-planes rules.
* `Cslib.Logic.PL.PBConstr.toLinear_of_nodup`, `Cslib.Logic.PL.PBConstr.nodup_termVar_normalize`,
  `Cslib.Logic.PL.PBConstr.pos_of_mem_normalize`, `Cslib.Logic.PL.PBConstr.normalize_of_nodup`:
  normal-form invariants and normalization of constraints on distinct variables.
* `Cslib.Logic.PL.PBConstr.toLinear_eq_toLinearImpl`,
  `Cslib.Logic.PL.PBConstr.normalize_eq_normalizeImpl`,
  `Cslib.Logic.PL.PBConstr.add_eq_addImpl`, `Cslib.Logic.PL.PBConstr.mul_eq_mulImpl`,
  `Cslib.Logic.PL.PBConstr.div_eq_divImpl`, `Cslib.Logic.PL.PBConstr.saturate_eq_saturateImpl`,
  `Cslib.Logic.PL.PBConstr.weaken_eq_weakenImpl`, `Cslib.Logic.PL.PBConstr.negate_eq_negateImpl`:
  unconditional `@[csimp]` equivalences for compiled linear-time execution.

## References

* [B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, *Certified Dominance and Symmetry Breaking for
  Combinatorial Optimisation*][BogaertsGochtMcCreeshNordstrom2023]
* [S. Gocht, J. Nordström, *Certifying Parity Reasoning Efficiently Using Pseudo-Boolean
  Proofs*][GochtNordstrom2021]
-/

@[expose] public section

namespace Cslib.Logic.PL

/-- A **pseudo-Boolean constraint** `∑ᵢ aᵢ ℓᵢ ≥ d` over the variables `ℕ`: a list of terms, each a
natural coefficient and a literal, and a natural degree. -/
structure PBConstr where
  /-- The terms `aᵢ ℓᵢ`. -/
  terms : List (ℕ × Literal ℕ)
  /-- The degree `d`. -/
  degree : ℕ
  deriving DecidableEq, Repr

namespace PBConstr

/-! ### Semantics -/

/-- The variable of a term. -/
def termVar : ℕ × Literal ℕ → ℕ
  | (_, v, _) => v

/-- The sign of the literal of a term: `true` for `x`, `false` for `¬x`. -/
def termPos : ℕ × Literal ℕ → Bool
  | (_, _, b) => b

@[simp] theorem termVar_mk (a v : ℕ) (b : Bool) : termVar (a, v, b) = v := rfl

@[simp] theorem termPos_mk (a v : ℕ) (b : Bool) : termPos (a, v, b) = b := rfl

/-- The value of a term: its coefficient if its literal is true, and `0` otherwise. -/
def termVal (σ : ℕ → Bool) (t : ℕ × Literal ℕ) : ℕ := t.1 * (Literal.eval σ t.2).toNat

/-- The value `∑ᵢ aᵢ ℓᵢ` of a list of terms. -/
def lhs (σ : ℕ → Bool) (ts : List (ℕ × Literal ℕ)) : ℕ := (ts.map (termVal σ)).sum

/-- `σ` satisfies the constraint. -/
def Holds (σ : ℕ → Bool) (c : PBConstr) : Prop := c.degree ≤ lhs σ c.terms

instance (σ : ℕ → Bool) (c : PBConstr) : Decidable (c.Holds σ) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The sum of the coefficients. -/
def coeffSum (ts : List (ℕ × Literal ℕ)) : ℕ := (ts.map (·.1)).sum

@[simp] theorem lhs_nil (σ : ℕ → Bool) : lhs σ [] = 0 := rfl

@[simp] theorem lhs_cons (σ : ℕ → Bool) (t : ℕ × Literal ℕ) (ts : List (ℕ × Literal ℕ)) :
    lhs σ (t :: ts) = termVal σ t + lhs σ ts := by simp [lhs]

@[simp] theorem lhs_append (σ : ℕ → Bool) (ts us : List (ℕ × Literal ℕ)) :
    lhs σ (ts ++ us) = lhs σ ts + lhs σ us := by simp [lhs]

@[simp] theorem coeffSum_nil : coeffSum [] = 0 := rfl

@[simp] theorem coeffSum_cons (t : ℕ × Literal ℕ) (ts : List (ℕ × Literal ℕ)) :
    coeffSum (t :: ts) = t.1 + coeffSum ts := by simp [coeffSum]

theorem termVal_le (σ : ℕ → Bool) (t : ℕ × Literal ℕ) : termVal σ t ≤ t.1 := by
  cases h : Literal.eval σ t.2 <;> simp [termVal, h]

theorem lhs_le_coeffSum (σ : ℕ → Bool) (ts : List (ℕ × Literal ℕ)) : lhs σ ts ≤ coeffSum ts := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t _ ih => exact Nat.add_le_add (termVal_le σ t) ih

/-- A constraint holds at `σ` exactly when it holds at an assignment agreeing with `σ` on the
variables of its terms. -/
theorem holds_congr {σ τ : ℕ → Bool} {c : PBConstr}
    (h : ∀ t ∈ c.terms, σ (termVar t) = τ (termVar t)) : c.Holds σ ↔ c.Holds τ := by
  suffices lhs σ c.terms = lhs τ c.terms by simp only [Holds, this]
  exact congrArg List.sum <| List.map_congr_left fun ⟨a, v, b⟩ ht =>
    congrArg (fun x => a * (x == b).toNat) (h _ ht)

/-- A term and the term of the negated literal sum to the coefficient. -/
theorem termVal_add_negate (σ : ℕ → Bool) (a : ℕ) (l : Literal ℕ) :
    termVal σ (a, l) + termVal σ (a, Std.Internal.Sat.Literal.negate l) = a := by
  cases l with | mk v b =>
    cases b <;> cases h : σ v <;> simp [termVal, Literal.eval, Std.Internal.Sat.Literal.negate, h]

/-! ### The linear form -/

/-- The signed coefficient of a term on its variable: `a` for `x`, `-a` for `¬x`. -/
def termCoeff (t : ℕ × Literal ℕ) : ℤ := if termPos t then t.1 else -t.1

/-- The coefficients of the negative literals, whose `1`s move to the right-hand side. -/
def negSum (ts : List (ℕ × Literal ℕ)) : ℕ := (ts.map fun t => if termPos t then 0 else t.1).sum

/-- Add `a` to the coefficient of `v` in a list of variables and integer coefficients. -/
def insertCoeff (v : ℕ) (a : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => [(v, a)]
  | (u, b) :: L => if u = v then (u, b + a) :: L else (u, b) :: insertCoeff v a L

/-- The linear form `∑ᵥ cᵥ xᵥ` of a list of terms, one entry per variable. -/
def toLinear (ts : List (ℕ × Literal ℕ)) : List (ℕ × ℤ) :=
  ts.foldr (fun t L => insertCoeff (termVar t) (termCoeff t) L) []

/-- The value `∑ᵥ cᵥ xᵥ` of a linear form. -/
def linVal (σ : ℕ → Bool) (L : List (ℕ × ℤ)) : ℤ := (L.map fun e => e.2 * ((σ e.1).toNat : ℤ)).sum

/-- The sum of the magnitudes of the negative coefficients of a linear form. -/
def negMass (L : List (ℕ × ℤ)) : ℕ := (L.map fun e => (-e.2).toNat).sum

@[simp] theorem linVal_nil (σ : ℕ → Bool) : linVal σ [] = 0 := rfl

@[simp] theorem linVal_cons (σ : ℕ → Bool) (e : ℕ × ℤ) (L : List (ℕ × ℤ)) :
    linVal σ (e :: L) = e.2 * ((σ e.1).toNat : ℤ) + linVal σ L := by simp [linVal]

/-- Negating every coefficient negates the value. -/
theorem linVal_map_neg (σ : ℕ → Bool) (L : List (ℕ × ℤ)) :
    linVal σ (L.map fun e => (e.1, -e.2)) = -linVal σ L := by
  induction L with
  | nil => simp
  | cons e L ih => rw [List.map_cons, linVal_cons, linVal_cons, ih, neg_add, neg_mul]

/-- A linear form has the same value at assignments agreeing on its variables. -/
theorem linVal_congr {σ τ : ℕ → Bool} {L : List (ℕ × ℤ)} (h : ∀ e ∈ L, σ e.1 = τ e.1) :
    linVal σ L = linVal τ L := match L with
  | [] => rfl
  | e :: _ => by
    simp only [linVal_cons, h e List.mem_cons_self,
      linVal_congr fun e he => h e (List.mem_cons_of_mem _ he)]

theorem linVal_insertCoeff (σ : ℕ → Bool) (v : ℕ) (a : ℤ) (L : List (ℕ × ℤ)) :
    linVal σ (insertCoeff v a L) = a * ((σ v).toNat : ℤ) + linVal σ L := by
  fun_induction insertCoeff v a L <;> simp [*] <;> ring

/-- Adding a coefficient for a variable not in the linear form appends it. -/
theorem insertCoeff_of_not_mem {v : ℕ} {a : ℤ} {L : List (ℕ × ℤ)} (h : v ∉ L.map Prod.fst) :
    insertCoeff v a L = L ++ [(v, a)] := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [insertCoeff, Ne.symm h.1, ih h.2]

theorem mem_map_fst_insertCoeff {x v : ℕ} {a : ℤ} {L : List (ℕ × ℤ)} :
    x ∈ (insertCoeff v a L).map Prod.fst ↔ x = v ∨ x ∈ L.map Prod.fst := by
  fun_induction insertCoeff v a L <;> simp_all [or_left_comm]

theorem nodup_map_fst_insertCoeff {v : ℕ} {a : ℤ} {L : List (ℕ × ℤ)}
    (h : (L.map Prod.fst).Nodup) : ((insertCoeff v a L).map Prod.fst).Nodup := by
  fun_induction insertCoeff v a L <;> simp_all [mem_map_fst_insertCoeff]

/-- The linear form of terms has one entry per variable. -/
theorem nodup_map_fst_toLinear (ts : List (ℕ × Literal ℕ)) :
    ((toLinear ts).map Prod.fst).Nodup := by
  induction ts with
  | nil => simp [toLinear]
  | cons _ _ ih => exact nodup_map_fst_insertCoeff ih

/-- The linear form of terms has no variable other than theirs. -/
theorem fst_mem_of_mem_toLinear {ts : List (ℕ × Literal ℕ)} {e : ℕ × ℤ} (h : e ∈ toLinear ts) :
    e.1 ∈ ts.map termVar := by
  induction ts generalizing e with
  | nil => cases h
  | cons _ _ ih =>
    exact (mem_map_fst_insertCoeff.1 (List.mem_map_of_mem (f := Prod.fst) h)).elim
      (fun h => h ▸ List.mem_cons_self) fun h =>
        let ⟨_, he', heq⟩ := List.mem_map.1 h
        .tail _ (heq ▸ ih he')

/-- The value of a term is its signed coefficient times its variable, plus its coefficient if
its literal is negative. -/
theorem termVal_eq (σ : ℕ → Bool) (t : ℕ × Literal ℕ) :
    (termVal σ t : ℤ) =
      termCoeff t * ((σ (termVar t)).toNat : ℤ) + if termPos t then 0 else (t.1 : ℤ) := by
  obtain ⟨_, v, b⟩ := t
  cases b <;> cases h : σ v <;> simp [termVal, termCoeff, Literal.eval, h]

/-- **The linear form**: `∑ aᵢ ℓᵢ = ∑ᵥ cᵥ xᵥ + ∑_{ℓᵢ negative} aᵢ`. -/
theorem lhs_eq_linVal (σ : ℕ → Bool) (ts : List (ℕ × Literal ℕ)) :
    (lhs σ ts : ℤ) = linVal σ (toLinear ts) + negSum ts := by
  induction ts with
  | nil => simp [toLinear, negSum]
  | cons t _ ih =>
    rw [toLinear, List.foldr_cons, ← toLinear, lhs_cons, Nat.cast_add, linVal_insertCoeff,
      termVal_eq, ih]
    cases h : termPos t <;> simp [negSum, h] <;> ring

theorem neg_negMass_le_linVal (σ : ℕ → Bool) (L : List (ℕ × ℤ)) :
    -(negMass L : ℤ) ≤ linVal σ L := by
  induction L with
  | nil => simp [negMass]
  | cons e _ ih =>
    simp only [negMass, List.map_cons, List.sum_cons, Nat.cast_add, linVal_cons] at ih ⊢
    cases σ e.1 <;> simp <;> omega

/-- The term of a linear-form entry: `c x` for `c > 0`, `|c| ¬x` for `c < 0`, none for `0`. -/
def entryTerm (e : ℕ × ℤ) : Option (ℕ × Literal ℕ) :=
  if 0 < e.2 then some (e.2.toNat, (e.1, true))
  else if e.2 < 0 then some ((-e.2).toNat, (e.1, false)) else none

/-- The constraint `∑ᵥ cᵥ xᵥ ≥ D` of a linear form, with positive coefficients on literals. -/
def fromLinear (L : List (ℕ × ℤ)) (D : ℤ) : PBConstr :=
  ⟨L.filterMap entryTerm, (D + negMass L).toNat⟩

theorem lhs_entryTerm (σ : ℕ → Bool) (e : ℕ × ℤ) :
    (lhs σ (entryTerm e).toList : ℤ) = e.2 * ((σ e.1).toNat : ℤ) + ((-e.2).toNat : ℤ) := by
  obtain ⟨v, c⟩ := e
  unfold entryTerm
  split_ifs <;> cases h : σ v <;> simp [termVal, Literal.eval, h] <;> omega

theorem lhs_fromLinear (σ : ℕ → Bool) (L : List (ℕ × ℤ)) (D : ℤ) :
    (lhs σ (fromLinear L D).terms : ℤ) = linVal σ L + negMass L := by
  induction L with
  | nil => simp [fromLinear, negMass]
  | cons e L ih =>
    simp only [fromLinear, negMass, List.map_cons, List.sum_cons, Nat.cast_add, linVal_cons] at ih ⊢
    rw [show lhs σ (List.filterMap entryTerm (e :: L)) =
        lhs σ (entryTerm e).toList + lhs σ (List.filterMap entryTerm L) by
      cases h : entryTerm e <;> simp [h], Nat.cast_add, lhs_entryTerm, ih]
    ring

theorem holds_fromLinear_iff (σ : ℕ → Bool) (L : List (ℕ × ℤ)) (D : ℤ) :
    (fromLinear L D).Holds σ ↔ D ≤ linVal σ L := by
  have := lhs_fromLinear σ L D
  have := neg_negMass_le_linVal σ L
  simp only [Holds, fromLinear, ← Int.ofNat_le] at *
  omega

/-! ### Normalization -/

/-- **The normal form**: merge the terms on each variable, drop zero coefficients, and move the
constants of negative literals into the degree, clamped at `0`. -/
def normalize (c : PBConstr) : PBConstr :=
  fromLinear (toLinear c.terms) ((c.degree : ℤ) - negSum c.terms)

theorem holds_iff_linVal (σ : ℕ → Bool) (c : PBConstr) :
    c.Holds σ ↔ (c.degree : ℤ) - negSum c.terms ≤ linVal σ (toLinear c.terms) := by
  have := lhs_eq_linVal σ c.terms
  simp only [Holds, ← Int.ofNat_le]
  omega

/-- **Normalization changes no satisfying assignment.** -/
@[simp] theorem holds_normalize (σ : ℕ → Bool) (c : PBConstr) :
    c.normalize.Holds σ ↔ c.Holds σ :=
  (holds_fromLinear_iff σ _ _).trans (holds_iff_linVal σ c).symm

/-- The variables of the terms of a constraint. -/
def vars (c : PBConstr) : List ℕ := c.terms.map termVar

/-- The constraint of a linear form has only variables of the form. -/
theorem mem_vars_fromLinear {L : List (ℕ × ℤ)} {D : ℤ} {x : ℕ} (h : x ∈ (fromLinear L D).vars) :
    x ∈ L.map Prod.fst := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  obtain ⟨e, he, ht⟩ := List.mem_filterMap.1 ht
  refine List.mem_map.2 ⟨e, he, ?_⟩
  unfold entryTerm at ht
  split_ifs at ht <;> cases ht <;> rfl

/-- **Normalization introduces no variable.** -/
theorem mem_vars_of_mem_vars_normalize {c : PBConstr} {x : ℕ} (h : x ∈ c.normalize.vars) :
    x ∈ c.vars := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_vars_fromLinear h)
  exact fst_mem_of_mem_toLinear he

/-! ### The rules -/

/-- **Addition**: the sum of two constraints, normalized. -/
def add (c d : PBConstr) : PBConstr := normalize ⟨c.terms ++ d.terms, c.degree + d.degree⟩

/-- **Multiplication** by a natural `k`, normalized. -/
def mul (k : ℕ) (c : PBConstr) : PBConstr :=
  normalize ⟨c.terms.map fun t => (k * t.1, t.2), k * c.degree⟩

/-- `⌈a / k⌉`, and `0` for `k = 0`. -/
def ceilDiv (a k : ℕ) : ℕ := (a + k - 1) / k

/-- **Division** by `k`: normalize, then round every coefficient and the degree up. -/
def div (k : ℕ) (c : PBConstr) : PBConstr :=
  let n := c.normalize
  normalize ⟨n.terms.map fun t => (ceilDiv t.1 k, t.2), ceilDiv n.degree k⟩

/-- **Saturation**: normalize, then cap every coefficient at the degree. -/
def saturate (c : PBConstr) : PBConstr :=
  let n := c.normalize
  normalize ⟨n.terms.map fun t => (min t.1 n.degree, t.2), n.degree⟩

/-- **Weakening** on the variable `v`: normalize, drop the terms on `v`, and lower the degree by
their coefficients. -/
def weaken (v : ℕ) (c : PBConstr) : PBConstr :=
  let n := c.normalize
  normalize ⟨n.terms.filter (termVar · != v), n.degree - coeffSum (n.terms.filter (termVar · == v))⟩

/-- **The literal axiom** `ℓ ≥ 0`. -/
def litAxiom (l : Literal ℕ) : PBConstr := ⟨[(1, l)], 0⟩

/-- **The negation** of the normal form of `∑ aᵢ ℓᵢ ≥ d`: `∑ aᵢ ¬ℓᵢ ≥ ∑ aᵢ - d + 1`. -/
def negate (c : PBConstr) : PBConstr :=
  let n := c.normalize
  ⟨n.terms.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2), coeffSum n.terms + 1 - n.degree⟩

/-- A constraint whose coefficients sum to less than its degree: no assignment satisfies it. -/
def IsContradiction (c : PBConstr) : Prop := coeffSum c.terms < c.degree

instance (c : PBConstr) : Decidable c.IsContradiction := inferInstanceAs (Decidable (_ < _))

theorem IsContradiction.not_holds {c : PBConstr} (h : c.IsContradiction) (σ : ℕ → Bool) :
    ¬ c.Holds σ :=
  fun hc => Nat.not_lt.2 (hc.trans (lhs_le_coeffSum σ c.terms)) h

/-! ### Soundness of the rules -/

variable {σ : ℕ → Bool} {c d : PBConstr}

theorem lhs_map_mul (σ : ℕ → Bool) (k : ℕ) (ts : List (ℕ × Literal ℕ)) :
    lhs σ (ts.map fun t => (k * t.1, t.2)) = k * lhs σ ts := by
  induction ts <;> simp [termVal, Nat.mul_add, Nat.mul_assoc, *]

theorem Holds.add (hc : c.Holds σ) (hd : d.Holds σ) : (c.add d).Holds σ :=
  (holds_normalize σ _).2 ((Nat.add_le_add hc hd).trans_eq (lhs_append σ c.terms d.terms).symm)

theorem Holds.mul (hc : c.Holds σ) (k : ℕ) : (c.mul k).Holds σ :=
  (holds_normalize σ _).2 ((Nat.mul_le_mul_left k hc).trans_eq (lhs_map_mul σ k c.terms).symm)

theorem le_mul_ceilDiv (a : ℕ) {k : ℕ} (hk : 0 < k) : a ≤ k * ceilDiv a k := by
  have := Nat.div_add_mod (a + k - 1) k
  have := Nat.mod_lt (a + k - 1) hk
  simp only [ceilDiv]
  omega

theorem ceilDiv_le_of_le_mul {a k x : ℕ} (hk : 0 < k) (h : a ≤ k * x) : ceilDiv a k ≤ x := by
  rw [ceilDiv, Nat.div_le_iff_le_mul_add_pred hk]
  omega

theorem lhs_le_mul_lhs_ceilDiv (σ : ℕ → Bool) {k : ℕ} (hk : 0 < k) (ts : List (ℕ × Literal ℕ)) :
    lhs σ ts ≤ k * lhs σ (ts.map fun t => (ceilDiv t.1 k, t.2)) := by
  induction ts with
  | nil => simp
  | cons t _ ih =>
    have := le_mul_ceilDiv t.1 hk
    cases h : Literal.eval σ t.2 <;> simp [termVal, h, Nat.mul_add] <;> omega

theorem Holds.div (hc : c.Holds σ) (k : ℕ) : (c.div k).Holds σ := by
  rw [PBConstr.div, holds_normalize]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Holds, ceilDiv]
  · exact ceilDiv_le_of_le_mul hk
      (((holds_normalize σ c).2 hc).trans (lhs_le_mul_lhs_ceilDiv σ hk _))

theorem Holds.saturate (hc : c.Holds σ) : c.saturate.Holds σ := by
  have hsat (ts : List (ℕ × Literal ℕ)) :
      min (lhs σ ts) c.normalize.degree ≤
        lhs σ (ts.map fun t => (min t.1 c.normalize.degree, t.2)) := by
    induction ts with
    | nil => simp
    | cons t _ ih => cases h : Literal.eval σ t.2 <;> simp [termVal, h] <;> omega
  exact (holds_normalize σ _).2
    ((min_eq_right ((holds_normalize σ c).2 hc)).symm.trans_le (hsat c.normalize.terms))

theorem lhs_le_filter (σ : ℕ → Bool) (v : ℕ) (ts : List (ℕ × Literal ℕ)) :
    lhs σ ts ≤ lhs σ (ts.filter (termVar · != v)) + coeffSum (ts.filter (termVar · == v)) := by
  induction ts with
  | nil => simp
  | cons t _ ih =>
    have := termVal_le σ t
    by_cases h : termVar t = v <;> simp [h] <;> omega

theorem Holds.weaken (hc : c.Holds σ) (v : ℕ) : (c.weaken v).Holds σ :=
  (holds_normalize σ _).2 (Nat.sub_le_of_le_add
    (((holds_normalize σ c).2 hc).trans (lhs_le_filter σ v c.normalize.terms)))

theorem holds_litAxiom (σ : ℕ → Bool) (l : Literal ℕ) : (litAxiom l).Holds σ :=
  Nat.zero_le _

/-- **The negation is exact.** -/
theorem holds_negate (σ : ℕ → Bool) (c : PBConstr) : c.negate.Holds σ ↔ ¬ c.Holds σ := by
  rw [← holds_normalize σ c]
  have hsum (ts : List (ℕ × Literal ℕ)) :
      lhs σ (ts.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2)) + lhs σ ts =
        coeffSum ts := by
    induction ts with
    | nil => rfl
    | cons t _ ih =>
      obtain ⟨a, l⟩ := t
      have := termVal_add_negate σ a l
      simp only [List.map_cons, lhs_cons, coeffSum_cons]
      omega
  have := hsum c.normalize.terms
  simp only [Holds, negate]
  omega

/-! ### Clauses -/

end PBConstr

/-- A clause as the constraint `∑ ℓ ≥ 1` over its distinct literals. -/
def Clause.toPB (c : Clause ℕ) : PBConstr := ⟨c.dedup.map fun l => (1, l), 1⟩

theorem Clause.holds_toPB_iff (σ : ℕ → Bool) (c : Clause ℕ) :
    c.toPB.Holds σ ↔ c.eval σ = true := by
  have hls (ls : List (Literal ℕ)) :
      1 ≤ PBConstr.lhs σ (ls.map fun l => (1, l)) ↔ ∃ l ∈ ls, Literal.eval σ l = true := by
    induction ls with
    | nil => simp
    | cons l _ ih =>
      simp only [List.map_cons, PBConstr.lhs_cons, List.mem_cons, exists_eq_or_imp, ← ih]
      cases h : Literal.eval σ l <;> simp [PBConstr.termVal, h]
  simp [Clause.toPB, PBConstr.Holds, hls, Clause.eval_eq_true_iff, List.mem_dedup]

end Cslib.Logic.PL

end

public section

namespace Cslib.Logic.PL

namespace PBConstr

/-! ### Normal-form invariants -/

/-- The linear form of terms on distinct variables lists them in reverse order. -/
theorem toLinear_of_nodup :
    ∀ {ts : List (ℕ × Literal ℕ)}, (ts.map termVar).Nodup →
      toLinear ts = (ts.map fun t => (termVar t, termCoeff t)).reverse
  | [], _ => rfl
  | t :: ts, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have hnm : termVar t ∉ (toLinear ts).map Prod.fst := fun hm =>
      let ⟨e, he, h'⟩ := List.mem_map.1 hm
      h.1 (h' ▸ fst_mem_of_mem_toLinear he)
    change insertCoeff (termVar t) (termCoeff t) (toLinear ts) = _
    rw [insertCoeff_of_not_mem hnm, toLinear_of_nodup h.2]
    simp

/-- The terms of a linear form over distinct variables are on distinct variables. -/
theorem nodup_termVar_fromLinear {L : List (ℕ × ℤ)} (h : (L.map (·.1)).Nodup) (D : ℤ) :
    ((fromLinear L D).terms.map termVar).Nodup := by
  have hp : (L.filterMap entryTerm).map termVar =
      (L.filter fun e => (entryTerm e).isSome).map Prod.fst := by
    rw [List.map_filterMap, ← List.filterMap_eq_filter, List.map_filterMap]
    exact List.filterMap_congr rfl fun e _ => by
      unfold entryTerm
      split_ifs <;> simp [Option.guard, *]
  exact hp ▸ h.sublist (List.filter_sublist.map Prod.fst)

/-- The variables of a normalized constraint are distinct. -/
theorem nodup_termVar_normalize (c : PBConstr) : (c.normalize.terms.map termVar).Nodup :=
  nodup_termVar_fromLinear (nodup_map_fst_toLinear c.terms) _

/-- The terms produced by `fromLinear` have positive coefficients. -/
theorem pos_of_mem_fromLinear {L : List (ℕ × ℤ)} {D : ℤ}
    {t : ℕ × Literal ℕ} (ht : t ∈ (fromLinear L D).terms) : 0 < t.1 := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 ht
  unfold entryTerm at he
  split_ifs at he <;> cases he <;> omega

/-- The terms of a normalized constraint have positive coefficients. -/
theorem pos_of_mem_normalize {c : PBConstr}
    {t : ℕ × Literal ℕ} (ht : t ∈ c.normalize.terms) : 0 < t.1 :=
  pos_of_mem_fromLinear ht

/-- The negative mass of the reversed signed-coefficient list of `ts` equals `negSum ts`. -/
theorem negMass_map_reverse (ts : List (ℕ × Literal ℕ)) :
    negMass (ts.map fun t => (termVar t, termCoeff t)).reverse = negSum ts := by
  simp only [negMass, negSum, List.map_reverse, List.sum_reverse, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun ⟨a, v, b⟩ _ => by cases b <;> simp [termCoeff])

private theorem normalize_eq_filter_reverse {ts : List (ℕ × Literal ℕ)} (d : ℕ)
    (h : (ts.map termVar).Nodup) :
    normalize ⟨ts, d⟩ = ⟨(ts.filter fun t => decide (0 < t.1)).reverse, d⟩ := by
  have hfm : (ts.map fun t => (termVar t, termCoeff t)).filterMap entryTerm =
      ts.filter fun t => decide (0 < t.1) := by
    rw [List.filterMap_map, ← List.filterMap_eq_filter]
    refine List.filterMap_congr rfl fun ⟨a, v, b⟩ _ => ?_
    cases a with
    | zero => cases b <;> simp [entryTerm, termCoeff, Option.guard]
    | succ a =>
      cases b with
      | true => simp [entryTerm, termCoeff, Option.guard]
      | false =>
        simp only [Function.comp_apply, entryTerm, termCoeff, termVar_mk, termPos_mk,
          Bool.false_eq_true, ↓reduceIte, Option.guard, Nat.succ_pos, decide_true]
        split_ifs <;> first | omega | simp
  simp only [normalize, fromLinear, toLinear_of_nodup h, negMass_map_reverse,
    List.filterMap_reverse, hfm]
  congr 1
  omega

/-- **A constraint on distinct variables with positive coefficients is in normal form** up to the
order of its terms: normalization only reverses them. -/
theorem normalize_of_nodup {c : PBConstr} (h : (c.terms.map termVar).Nodup)
    (hpos : ∀ t ∈ c.terms, 0 < t.1) : c.normalize = ⟨c.terms.reverse, c.degree⟩ := by
  cases c with
  | mk ts d =>
    rw [normalize_eq_filter_reverse d h,
      List.filter_eq_self.2 fun t ht => decide_eq_true (hpos t ht)]

/-! ### Compiled linear-time backends -/

private def accumLin : List (ℕ × Literal ℕ) → Std.HashMap ℕ ℤ → Array ℕ →
    Std.HashMap ℕ ℤ × Array ℕ
  | [], m, ks => (m, ks)
  | t :: ts, m, ks =>
    let v := termVar t
    let c := termCoeff t
    match m[v]? with
    | some old => accumLin ts (m.insert v (old + c)) ks
    | none => accumLin ts (m.insert v c) (ks.push v)

/-- Compiled `O(m)` hash-indexed backend for `Cslib.Logic.PL.PBConstr.toLinear`. -/
def toLinearImpl (ts : List (ℕ × Literal ℕ)) : List (ℕ × ℤ) :=
  let (m, ks) := accumLin ts.reverse (Std.HashMap.emptyWithCapacity ts.length)
    (Array.emptyWithCapacity ts.length)
  ks.foldr (fun v acc => (v, m.getD v 0) :: acc) []

private def revNegSum : List (ℕ × Literal ℕ) → List (ℕ × Literal ℕ) → ℕ →
    List (ℕ × Literal ℕ) × ℕ
  | [], rev, ns => (rev, ns)
  | t :: ts, rev, ns =>
    revNegSum ts (t :: rev) (if termPos t then ns else ns + t.1)

private def emitTerms (m : Std.HashMap ℕ ℤ) (ks : Array ℕ) : List (ℕ × Literal ℕ) × ℕ :=
  ks.foldr (fun v acc =>
    let c := m.getD v 0
    if 0 < c then ((c.toNat, (v, true)) :: acc.1, acc.2)
    else if c < 0 then
      let k := (-c).toNat
      ((k, (v, false)) :: acc.1, k + acc.2)
    else acc) ([], 0)

/-- Compiled `O(m)` hash-indexed backend for `Cslib.Logic.PL.PBConstr.normalize`. -/
def normalizeImpl (c : PBConstr) : PBConstr :=
  let (rev, ns) := revNegSum c.terms [] 0
  let cap := rev.length
  let (m, ks) := accumLin rev (Std.HashMap.emptyWithCapacity cap) (Array.emptyWithCapacity cap)
  let (terms, nm) := emitTerms m ks
  ⟨terms, ((c.degree : ℤ) - ns + nm).toNat⟩

private def mapRev (f : ℕ × Literal ℕ → ℕ × Literal ℕ) :
    List (ℕ × Literal ℕ) → List (ℕ × Literal ℕ) → List (ℕ × Literal ℕ)
  | [], acc => acc
  | t :: ts, acc => mapRev f ts (f t :: acc)

private def weakenScan (v : ℕ) :
    List (ℕ × Literal ℕ) → List (ℕ × Literal ℕ) → ℕ → List (ℕ × Literal ℕ) × ℕ
  | [], acc, dropped => (acc, dropped)
  | t :: ts, acc, dropped =>
    if termVar t == v then weakenScan v ts acc (dropped + t.1)
    else weakenScan v ts (t :: acc) dropped

/-- Compiled `O(m)` backend for `Cslib.Logic.PL.PBConstr.add`. -/
def addImpl (c d : PBConstr) : PBConstr :=
  normalizeImpl ⟨c.terms ++ d.terms, c.degree + d.degree⟩

/-- Compiled `O(m)` backend for `Cslib.Logic.PL.PBConstr.mul`. -/
def mulImpl (k : ℕ) (c : PBConstr) : PBConstr :=
  if k == 0 then ⟨[], 0⟩
  else normalizeImpl ⟨c.terms.map fun t => (k * t.1, t.2), k * c.degree⟩

/-- Compiled `O(m)` backend for `Cslib.Logic.PL.PBConstr.div`, avoiding redundant re-normalization
of already normalized terms. -/
def divImpl (k : ℕ) (c : PBConstr) : PBConstr :=
  if k == 0 then ⟨[], 0⟩
  else
    let n := c.normalizeImpl
    ⟨mapRev (fun t => (ceilDiv t.1 k, t.2)) n.terms [], ceilDiv n.degree k⟩

/-- Compiled `O(m)` backend for `Cslib.Logic.PL.PBConstr.saturate`, avoiding redundant
re-normalization of already normalized terms. -/
def saturateImpl (c : PBConstr) : PBConstr :=
  let n := c.normalizeImpl
  if n.degree == 0 then ⟨[], 0⟩
  else ⟨mapRev (fun t => (min t.1 n.degree, t.2)) n.terms [], n.degree⟩

/-- Compiled `O(m)` backend for `Cslib.Logic.PL.PBConstr.weaken`, avoiding redundant
re-normalization and combining filtering, reversal, and coefficient summation into one pass. -/
def weakenImpl (v : ℕ) (c : PBConstr) : PBConstr :=
  let n := c.normalizeImpl
  let (terms, dropped) := weakenScan v n.terms [] 0
  ⟨terms, n.degree - dropped⟩

/-- Compiled `O(m)` backend for `Cslib.Logic.PL.PBConstr.negate`. -/
def negateImpl (c : PBConstr) : PBConstr :=
  let n := c.normalizeImpl
  ⟨n.terms.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2), coeffSum n.terms + 1 - n.degree⟩

private theorem map_fst_insertCoeff_of_mem {v : ℕ} {a : ℤ} {L : List (ℕ × ℤ)}
    (h : v ∈ L.map Prod.fst) : (insertCoeff v a L).map Prod.fst = L.map Prod.fst := by
  induction L with
  | nil => simp at h
  | cons e L ih =>
    obtain ⟨u, b⟩ := e
    by_cases huv : u = v
    · simp [insertCoeff, huv]
    · simp only [List.map_cons, List.mem_cons] at h
      simp [insertCoeff, huv, ih (h.resolve_left (Ne.symm huv))]

private theorem lookup_insertCoeff (v : ℕ) (a : ℤ) (L : List (ℕ × ℤ)) (w : ℕ) :
    (insertCoeff v a L).lookup w =
      if w = v then some ((L.lookup v).getD 0 + a) else L.lookup w := by
  induction L with
  | nil =>
    by_cases hwv : w = v <;> simp [insertCoeff, hwv, List.lookup_cons, beq_false_of_ne]
  | cons e L ih =>
    obtain ⟨u, b⟩ := e
    by_cases huv : u = v
    · subst huv
      by_cases hwu : w = u <;> simp [insertCoeff, hwu, List.lookup_cons, beq_false_of_ne]
    · by_cases hwu : w = u
      · subst hwu
        simp [insertCoeff, huv]
      · simp [insertCoeff, huv, List.lookup_cons, beq_false_of_ne hwu,
          beq_false_of_ne (Ne.symm huv), ih]

private theorem accumLin_spec :
    ∀ (ts : List (ℕ × Literal ℕ)) (L : List (ℕ × ℤ)) (m : Std.HashMap ℕ ℤ) (ks : Array ℕ),
      ks.toList = L.map Prod.fst →
      (∀ w, m[w]? = L.lookup w) →
      let res := accumLin ts m ks
      let L' := ts.foldl (fun acc t => insertCoeff (termVar t) (termCoeff t) acc) L
      res.2.toList = L'.map Prod.fst ∧ ∀ w, res.1[w]? = L'.lookup w
  | [], L, m, ks, hks, hm => ⟨hks, hm⟩
  | t :: ts, L, m, ks, hks, hm => by
    dsimp only [accumLin, List.foldl_cons]
    set v := termVar t
    set c := termCoeff t
    cases hv : m[v]? with
    | some old =>
      have hlv : L.lookup v = some old := (hm v).symm.trans hv
      have hmem : v ∈ L.map Prod.fst := by
        by_contra hnm
        have hnone : L.lookup v = none := List.lookup_eq_none_iff.2 fun e he =>
          bne_iff_ne.2 fun heq => hnm (List.mem_map.2 ⟨e, he, heq.symm⟩)
        rw [hlv] at hnone
        cases hnone
      refine accumLin_spec ts (insertCoeff v c L) (m.insert v (old + c)) ks
        (hks.trans (map_fst_insertCoeff_of_mem hmem).symm) (fun w => ?_)
      rw [Std.HashMap.getElem?_insert, lookup_insertCoeff, hm w]
      by_cases hvw : v = w
      · subst hvw
        simp [hlv]
      · simp [hvw, Ne.symm hvw]
    | none =>
      have hlv : L.lookup v = none := (hm v).symm.trans hv
      have hnm : v ∉ L.map Prod.fst := fun h => by
        obtain ⟨e, he, hve⟩ := List.mem_map.1 h
        exact absurd hve.symm (bne_iff_ne.1 (List.lookup_eq_none_iff.1 hlv e he))
      refine accumLin_spec ts (insertCoeff v c L) (m.insert v c) (ks.push v) ?_ (fun w => ?_)
      · rw [Array.toList_push, hks, insertCoeff_of_not_mem hnm, List.map_append]
        rfl
      · rw [Std.HashMap.getElem?_insert, lookup_insertCoeff, hm w]
        by_cases hvw : v = w
        · subst hvw
          simp [hlv]
        · simp [hvw, Ne.symm hvw]

private theorem foldr_map_getD_eq {α : Type} (f : ℕ × ℤ → α → α) (init : α)
    (m : Std.HashMap ℕ ℤ) :
    ∀ {L : List (ℕ × ℤ)}, (L.map Prod.fst).Nodup → (∀ w ∈ L, m[w.1]? = some w.2) →
      (L.map Prod.fst).foldr (fun v acc => f (v, m.getD v 0) acc) init = L.foldr f init
  | [], _, _ => rfl
  | (u, b) :: L, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hu : m.getD u 0 = b := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hm (u, b) List.mem_cons_self]
      rfl
    simp only [List.map_cons, List.foldr_cons, hu]
    exact congrArg (f (u, b)) (foldr_map_getD_eq f init m hnd.2
      fun w hw => hm w (List.mem_cons_of_mem _ hw))

private theorem lookup_eq_some_of_nodup :
    ∀ {L : List (ℕ × ℤ)}, (L.map Prod.fst).Nodup → ∀ e ∈ L, L.lookup e.1 = some e.2
  | [], _, _, h => by cases h
  | (u, b) :: L, hnd, e, he => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have hne : e.1 ≠ u := fun h => hnd.1 (h ▸ List.mem_map_of_mem he)
      simp [List.lookup_cons, beq_false_of_ne hne, lookup_eq_some_of_nodup hnd.2 e he]

private theorem foldl_reverse_eq_toLinear (ts : List (ℕ × Literal ℕ)) :
    ts.reverse.foldl (fun acc t => insertCoeff (termVar t) (termCoeff t) acc) [] = toLinear ts := by
  rw [toLinear, List.foldl_reverse]

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.PBConstr.toLinear` and its
`O(m)` compiled backend `Cslib.Logic.PL.PBConstr.toLinearImpl`. -/
@[csimp] theorem toLinear_eq_toLinearImpl : @toLinear = @toLinearImpl := by
  funext ts
  unfold toLinearImpl
  have hspec := accumLin_spec ts.reverse [] (Std.HashMap.emptyWithCapacity ts.length)
    (Array.emptyWithCapacity ts.length) (by simp [Array.emptyWithCapacity]) (fun _ => by simp)
  rw [foldl_reverse_eq_toLinear] at hspec
  dsimp only
  set res := accumLin ts.reverse (Std.HashMap.emptyWithCapacity ts.length)
    (Array.emptyWithCapacity ts.length)
  rw [← Array.foldr_toList, hspec.1,
    foldr_map_getD_eq (fun e acc => e :: acc) [] res.1 (nodup_map_fst_toLinear ts)
      (fun e he => (hspec.2 e.1).trans (lookup_eq_some_of_nodup (nodup_map_fst_toLinear ts) e he))]
  exact List.foldr_cons_nil.symm

private theorem revNegSum_eq (ts rev : List (ℕ × Literal ℕ)) (ns : ℕ) :
    revNegSum ts rev ns = (ts.reverse ++ rev, ns + negSum ts) := by
  induction ts generalizing rev ns with
  | nil => simp [revNegSum, negSum]
  | cons t ts ih =>
    rw [revNegSum, ih]
    cases h : termPos t <;> simp [negSum, h, Nat.add_assoc]

private theorem emitTerms_foldr_eq (L : List (ℕ × ℤ)) :
    L.foldr (fun e acc =>
      if 0 < e.2 then ((e.2.toNat, (e.1, true)) :: acc.1, acc.2)
      else if e.2 < 0 then
        let k := (-e.2).toNat
        ((k, (e.1, false)) :: acc.1, k + acc.2)
      else acc) ([], 0) = (L.filterMap entryTerm, negMass L) := by
  induction L with
  | nil => simp [negMass]
  | cons e L ih =>
    obtain ⟨v, c⟩ := e
    simp only [List.foldr_cons, ih, List.filterMap_cons, entryTerm, negMass, List.map_cons,
      List.sum_cons]
    split_ifs with h1 h2
    · simp only [Prod.mk.injEq, true_and]
      omega
    · simp
    · have hc : c = 0 := by omega
      simp [hc]

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.PBConstr.normalize` and its
`O(m)` compiled backend `Cslib.Logic.PL.PBConstr.normalizeImpl`. -/
@[csimp] theorem normalize_eq_normalizeImpl : @normalize = @normalizeImpl := by
  funext c
  unfold normalizeImpl
  rw [revNegSum_eq]
  simp only [List.append_nil, Nat.zero_add]
  have hspec := accumLin_spec c.terms.reverse []
    (Std.HashMap.emptyWithCapacity c.terms.reverse.length)
    (Array.emptyWithCapacity c.terms.reverse.length) (by simp [Array.emptyWithCapacity])
    (fun _ => by simp)
  rw [foldl_reverse_eq_toLinear] at hspec
  set res := accumLin c.terms.reverse (Std.HashMap.emptyWithCapacity c.terms.reverse.length)
    (Array.emptyWithCapacity c.terms.reverse.length)
  have hemit : emitTerms res.1 res.2 =
      ((toLinear c.terms).filterMap entryTerm, negMass (toLinear c.terms)) := by
    let f : ℕ × ℤ → List (ℕ × Literal ℕ) × ℕ → List (ℕ × Literal ℕ) × ℕ := fun e acc =>
      if 0 < e.2 then ((e.2.toNat, (e.1, true)) :: acc.1, acc.2)
      else if e.2 < 0 then
        let k := (-e.2).toNat
        ((k, (e.1, false)) :: acc.1, k + acc.2)
      else acc
    have hstep : emitTerms res.1 res.2 =
        res.2.toList.foldr (fun v acc => f (v, res.1.getD v 0) acc) ([], 0) := by
      unfold emitTerms
      rw [← Array.foldr_toList]
    rw [hstep, hspec.1,
      foldr_map_getD_eq f ([], 0) res.1 (nodup_map_fst_toLinear c.terms)
        (fun e he => (hspec.2 e.1).trans
          (lookup_eq_some_of_nodup (nodup_map_fst_toLinear c.terms) e he))]
    exact emitTerms_foldr_eq (toLinear c.terms)
  rw [hemit, normalize, fromLinear]

private theorem mapRev_eq (f : ℕ × Literal ℕ → ℕ × Literal ℕ) (ts acc : List (ℕ × Literal ℕ)) :
    mapRev f ts acc = (ts.map f).reverse ++ acc := by
  induction ts generalizing acc with
  | nil => simp [mapRev]
  | cons t ts ih => simp [mapRev, ih]

private theorem weakenScan_eq (v : ℕ) (ts acc : List (ℕ × Literal ℕ)) (dropped : ℕ) :
    weakenScan v ts acc dropped =
      ((ts.filter (termVar · != v)).reverse ++ acc,
        dropped + coeffSum (ts.filter (termVar · == v))) := by
  induction ts generalizing acc dropped with
  | nil => simp [weakenScan]
  | cons t ts ih =>
    rw [weakenScan]
    by_cases h : termVar t = v <;> simp [h, ih, Nat.add_assoc]

private theorem toLinear_zero_coeffs :
    ∀ {ts : List (ℕ × Literal ℕ)}, (∀ t ∈ ts, t.1 = 0) → ∀ e ∈ toLinear ts, e.2 = 0
  | [], _, _, he => by simp [toLinear] at he
  | t :: ts, h0, e, he => by
    have ht : termCoeff t = 0 := by
      have h1 := h0 t List.mem_cons_self
      cases h : termPos t <;> simp [termCoeff, h, h1]
    have ih := toLinear_zero_coeffs (fun s hs => h0 s (List.mem_cons_of_mem _ hs))
    change e ∈ insertCoeff (termVar t) (termCoeff t) (toLinear ts) at he
    rw [ht] at he
    suffices ∀ {L : List (ℕ × ℤ)}, (∀ x ∈ L, x.2 = 0) → ∀ x ∈ insertCoeff (termVar t) 0 L, x.2 = 0
      from this ih e he
    intro L hL
    induction L with
    | nil => simp [insertCoeff]
    | cons x L ihL =>
      intro y hy
      unfold insertCoeff at hy
      split_ifs at hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · simp [hL x List.mem_cons_self]
        · exact hL y (List.mem_cons_of_mem _ hy)
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hL x List.mem_cons_self
        · exact ihL (fun z hz => hL z (List.mem_cons_of_mem _ hz)) y hy

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.PBConstr.add` and its
`O(m)` compiled backend `Cslib.Logic.PL.PBConstr.addImpl`. -/
@[csimp] theorem add_eq_addImpl : @PBConstr.add = @PBConstr.addImpl := by
  funext c d
  simp [add, addImpl, normalize_eq_normalizeImpl]

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.PBConstr.mul` and its
`O(m)` compiled backend `Cslib.Logic.PL.PBConstr.mulImpl`. -/
@[csimp] theorem mul_eq_mulImpl : @mul = @mulImpl := by
  funext k c
  cases k with
  | zero =>
    simp only [mul, mulImpl, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, normalize, fromLinear]
    set ts := c.terms.map fun t => (0, t.2)
    have h0 : ∀ t ∈ ts, t.1 = 0 := fun t ht => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht
      rfl
    have hlin : ∀ e ∈ toLinear ts, e.2 = 0 := toLinear_zero_coeffs h0
    have hns : negSum ts = 0 := by
      simp [negSum, ts, Function.comp_def]
    have hfm : (toLinear ts).filterMap entryTerm = [] :=
      List.filterMap_eq_nil_iff.2 fun e he => by simp [entryTerm, hlin e he]
    have hnm : negMass (toLinear ts) = 0 := by
      let rec go : ∀ L : List (ℕ × ℤ), (∀ e ∈ L, e.2 = 0) → negMass L = 0
        | [], _ => rfl
        | e :: L, h => by
          have ih := go L fun x hx => h x (List.mem_cons_of_mem _ hx)
          simp only [negMass, List.map_cons, List.sum_cons, h e List.mem_cons_self] at ih ⊢
          omega
      exact go (toLinear ts) hlin
    simp [hns, hfm, hnm]
  | succ k =>
    simp [mul, mulImpl, normalize_eq_normalizeImpl]

private theorem normalize_map_coeff_zero {ts : List (ℕ × Literal ℕ)}
    (hnd : (ts.map termVar).Nodup) (f : ℕ → ℕ) (d : ℕ) (hf : ∀ t ∈ ts, f t.1 = 0) :
    normalize ⟨ts.map fun t => (f t.1, t.2), d⟩ = ⟨[], d⟩ := by
  have hnd' : ((ts.map fun t => (f t.1, t.2)).map termVar).Nodup := by
    have hmap : (ts.map fun t => (f t.1, t.2)).map termVar = ts.map termVar := by
      rw [List.map_map]
      rfl
    exact hmap ▸ hnd
  rw [normalize_eq_filter_reverse d hnd']
  have hfilt : ((ts.map fun t => (f t.1, t.2)).filter fun t => decide (0 < t.1)) = [] :=
    List.filter_eq_nil_iff.2 fun t ht => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      simp [hf s hs]
  rw [hfilt]
  rfl

private theorem normalize_map_coeff_pos {ts : List (ℕ × Literal ℕ)}
    (hnd : (ts.map termVar).Nodup) (f : ℕ → ℕ) (d : ℕ) (hf : ∀ t ∈ ts, 0 < f t.1) :
    normalize ⟨ts.map fun t => (f t.1, t.2), d⟩ =
      ⟨mapRev (fun t => (f t.1, t.2)) ts [], d⟩ := by
  have hnd' : ((ts.map fun t => (f t.1, t.2)).map termVar).Nodup := by
    have hmap : (ts.map fun t => (f t.1, t.2)).map termVar = ts.map termVar := by
      rw [List.map_map]
      rfl
    exact hmap ▸ hnd
  have hpos' : ∀ t ∈ ts.map fun t => (f t.1, t.2), 0 < t.1 := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact hf s hs
  rw [normalize_of_nodup hnd' hpos']
  simp [mapRev_eq]

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.PBConstr.div` and its
`O(m)` compiled backend `Cslib.Logic.PL.PBConstr.divImpl`. -/
@[csimp] theorem div_eq_divImpl : @div = @divImpl := by
  funext k c
  simp only [div, divImpl, ← normalize_eq_normalizeImpl]
  cases k with
  | zero =>
    simpa [ceilDiv] using normalize_map_coeff_zero (nodup_termVar_normalize c) (ceilDiv · 0)
      (ceilDiv c.normalize.degree 0) fun _ _ => by simp [ceilDiv]
  | succ k =>
    simpa using normalize_map_coeff_pos (nodup_termVar_normalize c) (ceilDiv · (k + 1))
      (ceilDiv c.normalize.degree (k + 1)) fun s hs => by
        have hspos := pos_of_mem_normalize hs
        have hle := le_mul_ceilDiv s.1 (Nat.succ_pos k)
        exact Nat.pos_of_ne_zero fun h0 => by
          rw [h0, Nat.mul_zero] at hle
          omega

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.PBConstr.saturate` and its
`O(m)` compiled backend `Cslib.Logic.PL.PBConstr.saturateImpl`. -/
@[csimp] theorem saturate_eq_saturateImpl : @saturate = @saturateImpl := by
  funext c
  simp only [saturate, saturateImpl, ← normalize_eq_normalizeImpl]
  cases hd : c.normalize.degree with
  | zero =>
    simpa using normalize_map_coeff_zero (nodup_termVar_normalize c) (min · 0) 0
      fun _ _ => by simp
  | succ d =>
    simpa using normalize_map_coeff_pos (nodup_termVar_normalize c) (min · (d + 1)) (d + 1)
      fun s hs => by
        have := pos_of_mem_normalize hs
        omega

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.PBConstr.weaken` and its
`O(m)` compiled backend `Cslib.Logic.PL.PBConstr.weakenImpl`. -/
@[csimp] theorem weaken_eq_weakenImpl : @weaken = @weakenImpl := by
  funext v c
  have hnd' : ((c.normalize.terms.filter (termVar · != v)).map termVar).Nodup :=
    (nodup_termVar_normalize c).sublist (List.filter_sublist.map termVar)
  have hpos' : ∀ t ∈ c.normalize.terms.filter (termVar · != v), 0 < t.1 := fun _ ht =>
    pos_of_mem_normalize (List.mem_of_mem_filter ht)
  simp only [weaken, weakenImpl, ← normalize_eq_normalizeImpl, weakenScan_eq, List.append_nil,
    Nat.zero_add]
  exact normalize_of_nodup hnd' hpos'

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.PBConstr.negate` and its
`O(m)` compiled backend `Cslib.Logic.PL.PBConstr.negateImpl`. -/
@[csimp] theorem negate_eq_negateImpl : @negate = @negateImpl := by
  funext c
  simp [negate, negateImpl, normalize_eq_normalizeImpl]

end PBConstr

end Cslib.Logic.PL

end
