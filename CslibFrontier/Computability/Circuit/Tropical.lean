/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.NAry

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tropical Polynomials and Tropical Circuits

Formalizes tropical `(max, +)` (and dual `(min, +)`) monomials, formal polynomial expressions
`TropPoly`, semantic monomial-set equivalence `TropPoly.Equiv`, characteristic valuations `charVal`,
equivalence of multilinear tropical polynomials via pointwise real valuations, DAG tropical circuits
`TropCircuit`, variable projection `TropCircuit.mapVars`, and balanced and degree-balanced
rectangle decompositions for multilinear tropical circuits.
-/

public section

namespace Cslib.Circuits.Tropical

section Monomials

variable {Var : Type*}

/-- A tropical monomial over variable type `Var` is a finitely supported exponent map
`Var →₀ ℕ`. -/
abbrev TropMonomial (Var : Type*) := Var →₀ ℕ

/-- The support `sup(m)` of a monomial `m`. -/
@[expose] def monomialSup (m : TropMonomial Var) : Finset Var :=
  m.support

/-- Degree of a monomial `m` (sum of exponents). -/
@[expose] def monomialDeg (m : TropMonomial Var) : ℕ :=
  m.sum fun _ e => e

/-- A monomial is multilinear if every variable occurs with exponent at most `1`. -/
@[expose] def IsMultilinearMonomial (m : TropMonomial Var) : Prop :=
  ∀ x, m x ≤ 1

/-- Characteristic valuation `χ_m` of a monomial `m`: `1` on `sup(m)`, `-1` elsewhere. -/
@[expose] noncomputable def charVal [DecidableEq Var] (m : TropMonomial Var) (x : Var) : ℝ :=
  if x ∈ monomialSup m then 1 else -1

/-- Tropical `(max, +)` evaluation of a monomial `m` at valuation `v : Var → ℝ`. -/
@[expose] noncomputable def evalMonomial (m : TropMonomial Var) (v : Var → ℝ) : ℝ :=
  ∑ x ∈ m.support, (m x : ℝ) * v x

@[simp]
theorem evalMonomial_zero (v : Var → ℝ) : evalMonomial (0 : TropMonomial Var) v = 0 := by
  simp [evalMonomial]

@[simp]
theorem evalMonomial_single (x : Var) (v : Var → ℝ) :
    evalMonomial (Finsupp.single x 1) v = v x := by
  simp [evalMonomial]

theorem evalMonomial_add (m₁ m₂ : TropMonomial Var) (v : Var → ℝ) :
    evalMonomial (m₁ + m₂) v = evalMonomial m₁ v + evalMonomial m₂ v := by
  classical
  have hsub₁ : m₁.support ⊆ (m₁ + m₂).support := by
    intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  have hsub₂ : m₂.support ⊆ (m₁ + m₂).support := by
    intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  have h1 : evalMonomial m₁ v = ∑ x ∈ (m₁ + m₂).support, (m₁ x : ℝ) * v x := by
    rw [evalMonomial, ← Finset.sum_subset hsub₁]
    intro x _ hx
    rw [Finsupp.notMem_support_iff] at hx
    simp [hx]
  have h2 : evalMonomial m₂ v = ∑ x ∈ (m₁ + m₂).support, (m₂ x : ℝ) * v x := by
    rw [evalMonomial, ← Finset.sum_subset hsub₂]
    intro x _ hx
    rw [Finsupp.notMem_support_iff] at hx
    simp [hx]
  rw [h1, h2, evalMonomial, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Nat.cast_add, add_mul]

/-- A multilinear monomial is uniquely determined by its support. -/
theorem IsMultilinearMonomial.eq_of_support_eq {m₁ m₂ : TropMonomial Var}
    (h₁ : IsMultilinearMonomial m₁) (h₂ : IsMultilinearMonomial m₂)
    (hsup : m₁.support = m₂.support) : m₁ = m₂ := by
  ext x
  by_cases hx : x ∈ m₁.support
  · have hx2 : x ∈ m₂.support := hsup ▸ hx
    rw [Finsupp.mem_support_iff] at hx hx2
    have h1 := h₁ x
    have h2 := h₂ x
    omega
  · have hx2 : x ∉ m₂.support := hsup ▸ hx
    rw [Finsupp.notMem_support_iff] at hx hx2
    rw [hx, hx2]

/-- On `χ_m`, `m` evaluates to `|(sup m)|` when `m` is multilinear. -/
theorem evalMonomial_charVal_self [DecidableEq Var] {m : TropMonomial Var}
    (hm : IsMultilinearMonomial m) :
    evalMonomial m (charVal m) = (monomialSup m).card := by
  rw [evalMonomial]
  have hterm : ∀ x ∈ m.support, (m x : ℝ) * charVal m x = 1 := by
    intro x hx
    have hle := hm x
    rw [Finsupp.mem_support_iff] at hx
    have h1 : m x = 1 := by omega
    simp [h1, charVal, monomialSup, Finsupp.mem_support_iff.mpr hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, monomialSup]

/-- For multilinear `m'`, `evalMonomial m' (charVal m) < |(sup m)|` whenever `m' ≠ m`. -/
theorem evalMonomial_charVal_lt_of_ne [DecidableEq Var] {m m' : TropMonomial Var}
    (hm : IsMultilinearMonomial m) (hm' : IsMultilinearMonomial m') (hne : m' ≠ m) :
    evalMonomial m' (charVal m) < (monomialSup m).card := by
  have hsupp_ne : m'.support ≠ m.support := fun h =>
    hne (IsMultilinearMonomial.eq_of_support_eq hm' hm h)
  have hsum : evalMonomial m' (charVal m) =
      ∑ x ∈ m'.support, (if x ∈ m.support then (1 : ℝ) else -1) := by
    rw [evalMonomial]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle := hm' x
    rw [Finsupp.mem_support_iff] at hx
    have h1 : m' x = 1 := by omega
    simp [h1, charVal, monomialSup]
  rw [hsum, monomialSup]
  have hsplit : ∑ x ∈ m'.support, (if x ∈ m.support then (1 : ℝ) else -1) =
      ((m'.support ∩ m.support).card : ℝ) - ((m'.support \ m.support).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not m'.support (fun x => x ∈ m.support)]
    have h1 : ∑ x ∈ m'.support.filter (fun x => x ∈ m.support),
        (if x ∈ m.support then (1 : ℝ) else -1) =
        ((m'.support ∩ m.support).card : ℝ) := by
      have hf : m'.support.filter (fun x => x ∈ m.support) = m'.support ∩ m.support := by
        ext x; simp
      rw [hf, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => ?_]
      · simp
      · split_ifs with hmem
        · rfl
        · exact absurd (Finset.mem_inter.mp hx).2 hmem
    have h2 : ∑ x ∈ m'.support.filter (fun x => x ∉ m.support),
        (if x ∈ m.support then (1 : ℝ) else -1) =
        -((m'.support \ m.support).card : ℝ) := by
      have hf : m'.support.filter (fun x => x ∉ m.support) = m'.support \ m.support := by
        ext x; simp
      rw [hf, Finset.sum_congr rfl (g := fun _ => (-1 : ℝ)) fun x hx => ?_]
      · simp
      · split_ifs with hmem
        · exact absurd hmem (Finset.mem_sdiff.mp hx).2
        · rfl
    rw [h1, h2]
    ring
  rw [hsplit]
  have hinter : (m'.support ∩ m.support).card ≤ m.support.card :=
    Finset.card_le_card Finset.inter_subset_right
  by_cases hs : m'.support ⊆ m.support
  · have hss : m'.support ⊂ m.support := lt_of_le_of_ne hs hsupp_ne
    have hlt : (m'.support ∩ m.support).card < m.support.card := by
      rw [Finset.inter_eq_left.mpr hs]
      exact Finset.card_lt_card hss
    have hdiff : (m'.support \ m.support).card = 0 := by
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hs]
    rw [hdiff, Nat.cast_zero, sub_zero]
    exact Nat.cast_lt.mpr hlt
  · obtain ⟨x, hx', hnx⟩ := Finset.not_subset.mp hs
    have hpos : 0 < (m'.support \ m.support).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx', hnx⟩⟩
    have h1 : ((m'.support ∩ m.support).card : ℝ) ≤ (m.support.card : ℝ) :=
      Nat.cast_le.mpr hinter
    have h2 : (1 : ℝ) ≤ ((m'.support \ m.support).card : ℝ) := by
      exact_mod_cast hpos
    linarith

/-- Indicator monomial of a finite set `S : Finset Var`. -/
@[expose] noncomputable def finsetMonomial (S : Finset Var) : TropMonomial Var :=
  ∑ x ∈ S, Finsupp.single x 1

theorem finsetMonomial_apply [DecidableEq Var] (S : Finset Var) (x : Var) :
    finsetMonomial S x = if x ∈ S then 1 else 0 := by
  classical
  rw [finsetMonomial, Finset.sum_apply']
  split_ifs with hx
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [Ne.symm hyx]
    · intro hnx
      exact absurd hx hnx
  · refine Finset.sum_eq_zero fun y hy => ?_
    have hyx : y ≠ x := fun h => hx (h ▸ hy)
    simp [hyx]

theorem finsetMonomial_support (S : Finset Var) :
    (finsetMonomial S).support = S := by
  classical
  ext x
  simp [Finsupp.mem_support_iff, finsetMonomial_apply]

theorem isMultilinear_finsetMonomial (S : Finset Var) :
    IsMultilinearMonomial (finsetMonomial S) := by
  classical
  intro x
  rw [finsetMonomial_apply]
  split_ifs <;> omega

theorem finsetMonomial_inj : Function.Injective (finsetMonomial (Var := Var)) := by
  intro S₁ S₂ h
  have := congrArg Finsupp.support h
  rwa [finsetMonomial_support, finsetMonomial_support] at this

theorem evalMonomial_finsetMonomial (S : Finset Var) (v : Var → ℝ) :
    evalMonomial (finsetMonomial S) v = ∑ x ∈ S, v x := by
  classical
  rw [evalMonomial, finsetMonomial_support]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [finsetMonomial_apply, hx]

theorem monomialDeg_eq_sum (m : TropMonomial Var) :
    monomialDeg m = ∑ x ∈ m.support, m x := rfl

theorem mem_monomialSup {m : TropMonomial Var} {x : Var} :
    x ∈ monomialSup m ↔ x ∈ m.support := Iff.rfl

theorem monomialSup_eq_support (m : TropMonomial Var) :
    monomialSup m = m.support := rfl

end Monomials

section Polynomials

variable {Var : Type*}

/-- Formal tropical polynomial expression in the `(max, +)` semiring (non-empty sum-product
of constant `0` and variables). -/
inductive TropPoly (Var : Type*) where
  | constZero : TropPoly Var
  | var : Var → TropPoly Var
  | add : TropPoly Var → TropPoly Var → TropPoly Var
  | mul : TropPoly Var → TropPoly Var → TropPoly Var
  deriving DecidableEq

/-- The finset of distinct monomials appearing in a formal tropical polynomial `p`. -/
@[expose] noncomputable def TropPoly.monomialSet (p : TropPoly Var) :
    Finset (TropMonomial Var) := by
  classical
  exact match p with
  | .constZero => {0}
  | .var x => {Finsupp.single x 1}
  | .add p q => p.monomialSet ∪ q.monomialSet
  | .mul p q => Finset.image₂ (· + ·) p.monomialSet q.monomialSet

theorem TropPoly.monomialSet_nonempty (p : TropPoly Var) : p.monomialSet.Nonempty := by
  classical
  induction p with
  | constZero => exact ⟨0, Finset.mem_singleton_self 0⟩
  | var x => exact ⟨Finsupp.single x 1, Finset.mem_singleton_self _⟩
  | add p q ihp _ => exact ihp.mono Finset.subset_union_left
  | mul p q ihp ihq =>
    obtain ⟨m₁, hm₁⟩ := ihp
    obtain ⟨m₂, hm₂⟩ := ihq
    exact ⟨m₁ + m₂, Finset.mem_image₂.mpr ⟨m₁, hm₁, m₂, hm₂, rfl⟩⟩

/-- Monomial membership `m ∈ p`. -/
@[expose] def TropPoly.MemMonomial (m : TropMonomial Var) (p : TropPoly Var) : Prop :=
  m ∈ p.monomialSet

/-- Size `|p|` of a tropical polynomial: number of distinct monomials `m ∈ p`. -/
@[expose] noncomputable def TropPoly.size (p : TropPoly Var) : ℕ :=
  p.monomialSet.card

/-- Support `sup(p)` of a tropical polynomial `p`. -/
@[expose] noncomputable def TropPoly.sup [DecidableEq Var] (p : TropPoly Var) : Finset Var :=
  p.monomialSet.biUnion monomialSup

/-- Inclusion `p ⊆ q` of monomial sets. -/
@[expose] def TropPoly.Subset (p q : TropPoly Var) : Prop :=
  p.monomialSet ⊆ q.monomialSet

/-- Semantic equivalence `p ≃ q` iff `p ⊆ q` and `q ⊆ p`. -/
@[expose] def TropPoly.Equiv (p q : TropPoly Var) : Prop :=
  p.Subset q ∧ q.Subset p

theorem TropPoly.equiv_iff_monomialSet_eq {p q : TropPoly Var} :
    p.Equiv q ↔ p.monomialSet = q.monomialSet :=
  ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => ⟨h.subset, h.symm.subset⟩⟩

/-- A tropical polynomial `p` is multilinear if all its monomials are multilinear. -/
@[expose] def TropPoly.IsMultilinear (p : TropPoly Var) : Prop :=
  ∀ m ∈ p.monomialSet, IsMultilinearMonomial m

/-- A tropical polynomial `p` is homogeneous if all its monomials have a common degree `d`. -/
@[expose] def TropPoly.IsHomogeneous (p : TropPoly Var) : Prop :=
  ∃ d : ℕ, ∀ m ∈ p.monomialSet, monomialDeg m = d

/-- Evaluation of a formal tropical polynomial in the `(max, +)` semiring. -/
@[expose] noncomputable def TropPoly.eval (p : TropPoly Var) (v : Var → ℝ) : ℝ :=
  match p with
  | .constZero => 0
  | .var x => v x
  | .add p q => max (p.eval v) (q.eval v)
  | .mul p q => p.eval v + q.eval v

@[simp]
theorem TropPoly.eval_constZero (v : Var → ℝ) :
    (TropPoly.constZero : TropPoly Var).eval v = 0 := rfl

@[simp]
theorem TropPoly.eval_var (x : Var) (v : Var → ℝ) :
    (TropPoly.var x).eval v = v x := rfl

@[simp]
theorem TropPoly.eval_add (p q : TropPoly Var) (v : Var → ℝ) :
    (TropPoly.add p q).eval v = max (p.eval v) (q.eval v) := rfl

@[simp]
theorem TropPoly.eval_mul (p q : TropPoly Var) (v : Var → ℝ) :
    (TropPoly.mul p q).eval v = p.eval v + q.eval v := rfl

/-- Evaluation of a formal tropical polynomial in the `(min, +)` semiring. -/
@[expose] noncomputable def TropPoly.evalMin (p : TropPoly Var) (v : Var → ℝ) : ℝ :=
  match p with
  | .constZero => 0
  | .var x => v x
  | .add p q => min (p.evalMin v) (q.evalMin v)
  | .mul p q => p.evalMin v + q.evalMin v

theorem TropPoly.evalMin_eq_neg_eval (p : TropPoly Var) (v : Var → ℝ) :
    p.evalMin v = -(p.eval (fun x => -v x)) := by
  induction p with
  | constZero => simp [TropPoly.evalMin, TropPoly.eval]
  | var x => simp [TropPoly.evalMin, TropPoly.eval]
  | add p q ihp ihq =>
    simp only [TropPoly.evalMin, TropPoly.eval, ihp, ihq]
    rw [← min_neg_neg]
  | mul p q ihp ihq =>
    simp only [TropPoly.evalMin, TropPoly.eval, ihp, ihq]
    ring

/-- Evaluation equals the maximum of `evalMonomial m v` over `m ∈ p.monomialSet`. -/
theorem TropPoly.eval_eq_sup' (p : TropPoly Var) (v : Var → ℝ) :
    p.eval v = p.monomialSet.sup' p.monomialSet_nonempty (fun m => evalMonomial m v) := by
  classical
  induction p with
  | constZero => simp [TropPoly.eval, TropPoly.monomialSet]
  | var x => simp [TropPoly.eval, TropPoly.monomialSet]
  | add p q ihp ihq =>
    simp only [TropPoly.eval, TropPoly.monomialSet, ihp, ihq]
    rw [Finset.sup'_union]
  | mul p q ihp ihq =>
    simp only [TropPoly.eval, TropPoly.monomialSet, ihp, ihq]
    apply le_antisymm
    · obtain ⟨m₁, hm₁, hmax₁⟩ := Finset.exists_mem_eq_sup' p.monomialSet_nonempty
        (fun m => evalMonomial m v)
      obtain ⟨m₂, hm₂, hmax₂⟩ := Finset.exists_mem_eq_sup' q.monomialSet_nonempty
        (fun m => evalMonomial m v)
      rw [hmax₁, hmax₂, ← evalMonomial_add]
      exact Finset.le_sup' (fun m => evalMonomial m v)
        (Finset.mem_image₂.mpr ⟨m₁, hm₁, m₂, hm₂, rfl⟩)
    · rw [Finset.sup'_le_iff]
      intro m hm
      rcases Finset.mem_image₂.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      rw [evalMonomial_add]
      exact add_le_add
        (Finset.le_sup' (fun m => evalMonomial m v) hm₁)
        (Finset.le_sup' (fun m => evalMonomial m v) hm₂)

/-- For multilinear tropical polynomials `f` and `g`, `f.Equiv g` holds if and only if
`f.eval v = g.eval v` for all valuations `v : Var → ℝ`. -/
theorem TropPoly.equiv_iff_forall_eval_eq_of_isMultilinear {f g : TropPoly Var}
    (hf : f.IsMultilinear) (hg : g.IsMultilinear) :
    f.Equiv g ↔ ∀ v : Var → ℝ, f.eval v = g.eval v := by
  classical
  constructor
  · intro heq v
    rw [TropPoly.eval_eq_sup', TropPoly.eval_eq_sup']
    have hset : f.monomialSet = g.monomialSet := TropPoly.equiv_iff_monomialSet_eq.mp heq
    simp [hset]
  · intro hval
    rw [TropPoly.equiv_iff_monomialSet_eq]
    ext m
    constructor
    · intro hm
      by_contra hng
      have heval_f : f.eval (charVal m) = (monomialSup m).card := by
        rw [TropPoly.eval_eq_sup']
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro m' hm'
          by_cases hmeq : m' = m
          · rw [hmeq, evalMonomial_charVal_self (hf m hm)]
          · exact (evalMonomial_charVal_lt_of_ne (hf m hm) (hf m' hm') hmeq).le
        · rw [← evalMonomial_charVal_self (hf m hm)]
          exact Finset.le_sup' (fun x => evalMonomial x (charVal m)) hm
      have heval_g : g.eval (charVal m) < (monomialSup m).card := by
        rw [TropPoly.eval_eq_sup', Finset.sup'_lt_iff]
        intro m' hm'
        have hne : m' ≠ m := fun h => hng (h ▸ hm')
        exact evalMonomial_charVal_lt_of_ne (hf m hm) (hg m' hm') hne
      linarith [hval (charVal m)]
    · intro hm
      by_contra hnf
      have heval_g : g.eval (charVal m) = (monomialSup m).card := by
        rw [TropPoly.eval_eq_sup']
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro m' hm'
          by_cases hmeq : m' = m
          · rw [hmeq, evalMonomial_charVal_self (hg m hm)]
          · exact (evalMonomial_charVal_lt_of_ne (hg m hm) (hg m' hm') hmeq).le
        · rw [← evalMonomial_charVal_self (hg m hm)]
          exact Finset.le_sup' (fun x => evalMonomial x (charVal m)) hm
      have heval_f : f.eval (charVal m) < (monomialSup m).card := by
        rw [TropPoly.eval_eq_sup', Finset.sup'_lt_iff]
        intro m' hm'
        have hne : m' ≠ m := fun h => hnf (h ▸ hm')
        exact evalMonomial_charVal_lt_of_ne (hg m hm) (hf m' hm') hne
      linarith [hval (charVal m)]

/-- Power `x^e` in the `(max, +)` tropical semiring (`x^0 = constZero`). -/
@[expose] noncomputable def TropPoly.varPow (x : Var) : ℕ → TropPoly Var
  | 0 => .constZero
  | e + 1 => .mul (.var x) (TropPoly.varPow x e)

/-- Build a formal `TropPoly` from a monomial `m`. -/
@[expose] noncomputable def TropPoly.ofMonomial (m : TropMonomial Var) : TropPoly Var :=
  m.support.toList.foldl (fun acc x => .mul acc (TropPoly.varPow x (m x))) .constZero

end Polynomials

section Circuits

variable {Var : Type*}

/-- A gate in a topologically ordered tropical circuit of size `n`. -/
inductive TropGate (Var : Type*) (n : ℕ) (i : Fin n) where
  | constZero : TropGate Var n i
  | var : Var → TropGate Var n i
  | maxGate : (u v : Fin n) → u.val < i.val → v.val < i.val → TropGate Var n i
  | plusGate : (u v : Fin n) → u.val < i.val → v.val < i.val → TropGate Var n i

/-- A tropical circuit (DAG in topological order) with `size ≥ 1` nodes and designated `output`. -/
structure TropCircuit (Var : Type*) where
  /-- Number of gates (nodes) in the circuit. -/
  size : ℕ
  size_pos : 0 < size
  /-- Topological gate specification for each node `i < size`. -/
  gates : ∀ i : Fin size, TropGate Var size i
  /-- Designated output node of the circuit. -/
  output : Fin size

/-- Semantic polynomial `B_w` calculated at node `w` of `Γ`. -/
@[expose] def TropCircuit.belowPoly (Γ : TropCircuit Var) (w : Fin Γ.size) : TropPoly Var :=
  match Γ.gates w with
  | .constZero => .constZero
  | .var x => .var x
  | .maxGate u v _hu _hv => .add (Γ.belowPoly u) (Γ.belowPoly v)
  | .plusGate u v _hu _hv => .mul (Γ.belowPoly u) (Γ.belowPoly v)
termination_by w.val
decreasing_by all_goals simp_wf; assumption

theorem TropCircuit.belowPoly_eq (Γ : TropCircuit Var) (w : Fin Γ.size) :
    Γ.belowPoly w =
      match Γ.gates w with
      | .constZero => .constZero
      | .var x => .var x
      | .maxGate u v _ _ => .add (Γ.belowPoly u) (Γ.belowPoly v)
      | .plusGate u v _ _ => .mul (Γ.belowPoly u) (Γ.belowPoly v) := by
  conv_lhs => rw [TropCircuit.belowPoly]

@[simp]
theorem TropCircuit.belowPoly_constZero {Γ : TropCircuit Var} {w : Fin Γ.size}
    (h : Γ.gates w = .constZero) : Γ.belowPoly w = .constZero := by
  rw [belowPoly_eq, h]

@[simp]
theorem TropCircuit.belowPoly_var {Γ : TropCircuit Var} {w : Fin Γ.size} {x : Var}
    (h : Γ.gates w = .var x) : Γ.belowPoly w = .var x := by
  rw [belowPoly_eq, h]

theorem TropCircuit.belowPoly_max {Γ : TropCircuit Var} {w u v : Fin Γ.size}
    {hu : u.val < w.val} {hv : v.val < w.val}
    (h : Γ.gates w = .maxGate u v hu hv) :
    Γ.belowPoly w = .add (Γ.belowPoly u) (Γ.belowPoly v) := by
  rw [belowPoly_eq, h]

theorem TropCircuit.belowPoly_plus {Γ : TropCircuit Var} {w u v : Fin Γ.size}
    {hu : u.val < w.val} {hv : v.val < w.val}
    (h : Γ.gates w = .plusGate u v hu hv) :
    Γ.belowPoly w = .mul (Γ.belowPoly u) (Γ.belowPoly v) := by
  rw [belowPoly_eq, h]

/-- Output polynomial of a tropical circuit `Γ`. -/
@[expose] def TropCircuit.outputPoly (Γ : TropCircuit Var) : TropPoly Var :=
  Γ.belowPoly Γ.output

/-- Evaluation of a tropical circuit `Γ` in the `(max, +)` semiring. -/
@[expose] noncomputable def TropCircuit.eval (Γ : TropCircuit Var) (v : Var → ℝ) : ℝ :=
  Γ.outputPoly.eval v

/-- Evaluation of a tropical circuit `Γ` in the `(min, +)` semiring. -/
@[expose] noncomputable def TropCircuit.evalMin (Γ : TropCircuit Var) (v : Var → ℝ) : ℝ :=
  Γ.outputPoly.evalMin v

/-- A tropical circuit `Γ` calculates polynomial `f` iff `Γ.eval v = f.eval v` for all `v`. -/
@[expose] def TropCircuit.Calculates (Γ : TropCircuit Var) (f : TropPoly Var) : Prop :=
  ∀ v : Var → ℝ, Γ.eval v = f.eval v

/-- A tropical circuit `Γ` calculates `f` in `(min, +)` iff `Γ.evalMin v = f.evalMin v` for all
`v`. -/
@[expose] def TropCircuit.CalculatesMin (Γ : TropCircuit Var) (f : TropPoly Var) : Prop :=
  ∀ v : Var → ℝ, Γ.evalMin v = f.evalMin v

theorem TropCircuit.calculatesMin_iff_calculates {Γ : TropCircuit Var} {f : TropPoly Var} :
    Γ.CalculatesMin f ↔ Γ.Calculates f := by
  constructor
  · intro h v
    have hv := h (fun x => -v x)
    simp only [TropCircuit.evalMin, TropPoly.evalMin_eq_neg_eval] at hv
    simpa [TropCircuit.eval] using neg_inj.mp hv
  · intro h v
    simp only [TropCircuit.evalMin, TropPoly.evalMin_eq_neg_eval]
    have hv := h (fun x => -v x)
    simp only [TropCircuit.eval] at hv
    rw [hv]

/-- For multilinear tropical polynomials `f` and `g`, if `Γ` calculates `f`, then `Γ`
calculates `g` if and only if `f.Equiv g`. -/
theorem TropCircuit.calculates_iff_equiv_of_isMultilinear {Γ : TropCircuit Var} {f g : TropPoly Var}
    (hf : f.IsMultilinear) (hg : g.IsMultilinear) (hcalc : Γ.Calculates f) :
    Γ.Calculates g ↔ f.Equiv g := by
  rw [TropPoly.equiv_iff_forall_eval_eq_of_isMultilinear hf hg]
  constructor
  · intro h v
    rw [← hcalc v, h v]
  · intro h v
    rw [hcalc v, h v]

theorem TropPoly.isMultilinear_of_forall_eval_eq {p q : TropPoly Var}
    (hq : q.IsMultilinear) (heval : ∀ v : Var → ℝ, p.eval v = q.eval v) :
    p.IsMultilinear := by
  classical
  intro m hm x₀
  by_contra hgt
  have hge2 : 2 ≤ m x₀ := by omega
  let v : Var → ℝ := fun x => if x = x₀ then 1 else 0
  have heval_m : (2 : ℝ) ≤ evalMonomial m v := by
    rw [evalMonomial]
    have hx₀ : x₀ ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hx₀]
    have hrest : ∑ x ∈ m.support.erase x₀, (m x : ℝ) * v x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      simp [v, hne]
    rw [hrest, add_zero]
    have hm_real : (2 : ℝ) ≤ (m x₀ : ℝ) := by exact_mod_cast hge2
    simpa [v] using hm_real
  have hp_ge : (2 : ℝ) ≤ p.eval v := by
    rw [TropPoly.eval_eq_sup']
    exact le_trans heval_m (Finset.le_sup' (fun m' => evalMonomial m' v) hm)
  have hq_le : q.eval v ≤ 1 := by
    rw [TropPoly.eval_eq_sup', Finset.sup'_le_iff]
    intro m' hm'
    rw [evalMonomial]
    by_cases hx₀ : x₀ ∈ m'.support
    · rw [← Finset.add_sum_erase _ _ hx₀]
      have hrest : ∑ x ∈ m'.support.erase x₀, (m' x : ℝ) * v x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        simp [v, hne]
      rw [hrest, add_zero]
      have hm'_real : (m' x₀ : ℝ) ≤ 1 := by exact_mod_cast hq m' hm' x₀
      simpa [v] using hm'_real
    · have hzero : ∑ x ∈ m'.support, (m' x : ℝ) * v x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
        simp [v, hne]
      rw [hzero]
      norm_num
  linarith [heval v]

theorem TropCircuit.outputPoly_equiv_of_calculates {Γ : TropCircuit Var} {f : TropPoly Var}
    (hcalc : Γ.Calculates f) (hf : f.IsMultilinear) :
    Γ.outputPoly.Equiv f :=
  (TropPoly.equiv_iff_forall_eval_eq_of_isMultilinear
    (TropPoly.isMultilinear_of_forall_eval_eq hf hcalc) hf).mpr hcalc

/-- Support `sup(S)` of a finset `S` of monomials. -/
@[expose] def monomialFinsetSup [DecidableEq Var] (S : Finset (TropMonomial Var)) : Finset Var :=
  S.biUnion monomialSup

theorem mem_monomialFinsetSup [DecidableEq Var] {S : Finset (TropMonomial Var)} {x : Var} :
    x ∈ monomialFinsetSup S ↔ ∃ m ∈ S, x ∈ monomialSup m :=
  Finset.mem_biUnion

@[simp]
theorem monomialFinsetSup_singleton_zero [DecidableEq Var] :
    monomialFinsetSup ({0} : Finset (TropMonomial Var)) = ∅ := by
  ext x
  simp [monomialFinsetSup, monomialSup]

/-- Product of two finsets of monomials `S₁ · S₂`. -/
@[expose] noncomputable def monomialFinsetMul [DecidableEq Var]
    (S₁ S₂ : Finset (TropMonomial Var)) : Finset (TropMonomial Var) :=
  Finset.image₂ (· + ·) S₁ S₂

theorem mem_monomialFinsetMul [DecidableEq Var]
    {S₁ S₂ : Finset (TropMonomial Var)} {m : TropMonomial Var} :
    m ∈ monomialFinsetMul S₁ S₂ ↔ ∃ m₁ ∈ S₁, ∃ m₂ ∈ S₂, m₁ + m₂ = m :=
  Finset.mem_image₂

@[simp]
theorem monomialFinsetMul_empty_left [DecidableEq Var] (S : Finset (TropMonomial Var)) :
    monomialFinsetMul ∅ S = ∅ := by
  ext m; simp [mem_monomialFinsetMul]

@[simp]
theorem monomialFinsetMul_empty_right [DecidableEq Var] (S : Finset (TropMonomial Var)) :
    monomialFinsetMul S ∅ = ∅ := by
  ext m; simp [mem_monomialFinsetMul]

theorem monomialFinsetSup_union [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    monomialFinsetSup (S₁ ∪ S₂) = monomialFinsetSup S₁ ∪ monomialFinsetSup S₂ := by
  rw [monomialFinsetSup, Finset.union_biUnion]
  rfl

theorem monomialFinsetSup_mul_subset [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    monomialFinsetSup (monomialFinsetMul S₁ S₂) ⊆
      monomialFinsetSup S₁ ∪ monomialFinsetSup S₂ := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
  rcases mem_monomialFinsetMul.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp only [monomialSup, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hxm
  rw [Finset.mem_union]
  by_cases h1 : m₁ x = 0
  · right
    exact Finset.mem_biUnion.mpr ⟨m₂, hm₂, Finsupp.mem_support_iff.mpr (by omega)⟩
  · left
    exact Finset.mem_biUnion.mpr ⟨m₁, hm₁, Finsupp.mem_support_iff.mpr h1⟩

/-- Monomial set at node `w` of `Γ` with nodes in `dead` masked out to `∅`. -/
@[expose] noncomputable def TropCircuit.belowMask [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (w : Fin Γ.size) : Finset (TropMonomial Var) :=
  if w ∈ dead then ∅
  else
    match Γ.gates w with
    | .constZero => {0}
    | .var x => {Finsupp.single x 1}
    | .maxGate u v _hu _hv => Γ.belowMask dead u ∪ Γ.belowMask dead v
    | .plusGate u v _hu _hv => monomialFinsetMul (Γ.belowMask dead u) (Γ.belowMask dead v)
termination_by w.val
decreasing_by all_goals simp_wf; assumption

theorem TropCircuit.belowMask_eq [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (w : Fin Γ.size) :
    Γ.belowMask dead w =
      if w ∈ dead then ∅
      else
        match Γ.gates w with
        | .constZero => {0}
        | .var x => {Finsupp.single x 1}
        | .maxGate u v _ _ => Γ.belowMask dead u ∪ Γ.belowMask dead v
        | .plusGate u v _ _ => monomialFinsetMul (Γ.belowMask dead u) (Γ.belowMask dead v) := by
  conv_lhs => rw [TropCircuit.belowMask]

theorem TropCircuit.belowMask_empty [DecidableEq Var] (Γ : TropCircuit Var) (w : Fin Γ.size) :
    Γ.belowMask ∅ w = (Γ.belowPoly w).monomialSet := by
  induction hw : w.val using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    subst hw
    rw [TropCircuit.belowMask_eq, TropCircuit.belowPoly_eq]
    simp only [Finset.notMem_empty, ↓reduceIte]
    cases h : Γ.gates w with
    | constZero => simp [TropPoly.monomialSet]
    | var x => simp [TropPoly.monomialSet]
    | maxGate u v hu hv =>
      have ihu := ih u.val hu u rfl
      have ihv := ih v.val hv v rfl
      ext m
      simp [TropPoly.monomialSet, ihu, ihv]
    | plusGate u v hu hv =>
      have ihu := ih u.val hu u rfl
      have ihv := ih v.val hv v rfl
      ext m
      simp [TropPoly.monomialSet, mem_monomialFinsetMul, Finset.mem_image₂, ihu, ihv]

/-- Relative above-set from target node `t` down to source node `u₀`, representing all monomials `a`
such that `a + B(u₀)` contributes to `B(t)`. Defined by recursion on `t.1`. -/
@[expose] noncomputable def TropCircuit.relAbove [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (u₀ t : Fin Γ.size) : Finset (TropMonomial Var) :=
  if t ∈ dead then ∅
  else if t = u₀ then {0}
  else
    match Γ.gates t with
    | .constZero => ∅
    | .var _ => ∅
    | .maxGate u v _hu _hv => Γ.relAbove dead u₀ u ∪ Γ.relAbove dead u₀ v
    | .plusGate u v _hu _hv =>
      monomialFinsetMul (Γ.relAbove dead u₀ u) (Γ.belowMask dead v) ∪
        monomialFinsetMul (Γ.relAbove dead u₀ v) (Γ.belowMask dead u)
termination_by t.val
decreasing_by all_goals simp_wf; assumption

private theorem TropCircuit.relAbove_eq [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (u₀ t : Fin Γ.size) :
    Γ.relAbove dead u₀ t =
      if t ∈ dead then ∅
      else if t = u₀ then {0}
      else
        match Γ.gates t with
        | .constZero => ∅
        | .var _ => ∅
        | .maxGate u v _ _ => Γ.relAbove dead u₀ u ∪ Γ.relAbove dead u₀ v
        | .plusGate u v _ _ =>
          monomialFinsetMul (Γ.relAbove dead u₀ u) (Γ.belowMask dead v) ∪
            monomialFinsetMul (Γ.relAbove dead u₀ v) (Γ.belowMask dead u) := by
  conv_lhs => rw [TropCircuit.relAbove]

theorem TropCircuit.belowMask_split [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (u₀ t : Fin Γ.size) (hu₀ : u₀ ∉ dead) :
    Γ.belowMask dead t =
      monomialFinsetMul (Γ.relAbove dead u₀ t) (Γ.belowMask dead u₀) ∪
        Γ.belowMask (insert u₀ dead) t := by
  induction ht : t.val using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    subst ht
    by_cases htd : t ∈ dead
    · rw [TropCircuit.belowMask_eq (dead := dead),
        TropCircuit.relAbove_eq,
        TropCircuit.belowMask_eq (dead := insert u₀ dead)]
      simp [htd, monomialFinsetMul]
    · by_cases htu : t = u₀
      · subst htu
        rw [TropCircuit.relAbove_eq, TropCircuit.belowMask_eq (dead := insert t dead)]
        simp only [htd, ↓reduceIte, Finset.mem_insert_self]
        ext m
        simp [mem_monomialFinsetMul]
      · have ihu : ∀ {u : Fin Γ.size}, u.val < t.val →
            Γ.belowMask dead u =
              monomialFinsetMul (Γ.relAbove dead u₀ u) (Γ.belowMask dead u₀) ∪
                Γ.belowMask (insert u₀ dead) u := fun {u} hu => ih u.val hu u rfl
        rw [TropCircuit.belowMask_eq (dead := dead),
          TropCircuit.relAbove_eq,
          TropCircuit.belowMask_eq (dead := insert u₀ dead)]
        simp only [htd, htu, ↓reduceIte, Finset.mem_insert, false_or]
        cases hgate : Γ.gates t with
        | constZero => dsimp only; simp [monomialFinsetMul]
        | var x => dsimp only; simp [monomialFinsetMul]
        | maxGate u v hu hv =>
          dsimp only
          rw [ihu hu, ihu hv]
          ext m
          simp only [Finset.mem_union, mem_monomialFinsetMul]
          constructor
          · rintro ((⟨a, ha, b, hb, rfl⟩ | hmu) | (⟨a, ha, b, hb, rfl⟩ | hmv))
            · exact Or.inl ⟨a, Or.inl ha, b, hb, rfl⟩
            · exact Or.inr (Or.inl hmu)
            · exact Or.inl ⟨a, Or.inr ha, b, hb, rfl⟩
            · exact Or.inr (Or.inr hmv)
          · rintro (⟨a, ha | ha, b, hb, rfl⟩ | (hmu | hmv))
            · exact Or.inl (Or.inl ⟨a, ha, b, hb, rfl⟩)
            · exact Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)
            · exact Or.inl (Or.inr hmu)
            · exact Or.inr (Or.inr hmv)
        | plusGate u v hu hv =>
          dsimp only
          have hsub_u : Γ.belowMask (insert u₀ dead) u ⊆ Γ.belowMask dead u := by
            intro m hm
            rw [ihu hu]
            exact Finset.mem_union_right _ hm
          have hsub_v : Γ.belowMask (insert u₀ dead) v ⊆ Γ.belowMask dead v := by
            intro m hm
            rw [ihu hv]
            exact Finset.mem_union_right _ hm
          ext m
          simp only [Finset.mem_union, mem_monomialFinsetMul]
          constructor
          · rintro ⟨x, hx, y, hy, rfl⟩
            rw [ihu hu, Finset.mem_union, mem_monomialFinsetMul] at hx
            rcases hx with ⟨a, ha, b, hb, rfl⟩ | hxu
            · left
              refine ⟨a + y, Or.inl ⟨a, ha, y, hy, rfl⟩, b, hb, ?_⟩
              rw [add_assoc, add_comm y b, ← add_assoc]
            · rw [ihu hv, Finset.mem_union, mem_monomialFinsetMul] at hy
              rcases hy with ⟨a, ha, b, hb, rfl⟩ | hyv
              · left
                refine ⟨a + x, Or.inr ⟨a, ha, x, hsub_u hxu, rfl⟩, b, hb, ?_⟩
                abel
              · right
                exact ⟨x, hxu, y, hyv, rfl⟩
          · rintro (⟨c, hc, b, hb, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
            · rcases hc with ⟨a, ha, y, hy, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
              · refine ⟨a + b, ?_, y, hy, ?_⟩
                · rw [ihu hu]
                  exact Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩)
                · abel
              · refine ⟨x, hx, a + b, ?_, ?_⟩
                · rw [ihu hv]
                  exact Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩)
                · abel
            · exact ⟨x, hsub_u hx, y, hsub_v hy, rfl⟩

/-- Helper lemma: extracting `≤ (Finset.univ \ dead).card` balanced rectangles from `belowMask`. -/
private theorem TropCircuit.balanced_rect_mask_aux [DecidableEq Var] {Γ : TropCircuit Var}
    {X : Finset Var}
    (hX : 2 ≤ X.card) (dead : Finset (Fin Γ.size))
    (hmult : ∀ m ∈ Γ.belowMask dead Γ.output, IsMultilinearMonomial m) :
    ∀ n : ℕ, (Finset.univ \ dead).card = n →
      (Γ.belowMask dead Γ.output).Nonempty →
      ∃ (r : ℕ) (_ : r ≤ n) (g h : Fin r → Finset (TropMonomial Var)),
        Γ.belowMask dead Γ.output =
          Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
        (∀ i, (monomialFinsetSup (g i) ∩ X).card ≤ 2 * X.card / 3 ∧
              (monomialFinsetSup (h i) ∩ X).card ≤ 2 * X.card / 3) := by
  intro n
  induction n using Nat.strong_induction_on generalizing dead with
  | _ n ih =>
    intro hcard hne
    by_cases hsmall : (monomialFinsetSup (Γ.belowMask dead Γ.output) ∩ X).card ≤ 2 * X.card / 3
    · have hnpos : 1 ≤ n := by
        rw [← hcard]
        refine Finset.card_pos.mpr ⟨Γ.output, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro hout
        rw [TropCircuit.belowMask_eq] at hne
        simp [hout] at hne
      refine ⟨1, hnpos, fun _ => Γ.belowMask dead Γ.output, fun _ => {0}, ?_, fun _ => ⟨hsmall, ?_⟩⟩
      · ext m
        simp [mem_monomialFinsetMul]
      · have h0 : monomialFinsetSup ({0} : Finset (TropMonomial Var)) = ∅ := by
          ext x
          simp [monomialFinsetSup, monomialSup]
        simp [h0]
    · have hbig_out : 2 * X.card / 3 <
          (monomialFinsetSup (Γ.belowMask dead Γ.output) ∩ X).card := by omega
      let bad := Finset.univ.filter fun w : Fin Γ.size =>
        2 * X.card / 3 < (monomialFinsetSup (Γ.belowMask dead w) ∩ X).card
      have hbad_ne : bad.Nonempty := ⟨Γ.output, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig_out⟩⟩
      let w₀ := bad.min' hbad_ne
      have hw₀_mem : w₀ ∈ bad := Finset.min'_mem bad hbad_ne
      have hw₀_big : 2 * X.card / 3 < (monomialFinsetSup (Γ.belowMask dead w₀) ∩ X).card :=
        (Finset.mem_filter.mp hw₀_mem).2
      have hw₀_min : ∀ z : Fin Γ.size, z.val < w₀.val →
          (monomialFinsetSup (Γ.belowMask dead z) ∩ X).card ≤ 2 * X.card / 3 := by
        intro z hlt
        by_contra hcon
        have hz_mem : z ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact absurd (Finset.min'_le bad z hz_mem) (not_le_of_gt hlt)
      have hw₀_ndead : w₀ ∉ dead := by
        intro hmem
        rw [TropCircuit.belowMask_eq] at hw₀_big
        simp [hmem, monomialFinsetSup] at hw₀_big
      have hstep : ∃ u v : Fin Γ.size, u.val < w₀.val ∧ v.val < w₀.val ∧
          monomialFinsetSup (Γ.belowMask dead w₀) ⊆
            monomialFinsetSup (Γ.belowMask dead u) ∪ monomialFinsetSup (Γ.belowMask dead v) := by
        rw [TropCircuit.belowMask_eq] at hw₀_big ⊢
        split_ifs at hw₀_big ⊢
        cases hgate : Γ.gates w₀ with
        | constZero =>
          rw [hgate] at hw₀_big
          dsimp only at hw₀_big
          have hs : (monomialFinsetSup ({0} : Finset (TropMonomial Var)) ∩ X).card = 0 := by
            have : monomialFinsetSup ({0} : Finset (TropMonomial Var)) = ∅ := by
              ext x; simp [monomialFinsetSup, monomialSup]
            simp [this]
          omega
        | var x =>
          rw [hgate] at hw₀_big
          dsimp only at hw₀_big
          have hs :
              (monomialFinsetSup ({Finsupp.single x 1} : Finset (TropMonomial Var)) ∩ X).card
                ≤ 1 := by
            have hsub :
                monomialFinsetSup ({Finsupp.single x 1} : Finset (TropMonomial Var)) ⊆ {x} := by
              intro y hy
              simp only [monomialFinsetSup, Finset.mem_biUnion, Finset.mem_singleton,
                exists_eq_left, monomialSup, Finsupp.mem_support_iff] at hy
              rw [Finset.mem_singleton]
              by_contra hyx
              simp [hyx] at hy
            exact (Finset.card_le_card (Finset.inter_subset_left.trans hsub)).trans (by simp)
          omega
        | maxGate u v hu hv =>
          dsimp only
          refine ⟨u, v, hu, hv, ?_⟩
          rw [monomialFinsetSup_union]
        | plusGate u v hu hv =>
          dsimp only
          refine ⟨u, v, hu, hv, ?_⟩
          exact monomialFinsetSup_mul_subset _ _
      obtain ⟨u, v, hu, hv, hsup_uv⟩ := hstep
      have hsu : (monomialFinsetSup (Γ.belowMask dead u) ∩ X).card ≤ 2 * X.card / 3 := hw₀_min u hu
      have hsv : (monomialFinsetSup (Γ.belowMask dead v) ∩ X).card ≤ 2 * X.card / 3 := hw₀_min v hv
      have hsum_uv : 2 * X.card / 3 <
          (monomialFinsetSup (Γ.belowMask dead u) ∩ X).card +
            (monomialFinsetSup (Γ.belowMask dead v) ∩ X).card := by
        have hsub : monomialFinsetSup (Γ.belowMask dead w₀) ∩ X ⊆
            (monomialFinsetSup (Γ.belowMask dead u) ∩ X) ∪
              (monomialFinsetSup (Γ.belowMask dead v) ∩ X) := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
          rcases Finset.mem_union.mp (hsup_uv hx1) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hx2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hx2⟩)
        exact lt_of_lt_of_le hw₀_big ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
      let u₀ : Fin Γ.size := if
        (monomialFinsetSup (Γ.belowMask dead u) ∩ X).card ≤
          (monomialFinsetSup (Γ.belowMask dead v) ∩ X).card then v else u
      have hu₀_bounds :
          (monomialFinsetSup (Γ.belowMask dead u₀) ∩ X).card ≤ 2 * X.card / 3 ∧
          X.card < 3 * (monomialFinsetSup (Γ.belowMask dead u₀) ∩ X).card := by
        dsimp only [u₀]
        split_ifs with hle
        · refine ⟨hsv, ?_⟩
          omega
        · refine ⟨hsu, ?_⟩
          omega
      have hu₀_ne : (Γ.belowMask dead u₀).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hu₀_bounds
        have : monomialFinsetSup (∅ : Finset (TropMonomial Var)) = ∅ := rfl
        rw [this] at hu₀_bounds
        simp at hu₀_bounds
      have hu₀_ndead : u₀ ∉ dead := by
        intro hmem
        rw [TropCircuit.belowMask_eq] at hu₀_ne
        simp [hmem] at hu₀_ne
      have hsplit := Γ.belowMask_split dead u₀ Γ.output hu₀_ndead
      have habove_bound : (monomialFinsetSup (Γ.relAbove dead u₀ Γ.output) ∩ X).card ≤
          2 * X.card / 3 := by
        have hdisj : Disjoint (monomialFinsetSup (Γ.relAbove dead u₀ Γ.output) ∩ X)
            (monomialFinsetSup (Γ.belowMask dead u₀) ∩ X) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hx1' := (Finset.mem_inter.mp hx1).1
          have hx2' := (Finset.mem_inter.mp hx2).1
          rcases Finset.mem_biUnion.mp hx1' with ⟨a, ha, hxa⟩
          rcases Finset.mem_biUnion.mp hx2' with ⟨b, hb, hxb⟩
          have hab_mem : a + b ∈ Γ.belowMask dead Γ.output := by
            rw [hsplit]
            exact Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩)
          have hmult_ab := hmult (a + b) hab_mem x
          simp only [monomialSup, Finsupp.mem_support_iff] at hxa hxb
          simp only [Finsupp.coe_add, Pi.add_apply] at hmult_ab
          omega
        have hsum_le : (monomialFinsetSup (Γ.relAbove dead u₀ Γ.output) ∩ X).card +
            (monomialFinsetSup (Γ.belowMask dead u₀) ∩ X).card ≤ X.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
            Finset.inter_subset_right)
        omega
      let dead' := insert u₀ dead
      have hcard' : (Finset.univ \ dead').card = n - 1 := by
        have hsub : Finset.univ \ dead' = (Finset.univ \ dead).erase u₀ := by
          ext z
          simp [dead', Finset.mem_sdiff, Finset.mem_erase, and_comm]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀_ndead⟩),
          hcard]
      have hn_pos : 1 ≤ n := by
        rw [← hcard]
        exact Finset.card_pos.mpr ⟨u₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀_ndead⟩⟩
      have hlt_n : n - 1 < n := by omega
      by_cases hne' : (Γ.belowMask dead' Γ.output).Nonempty
      · have hmult' : ∀ m ∈ Γ.belowMask dead' Γ.output, IsMultilinearMonomial m := by
          intro m hm
          exact hmult m (hsplit ▸ Finset.mem_union_right _ hm)
        obtain ⟨r', hr', g', h', heq', hbal'⟩ := ih (n - 1) hlt_n dead' hmult' hcard' hne'
        refine ⟨r' + 1, by omega,
          Fin.cons (Γ.relAbove dead u₀ Γ.output) g',
          Fin.cons (Γ.belowMask dead u₀) h', ?_, ?_⟩
        · ext m
          rw [hsplit, heq']
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact ⟨habove_bound, hu₀_bounds.1⟩
          · intro j
            exact hbal' j
      · have hemp' : Γ.belowMask dead' Γ.output = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        refine ⟨1, hn_pos, fun _ => Γ.relAbove dead u₀ Γ.output,
          fun _ => Γ.belowMask dead u₀, ?_, fun _ => ⟨habove_bound, hu₀_bounds.1⟩⟩
        rw [hsplit, hemp', Finset.union_empty]
        ext m
        simp

/-- Balanced rectangle decomposition: if a multilinear polynomial `f` is calculated by a
tropical circuit `Γ` and `X` is a finset of variables with `2 ≤ X.card`, then `f.monomialSet`
decomposes as a union of `r ≤ Γ.size` rectangles `g i · h i` satisfying
`|(sup (g i)) ∩ X| ≤ 2 * X.card / 3` and `|(sup (h i)) ∩ X| ≤ 2 * X.card / 3` for every `i`. -/
theorem TropCircuit.balanced_rect_decomp [DecidableEq Var] {Γ : TropCircuit Var}
    {f : TropPoly Var} {X : Finset Var}
    (hcalc : Γ.Calculates f) (hf : f.IsMultilinear) (hX : 2 ≤ X.card) :
    ∃ (r : ℕ) (_ : r ≤ Γ.size) (g h : Fin r → Finset (TropMonomial Var)),
      f.monomialSet = Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
      (∀ i, (monomialFinsetSup (g i) ∩ X).card ≤ 2 * X.card / 3 ∧
            (monomialFinsetSup (h i) ∩ X).card ≤ 2 * X.card / 3) := by
  have hequiv := Γ.outputPoly_equiv_of_calculates hcalc hf
  have hset : Γ.belowMask ∅ Γ.output = f.monomialSet := by
    rw [TropCircuit.belowMask_empty]
    exact TropPoly.equiv_iff_monomialSet_eq.mp hequiv
  have hcard : (Finset.univ \ (∅ : Finset (Fin Γ.size))).card = Γ.size := by simp
  have hmult : ∀ m ∈ Γ.belowMask ∅ Γ.output, IsMultilinearMonomial m := by
    rw [hset]
    exact hf
  have hne : (Γ.belowMask ∅ Γ.output).Nonempty := by
    rw [hset]
    exact f.monomialSet_nonempty
  obtain ⟨r, hr, g, h, hdecomp, hbal⟩ :=
    TropCircuit.balanced_rect_mask_aux hX ∅ hmult Γ.size hcard hne
  refine ⟨r, hr, g, h, ?_, hbal⟩
  rw [← hset]
  exact hdecomp

@[simp]
theorem monomialDeg_zero : monomialDeg (0 : TropMonomial Var) = 0 := by
  simp [monomialDeg]

@[simp]
theorem monomialDeg_single (x : Var) (e : ℕ) :
    monomialDeg (Finsupp.single x e) = e := by
  simp [monomialDeg]

theorem monomialDeg_add (m₁ m₂ : TropMonomial Var) :
    monomialDeg (m₁ + m₂) = monomialDeg m₁ + monomialDeg m₂ := by
  classical
  simp only [monomialDeg]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem monomialDeg_finsetMonomial (S : Finset Var) :
    monomialDeg (finsetMonomial S) = S.card := by
  classical
  rw [finsetMonomial]
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, monomialDeg_add, monomialDeg_single, ih,
      Finset.card_insert_of_notMem ha]
    omega

/-- Maximum monomial degree in a finite set of monomials (`0` if empty). -/
@[expose] noncomputable def maxMonomialDeg (S : Finset (TropMonomial Var)) : ℕ :=
  S.sup monomialDeg

private theorem maxMonomialDeg_union [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    maxMonomialDeg (S₁ ∪ S₂) = max (maxMonomialDeg S₁) (maxMonomialDeg S₂) := by
  dsimp only [maxMonomialDeg]
  rw [Finset.sup_union]

private theorem maxMonomialDeg_mul_le [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    maxMonomialDeg (monomialFinsetMul S₁ S₂) ≤ maxMonomialDeg S₁ + maxMonomialDeg S₂ := by
  rw [maxMonomialDeg, Finset.sup_le_iff]
  intro m hm
  rcases mem_monomialFinsetMul.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [monomialDeg_add]
  exact Nat.add_le_add (Finset.le_sup (f := monomialDeg) hm₁)
    (Finset.le_sup (f := monomialDeg) hm₂)

private theorem TropCircuit.degreeBalanced_rect_mask_aux [DecidableEq Var] {Γ : TropCircuit Var}
    {D : ℕ}
    (hD : 2 ≤ D) (dead : Finset (Fin Γ.size))
    (hdeg : ∀ m ∈ Γ.belowMask dead Γ.output, monomialDeg m = D) :
    ∀ n : ℕ, (Finset.univ \ dead).card = n →
      (Γ.belowMask dead Γ.output).Nonempty →
      ∃ (r : ℕ) (_ : r ≤ n) (g h : Fin r → Finset (TropMonomial Var)),
        Γ.belowMask dead Γ.output =
          Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
        (∀ i, (∀ a ∈ g i, D ≤ 3 * monomialDeg a ∧ 3 * monomialDeg a ≤ 2 * D) ∧
              (∀ b ∈ h i, D ≤ 3 * monomialDeg b ∧ 3 * monomialDeg b ≤ 2 * D)) := by
  intro n
  induction n using Nat.strong_induction_on generalizing dead with
  | _ n ih =>
    intro hcard hne
    have hmax_out : maxMonomialDeg (Γ.belowMask dead Γ.output) = D := by
      apply le_antisymm
      · exact Finset.sup_le fun m hm => le_of_eq (hdeg m hm)
      · rcases hne with ⟨m, hm⟩
        have hle := Finset.le_sup (f := monomialDeg) hm
        rw [hdeg m hm] at hle
        exact hle
    have hbig_out : 2 * D / 3 < maxMonomialDeg (Γ.belowMask dead Γ.output) := by
      rw [hmax_out]; omega
    let bad := Finset.univ.filter fun w : Fin Γ.size =>
      2 * D / 3 < maxMonomialDeg (Γ.belowMask dead w)
    have hbad_ne : bad.Nonempty := ⟨Γ.output, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig_out⟩⟩
    let w₀ := bad.min' hbad_ne
    have hw₀_big : 2 * D / 3 < maxMonomialDeg (Γ.belowMask dead w₀) :=
      (Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
    have hw₀_min : ∀ z : Fin Γ.size, z.val < w₀.val →
        maxMonomialDeg (Γ.belowMask dead z) ≤ 2 * D / 3 := by
      intro z hlt
      by_contra hcon
      have hz_mem : z ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact absurd (Finset.min'_le bad z hz_mem) (not_le_of_gt hlt)
    have hw₀_ndead : w₀ ∉ dead := by
      intro hmem
      rw [TropCircuit.belowMask_eq] at hw₀_big
      simp [hmem, maxMonomialDeg] at hw₀_big
    have hstep : ∃ u v : Fin Γ.size, u.val < w₀.val ∧ v.val < w₀.val ∧
        maxMonomialDeg (Γ.belowMask dead w₀) ≤
          maxMonomialDeg (Γ.belowMask dead u) + maxMonomialDeg (Γ.belowMask dead v) := by
      rw [TropCircuit.belowMask_eq] at hw₀_big ⊢
      split_ifs at hw₀_big ⊢
      cases hgate : Γ.gates w₀ with
      | constZero =>
        rw [hgate] at hw₀_big
        dsimp only at hw₀_big
        have hs : maxMonomialDeg ({0} : Finset (TropMonomial Var)) = 0 := by
          simp [maxMonomialDeg]
        omega
      | var x =>
        rw [hgate] at hw₀_big
        dsimp only at hw₀_big
        have hs : maxMonomialDeg ({Finsupp.single x 1} : Finset (TropMonomial Var)) = 1 := by
          simp [maxMonomialDeg]
        omega
      | maxGate u v hu hv =>
        dsimp only
        refine ⟨u, v, hu, hv, ?_⟩
        rw [maxMonomialDeg_union]
        omega
      | plusGate u v hu hv =>
        dsimp only
        refine ⟨u, v, hu, hv, ?_⟩
        exact maxMonomialDeg_mul_le (Γ.belowMask dead u) (Γ.belowMask dead v)
    obtain ⟨u, v, hu, hv, hsum_uv⟩ := hstep
    have hsu := hw₀_min u hu
    have hsv := hw₀_min v hv
    let u₀ : Fin Γ.size :=
      if maxMonomialDeg (Γ.belowMask dead u) ≤ maxMonomialDeg (Γ.belowMask dead v) then v else u
    have hu₀_bounds : maxMonomialDeg (Γ.belowMask dead u₀) ≤ 2 * D / 3 ∧
        D < 3 * maxMonomialDeg (Γ.belowMask dead u₀) := by
      dsimp only [u₀]
      split_ifs with hle
      · refine ⟨hsv, ?_⟩; omega
      · refine ⟨hsu, ?_⟩; omega
    have hu₀_pos : 0 < maxMonomialDeg (Γ.belowMask dead u₀) := by omega
    have hu₀_ne : (Γ.belowMask dead u₀).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hu₀_pos
      simp [maxMonomialDeg] at hu₀_pos
    have hu₀_ndead : u₀ ∉ dead := by
      intro hmem
      rw [TropCircuit.belowMask_eq] at hu₀_ne
      simp [hmem] at hu₀_ne
    obtain ⟨b₀, hb₀, hb₀_deg⟩ := Finset.exists_mem_eq_sup (Γ.belowMask dead u₀) hu₀_ne monomialDeg
    change maxMonomialDeg (Γ.belowMask dead u₀) = monomialDeg b₀ at hb₀_deg
    have hsplit := Γ.belowMask_split dead u₀ Γ.output hu₀_ndead
    have hrect_bal :
        (∀ a ∈ Γ.relAbove dead u₀ Γ.output, D ≤ 3 * monomialDeg a ∧ 3 * monomialDeg a ≤ 2 * D) ∧
        (∀ b ∈ if (Γ.relAbove dead u₀ Γ.output).Nonempty then Γ.belowMask dead u₀ else ∅,
          D ≤ 3 * monomialDeg b ∧ 3 * monomialDeg b ≤ 2 * D) := by
      by_cases hra : (Γ.relAbove dead u₀ Γ.output).Nonempty
      · simp only [hra, ↓reduceIte]
        rcases hra with ⟨a₀, ha₀⟩
        have ha₀b₀ : a₀ + b₀ ∈ Γ.belowMask dead Γ.output := by
          rw [hsplit]
          exact Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
        have hsum₀ : monomialDeg a₀ + monomialDeg b₀ = D := by
          rw [← monomialDeg_add]
          exact hdeg _ ha₀b₀
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · have hab₀ : a + b₀ ∈ Γ.belowMask dead Γ.output := by
            rw [hsplit]
            exact Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b₀, hb₀, rfl⟩)
          have hsum_ab : monomialDeg a + monomialDeg b₀ = D := by
            rw [← monomialDeg_add]
            exact hdeg _ hab₀
          omega
        · have ha₀b : a₀ + b ∈ Γ.belowMask dead Γ.output := by
            rw [hsplit]
            exact Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a₀, ha₀, b, hb, rfl⟩)
          have hsum_a0b : monomialDeg a₀ + monomialDeg b = D := by
            rw [← monomialDeg_add]
            exact hdeg _ ha₀b
          omega
      · have hemp : Γ.relAbove dead u₀ Γ.output = ∅ := Finset.not_nonempty_iff_eq_empty.mp hra
        simp only [hemp]
        simp
    have hrect_eq :
        monomialFinsetMul (Γ.relAbove dead u₀ Γ.output)
          (if (Γ.relAbove dead u₀ Γ.output).Nonempty then Γ.belowMask dead u₀ else ∅) =
        monomialFinsetMul (Γ.relAbove dead u₀ Γ.output) (Γ.belowMask dead u₀) := by
      by_cases hra : (Γ.relAbove dead u₀ Γ.output).Nonempty
      · simp only [hra, ↓reduceIte]
      · have hemp : Γ.relAbove dead u₀ Γ.output = ∅ := Finset.not_nonempty_iff_eq_empty.mp hra
        simp only [hra, ↓reduceIte]
        simp [hemp]
    let g₀ := Γ.relAbove dead u₀ Γ.output
    let h₀ := if (Γ.relAbove dead u₀ Γ.output).Nonempty then Γ.belowMask dead u₀ else ∅
    let dead' := insert u₀ dead
    have hcard' : (Finset.univ \ dead').card = n - 1 := by
      have hsub : Finset.univ \ dead' = (Finset.univ \ dead).erase u₀ := by
        ext z; simp [dead', Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀_ndead⟩),
        hcard]
    have hn_pos : 1 ≤ n := by
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨u₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀_ndead⟩⟩
    have hlt_n : n - 1 < n := by omega
    by_cases hne' : (Γ.belowMask dead' Γ.output).Nonempty
    · have hdeg' : ∀ m ∈ Γ.belowMask dead' Γ.output, monomialDeg m = D :=
        fun m hm => hdeg m (hsplit ▸ Finset.mem_union_right _ hm)
      obtain ⟨r', hr', g', h', heq', hbal'⟩ := ih (n - 1) hlt_n dead' hdeg' hcard' hne'
      refine ⟨r' + 1, by omega, Fin.cons g₀ g', Fin.cons h₀ h', ?_, ?_⟩
      · ext m
        rw [hsplit, ← hrect_eq, heq']
        simp only [g₀, h₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      · intro i
        exact Fin.cases hrect_bal hbal' i
    · have hemp' : Γ.belowMask dead' Γ.output = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
      refine ⟨1, hn_pos, fun _ => g₀, fun _ => h₀, ?_, fun _ => hrect_bal⟩
      rw [hsplit, hemp', Finset.union_empty, ← hrect_eq]
      ext m
      simp [g₀, h₀]

/-- Degree-balanced rectangle decomposition for homogeneous multilinear polynomials of degree
`D ≥ 2`: every monomial `a ∈ g i` and `b ∈ h i` satisfies `D / 3 ≤ deg ≤ 2 D / 3`
(`D ≤ 3 * deg` and `3 * deg ≤ 2 * D`). -/
theorem TropCircuit.degreeBalanced_rect_decomp [DecidableEq Var] {Γ : TropCircuit Var}
    {f : TropPoly Var}
    {D : ℕ} (hcalc : Γ.Calculates f) (hf : f.IsMultilinear)
    (hdeg : ∀ m ∈ f.monomialSet, monomialDeg m = D) (hD : 2 ≤ D) :
    ∃ (r : ℕ) (_ : r ≤ Γ.size) (g h : Fin r → Finset (TropMonomial Var)),
      f.monomialSet = Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
      (∀ i, (∀ a ∈ g i, D ≤ 3 * monomialDeg a ∧ 3 * monomialDeg a ≤ 2 * D) ∧
            (∀ b ∈ h i, D ≤ 3 * monomialDeg b ∧ 3 * monomialDeg b ≤ 2 * D)) := by
  have hequiv := Γ.outputPoly_equiv_of_calculates hcalc hf
  have hset : Γ.belowMask ∅ Γ.output = f.monomialSet := by
    rw [TropCircuit.belowMask_empty]
    exact TropPoly.equiv_iff_monomialSet_eq.mp hequiv
  have hcard : (Finset.univ \ (∅ : Finset (Fin Γ.size))).card = Γ.size := by simp
  have hdeg₀ : ∀ m ∈ Γ.belowMask ∅ Γ.output, monomialDeg m = D := by
    rw [hset]
    exact hdeg
  have hne : (Γ.belowMask ∅ Γ.output).Nonempty := by
    rw [hset]
    exact f.monomialSet_nonempty
  obtain ⟨r, hr, g, h, hdecomp, hbal⟩ :=
    TropCircuit.degreeBalanced_rect_mask_aux hD ∅ hdeg₀ Γ.size hcard hne
  refine ⟨r, hr, g, h, ?_, hbal⟩
  rw [← hset]
  exact hdecomp


/-- Map variables of a tropical gate through `f : Var₁ → Option Var₂`, mapping `none` to
the multiplicative unit `constZero`. -/
@[expose] def TropGate.mapVars {Var₁ Var₂ : Type*} {n : ℕ} {i : Fin n}
    (f : Var₁ → Option Var₂) : TropGate Var₁ n i → TropGate Var₂ n i
  | .constZero => .constZero
  | .var x => match f x with | some y => .var y | none => .constZero
  | .maxGate u v hu hv => .maxGate u v hu hv
  | .plusGate u v hu hv => .plusGate u v hu hv

/-- Map variables of a tropical circuit through `f : Var₁ → Option Var₂` without increasing
circuit size. -/
@[expose] def TropCircuit.mapVars {Var₁ Var₂ : Type*} (Γ : TropCircuit Var₁)
    (f : Var₁ → Option Var₂) : TropCircuit Var₂ where
  size := Γ.size
  size_pos := Γ.size_pos
  gates i := (Γ.gates i).mapVars f
  output := Γ.output

/-- Semantic evaluation of `Γ.mapVars f` at `v` equals `Γ.eval` at `x ↦ (f x).elim 0 v`. -/
theorem TropCircuit.mapVars_eval {Var₁ Var₂ : Type*} (Γ : TropCircuit Var₁)
    (f : Var₁ → Option Var₂) (v : Var₂ → ℝ) :
    (Γ.mapVars f).eval v = Γ.eval (fun x => match f x with | some y => v y | none => 0) := by
  let w : Var₁ → ℝ := fun x => match f x with | some y => v y | none => 0
  have hbelow : ∀ m : ℕ, ∀ node : Fin Γ.size, node.val = m →
      ((Γ.mapVars f).belowPoly node).eval v = (Γ.belowPoly node).eval w := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro node hm
      cases hgate : Γ.gates node with
      | constZero =>
        have hgate' : (Γ.mapVars f).gates node = .constZero := by
          change (Γ.gates node).mapVars f = _; rw [hgate]; rfl
        rw [TropCircuit.belowPoly_constZero hgate, TropCircuit.belowPoly_constZero hgate']
        simp
      | var x =>
        have hgate' : (Γ.mapVars f).gates node = (TropGate.var x).mapVars f := by
          change (Γ.gates node).mapVars f = _; rw [hgate]; rfl
        rw [TropCircuit.belowPoly_var hgate]
        dsimp only [TropGate.mapVars] at hgate'
        cases hfx : f x with
        | none =>
          rw [hfx] at hgate'
          dsimp only at hgate'
          rw [TropCircuit.belowPoly_constZero hgate']
          simp [w, hfx]
        | some y =>
          rw [hfx] at hgate'
          dsimp only at hgate'
          rw [TropCircuit.belowPoly_var hgate']
          simp [w, hfx]
      | maxGate a b ha hb =>
        have hgate' : (Γ.mapVars f).gates node = .maxGate a b ha hb := by
          change (Γ.gates node).mapVars f = _; rw [hgate]; rfl
        rw [TropCircuit.belowPoly_max hgate, TropCircuit.belowPoly_max hgate']
        simp only [TropPoly.eval_add]
        rw [ih a.val (by omega) a rfl, ih b.val (by omega) b rfl]
      | plusGate a b ha hb =>
        have hgate' : (Γ.mapVars f).gates node = .plusGate a b ha hb := by
          change (Γ.gates node).mapVars f = _; rw [hgate]; rfl
        rw [TropCircuit.belowPoly_plus hgate, TropCircuit.belowPoly_plus hgate']
        simp only [TropPoly.eval_mul]
        rw [ih a.val (by omega) a rfl, ih b.val (by omega) b rfl]
  exact hbelow Γ.output.val Γ.output rfl

end Circuits

section ProblemPolynomials

/-- Build a formal `TropPoly Var` as a sum over a nonempty list of monomials. -/
@[expose] noncomputable def TropPoly.ofList {Var : Type*} (ms : List (TropMonomial Var))
    (hne : ms ≠ []) : TropPoly Var :=
  match ms with
  | [] => absurd rfl hne
  | [m] => TropPoly.ofMonomial m
  | m :: m' :: ms'' => .add (TropPoly.ofMonomial m) (TropPoly.ofList (m' :: ms'') (by simp))

/-- Formal tropical polynomial associated to a nonempty finset of monomials `S`. -/
@[expose] noncomputable def TropPoly.ofFinset {Var : Type*}
    (S : Finset (TropMonomial Var)) (hne : S.Nonempty) : TropPoly Var :=
  TropPoly.ofList S.toList (by
    obtain ⟨m, hm⟩ := hne
    exact List.ne_nil_of_mem (Finset.mem_toList.mpr hm))

/-- Notice `TropPoly.ofMonomial` has `monomialSet = {m}`. -/
theorem TropPoly.monomialSet_ofMonomial {Var : Type*} (m : TropMonomial Var) :
    (TropPoly.ofMonomial m).monomialSet = {m} := by
  classical
  have hstep : ∀ (x : Var) (e : ℕ),
      (TropPoly.varPow x e).monomialSet = {Finsupp.single x e} := by
    intro x e
    induction e with
    | zero => simp [TropPoly.varPow, TropPoly.monomialSet]
    | succ e ih =>
      simp only [TropPoly.varPow, TropPoly.monomialSet, ih, Finset.image₂_singleton]
      congr 1
      rw [← Finsupp.single_add]
      congr 1
      omega
  have hfold : ∀ (l : List Var) (acc : TropPoly Var) (M : TropMonomial Var),
      acc.monomialSet = {M} →
      (l.foldl (fun a x => .mul a (TropPoly.varPow x (m x))) acc).monomialSet =
        {M + (l.map fun x => Finsupp.single x (m x)).sum} := by
    intro l
    induction l with
    | nil =>
      intro acc M hacc
      simpa using hacc
    | cons a l ih =>
      intro acc M hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hacc' : (TropPoly.mul acc (TropPoly.varPow a (m a))).monomialSet =
          {M + Finsupp.single a (m a)} := by
        simp only [TropPoly.monomialSet, hacc, hstep a (m a), Finset.image₂_singleton]
      rw [ih _ (M + Finsupp.single a (m a)) hacc']
      congr 1
      abel
  have hres := hfold m.support.toList .constZero 0 (by simp [TropPoly.monomialSet])
  rw [TropPoly.ofMonomial, hres, zero_add]
  have hsum : (m.support.toList.map fun x => Finsupp.single x (m x)).sum = m := by
    rw [← List.sum_toFinset _ m.support.nodup_toList, Finset.toList_toFinset]
    ext x
    rw [Finset.sum_apply']
    by_cases hx : x ∈ m.support
    · rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Ne.symm hyx]
      · intro hnx
        exact absurd hx hnx
    · rw [Finsupp.notMem_support_iff.mp hx]
      symm
      rw [Finset.sum_eq_zero]
      intro y hy
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simp [hyx]
  rw [hsum]

theorem TropPoly.monomialSet_ofList {Var : Type*} [DecidableEq Var]
    (ms : List (TropMonomial Var)) (hne : ms ≠ []) :
    (TropPoly.ofList ms hne).monomialSet = ms.toFinset := by
  match ms with
  | [] => exact absurd rfl hne
  | [m] =>
    simp [TropPoly.ofList, TropPoly.monomialSet_ofMonomial]
  | m :: m' :: ms'' =>
    have ih := TropPoly.monomialSet_ofList (m' :: ms'') (by simp)
    rw [TropPoly.ofList, TropPoly.monomialSet, TropPoly.monomialSet_ofMonomial, ih]
    ext x
    simp

theorem TropPoly.monomialSet_ofFinset {Var : Type*}
    (S : Finset (TropMonomial Var)) (hne : S.Nonempty) :
    (TropPoly.ofFinset S hne).monomialSet = S := by
  classical
  rw [TropPoly.ofFinset, TropPoly.monomialSet_ofList]
  ext m
  simp

theorem TropPoly.isMultilinear_ofFinset_finsetMonomial {Var : Type*} [DecidableEq Var]
    (F : Finset (Finset Var)) (hne : F.Nonempty) :
    (TropPoly.ofFinset (F.image finsetMonomial) (hne.image _)).IsMultilinear := by
  intro m hm
  rw [TropPoly.monomialSet_ofFinset] at hm
  rcases Finset.mem_image.mp hm with ⟨S, _, rfl⟩
  exact isMultilinear_finsetMonomial S

end ProblemPolynomials

end Cslib.Circuits.Tropical

