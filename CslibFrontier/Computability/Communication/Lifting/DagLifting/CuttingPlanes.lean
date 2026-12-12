/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Positivity

/-!
# Lifted CNFs and Unrestricted-Weight Cutting Planes Lower Bounds

Defines the clause-by-clause binary-encoded lifted formula `liftedCNF φ b` (encoding `φ ∘ Ind_{2^b}`
over `(Fin n × Fin b) ⊕ (Fin n × Fin (2 ^ b))`) and shows that every arbitrary-weight semantic
Cutting Planes refutation (`IsSemanticRefutation` over `Ineq`) of `(liftedCNF φ b).toIneqs` yields
a binary `TriangleDag` of the same size solving `CnfSearch φ (2 ^ b)`
(`exists_triangleDag_of_isSemanticRefutation_ineq`). Combining this with the GGKS DAG-like lifting
theorem yields exponential size lower bounds for both unrestricted-weight semantic Cutting Planes
(`two_pow_lt_of_isSemanticRefutation_liftedCNF`) and syntactic Cutting Planes
(`two_pow_lt_of_cuttingPlanes_refutableInSize_liftedCNF`) [GargGoosKamathSokolov2020].

## Main definitions

* `Cslib.Communication.Lifting.liftedVar`: variable namespace
  `(Fin n × Fin b) ⊕ (Fin n × Fin (2 ^ b))`.
* `Cslib.Communication.Lifting.aliceAssign`, `Cslib.Communication.Lifting.bobAssign`: binary
  encodings of Alice's pointers and Bob's block tables.
* `Cslib.Communication.Lifting.liftedClause`, `Cslib.Communication.Lifting.liftedCNF`: clause and
  formula expansions of `φ ∘ Ind_{2 ^ b}`.

## Main results

* `Cslib.Communication.Lifting.mem_liftedCNF_iff`,
  `Cslib.Communication.Lifting.liftedCNF_length_le`,
  `Cslib.Communication.Lifting.two_pow_le_liftedCNF_length_of_exists_nonempty`: clause membership
  and upper/lower length bounds for `liftedCNF`.
* `Cslib.Communication.Lifting.liftedClause_eval_iff`,
  `Cslib.Communication.Lifting.liftedCNF_eval_iff`,
  `Cslib.Communication.Lifting.liftedCNF_not_satisfiable`: semantic correspondence with `φ` and
  preservation of unsatisfiability.
* `Cslib.Communication.Lifting.exists_triangleDag_of_isSemanticRefutation_ineq`: compilation from
  unrestricted-weight semantic Cutting Planes refutations to binary `TriangleDag`.
* `Cslib.Communication.Lifting.two_pow_lt_of_isSemanticRefutation_liftedCNF` and
  `Cslib.Communication.Lifting.two_pow_lt_of_cuttingPlanes_refutableInSize_liftedCNF`: exponential
  semantic and syntactic Cutting Planes size lower bounds from Duplicator strategy width.

## Implementation notes

Any integer linear inequality `J : Ineq (X ⊕ Y)` splits additively across `X` and `Y`
(`exists_weights_not_holds_iff`), so `¬ J.Holds (Sum.elim x y)` is literally a triangle condition
`lhsX x < rhsY y`. Syntactic `CuttingPlanes.IsProof` lists store derivations in reverse order
(head is last derived); we index them chronologically via the term-mode helper `revLine` to build
an `IsSemanticDerivation` without repeated index-bound proof terms.

## References

* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
-/

public section

namespace Cslib.Communication.Lifting

open Cslib Cslib.BitString Cslib.Logic.PL
open Finset

/-! ### Binary-encoded lifted CNFs -/

section LiftedCNF

private theorem eq_of_testBit_fin_eq {b : ℕ} {a₁ a₂ : Fin (2 ^ b)}
    (h : ∀ j : Fin b, a₁.val.testBit j.val = a₂.val.testBit j.val) : a₁ = a₂ :=
  (BitString.equivFin b).symm.injective
    (funext fun j => by simpa [BitString.equivFin_symm_apply] using h j)

private def allMaps : (k m : ℕ) → List (Fin k → Fin m)
  | 0, _ => [Fin.elim0]
  | k + 1, m => (List.finRange m).flatMap fun a => (allMaps k m).map fun f => Fin.cons a f

private theorem length_allMaps (k m : ℕ) : (allMaps k m).length = m ^ k := by
  induction k with
  | zero => simp [allMaps]
  | succ k ih =>
    simp [allMaps, List.length_flatMap, ih, pow_succ']

private theorem mem_allMaps : ∀ {k m : ℕ} (f : Fin k → Fin m), f ∈ allMaps k m
  | 0, _, f => by simp [allMaps, Subsingleton.elim f Fin.elim0]
  | k + 1, m, f => by
    simp only [allMaps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨f 0, Fin.tail f, mem_allMaps _, Fin.cons_self_tail f⟩

/-- Variable namespace `(Fin n × Fin b) ⊕ (Fin n × Fin (2 ^ b))` for the binary-encoded lifted
formula `liftedCNF φ b`. -/
abbrev liftedVar (n b : ℕ) : Type :=
  (Fin n × Fin b) ⊕ (Fin n × Fin (2 ^ b))

/-- Alice's binary-encoded assignment to the `(n × b)` pointer variables of `liftedVar n b`. -/
@[expose] def aliceAssign {n b : ℕ} (x : Fin n → Fin (2 ^ b)) : (Fin n × Fin b) → Bool :=
  fun p => (x p.1).val.testBit p.2.val

/-- Bob's assignment to the `(n × 2 ^ b)` block table variables of `liftedVar n b`. -/
@[expose] def bobAssign {n b : ℕ} (y : Fin n → Fin (2 ^ b) → Bool) :
    (Fin n × Fin (2 ^ b)) → Bool :=
  fun p => y p.1 p.2

/-- A single lifted clause of `c ∈ φ` under assignment `f` to `vs = (c.map Prod.fst).dedup`. -/
@[expose] def liftedClause {n b : ℕ} (c : Clause (Fin n))
    (f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b)) : Clause (liftedVar n b) :=
  let vs := (c.map Prod.fst).dedup
  ((List.finRange vs.length).flatMap fun i =>
    (List.finRange b).map fun j => (Sum.inl (vs[i], j), !((f i).val.testBit j.val))) ++
  c.map fun l =>
    (Sum.inr (l.1, if h : l.1 ∈ vs then
      f ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 h⟩ else ⟨0, by positivity⟩), l.2)

/-- Clause-by-clause binary gadget composition `φ ∘ Ind_{2 ^ b}`: each clause `c ∈ φ` expands over
all assignments to its variables into `(2 ^ b) ^ |(vars c)|` clauses over `liftedVar n b`. -/
def liftedCNF {n : ℕ} (φ : CNF (Fin n)) (b : ℕ) : CNF (liftedVar n b) :=
  φ.flatMap fun c =>
    (allMaps (c.map Prod.fst).dedup.length (2 ^ b)).map (liftedClause c)

/-- Membership in `liftedCNF φ b` characterizes the expanded clauses `liftedClause c f` over
clauses `c ∈ φ` and assignments `f` to `(c.map Prod.fst).dedup`. -/
theorem mem_liftedCNF_iff {n b : ℕ} {φ : CNF (Fin n)} {c' : Clause (liftedVar n b)} :
    c' ∈ liftedCNF φ b ↔
      ∃ c ∈ φ, ∃ f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b),
        c' = liftedClause c f := by
  simp only [liftedCNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, f, -, rfl⟩
    exact ⟨c, hc, f, rfl⟩
  · rintro ⟨c, hc, f, rfl⟩
    exact ⟨c, hc, f, mem_allMaps f, rfl⟩

theorem liftedCNF_length_le {n : ℕ} (φ : CNF (Fin n)) (b W : ℕ)
    (hW : ∀ c ∈ φ, c.length ≤ W) :
    (liftedCNF φ b).length ≤ φ.length * (2 ^ b) ^ W := by
  classical
  simp only [liftedCNF, List.length_flatMap, List.length_map, length_allMaps]
  have hterm : ∀ c ∈ φ, (2 ^ b) ^ (c.map Prod.fst).dedup.length ≤ (2 ^ b) ^ W := by
    intro c hc
    refine Nat.pow_le_pow_right (by positivity) ?_
    exact le_trans (List.dedup_sublist (l := c.map Prod.fst)).length_le
      (by simpa only [List.length_map] using hW c hc)
  have hsum : ∀ (φ' : CNF (Fin n)),
      (∀ c ∈ φ', (2 ^ b) ^ (c.map Prod.fst).dedup.length ≤ (2 ^ b) ^ W) →
        (φ'.map fun c => (2 ^ b) ^ (c.map Prod.fst).dedup.length).sum ≤
          φ'.length * (2 ^ b) ^ W := by
    intro φ'
    induction φ' with
    | nil =>
      intro _
      simp
    | cons c cs ih =>
      intro hcs
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [add_comm (cs.length * (2 ^ b) ^ W) ((2 ^ b) ^ W)]
      exact Nat.add_le_add (hcs c List.mem_cons_self)
        (ih fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
  exact hsum φ hterm

/-- Lower bound on `(liftedCNF φ b).length` whenever `φ` contains a nonempty clause. -/
theorem two_pow_le_liftedCNF_length_of_exists_nonempty {n b : ℕ} {φ : CNF (Fin n)}
    (hc : ∃ c ∈ φ, c ≠ []) :
    2 ^ b ≤ (liftedCNF φ b).length := by
  classical
  obtain ⟨c, hc_mem, hc_ne⟩ := hc
  obtain ⟨l, ls, hcls⟩ := List.exists_cons_of_ne_nil hc_ne
  have hpos : 1 ≤ (c.map Prod.fst).dedup.length := by
    have hmem : l.1 ∈ (c.map Prod.fst).dedup := by
      rw [List.mem_dedup, List.mem_map]
      refine ⟨l, ?_, rfl⟩
      rw [hcls]
      simp
    exact List.length_pos_of_mem hmem
  have hpow : 2 ^ b ≤ (2 ^ b) ^ (c.map Prod.fst).dedup.length := by
    calc 2 ^ b = (2 ^ b) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ b) ^ (c.map Prod.fst).dedup.length := Nat.pow_le_pow_right (by positivity) hpos
  simp only [liftedCNF, List.length_flatMap, List.length_map, length_allMaps]
  exact hpow.trans (List.le_sum_of_mem (List.mem_map_of_mem hc_mem))

private theorem liftedClause_alice_eval_iff {n b : ℕ} (c : Clause (Fin n))
    (f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b))
    (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool) :
    (∀ i : Fin (c.map Prod.fst).dedup.length, ∀ j : Fin b,
      Literal.eval (Sum.elim (aliceAssign x) (bobAssign y))
        (Sum.inl ((c.map Prod.fst).dedup[i], j), !((f i).val.testBit j.val)) = false) ↔
      ∀ i : Fin (c.map Prod.fst).dedup.length, x (c.map Prod.fst).dedup[i] = f i := by
  constructor
  · intro h i
    refine eq_of_testBit_fin_eq fun j => ?_
    have hj := h i j
    simp only [Literal.eval, Sum.elim_inl, aliceAssign] at hj
    cases hx : (x (c.map Prod.fst).dedup[i]).val.testBit j.val <;>
      cases hf : (f i).val.testBit j.val <;> simp_all
  · intro h i j
    simp only [Literal.eval, Sum.elim_inl, aliceAssign, h i]
    cases (f i).val.testBit j.val <;> rfl

private theorem liftedClause_eval_false_mp {n b : ℕ} (c : Clause (Fin n))
    (f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b))
    (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool)
    (heval : (liftedClause c f).eval (Sum.elim (aliceAssign x) (bobAssign y)) = false) :
    (∀ i : Fin (c.map Prod.fst).dedup.length,
      x (c.map Prod.fst).dedup[i] = f i) ∧ c.eval (ind x y) = false := by
  classical
  let vs := (c.map Prod.fst).dedup
  let σ := Sum.elim (aliceAssign x) (bobAssign y)
  have hall : ∀ l ∈ liftedClause c f, Literal.eval σ l = false := fun l hl => by
    by_contra hnt
    have ht : Literal.eval σ l = true := by cases h' : Literal.eval σ l <;> simp_all
    have hct : (liftedClause c f).eval σ = true :=
      (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, (Literal.eval_eq_true_iff _ _).1 ht⟩
    rw [hct] at heval
    contradiction
  have hxEq : ∀ i : Fin vs.length, x vs[i] = f i :=
    (liftedClause_alice_eval_iff c f x y).1 fun i j => by
      refine hall _ ?_
      dsimp only [liftedClause]
      refine List.mem_append_left _ ?_
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, rfl⟩
  refine ⟨hxEq, ?_⟩
  by_contra hc_true
  have hct : c.eval (ind x y) = true := by cases h' : c.eval (ind x y) <;> simp_all
  obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff _ _).1 hct
  have hmem : l.1 ∈ vs := List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
  have hfl : f ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩ = x l.1 := by
    have hi := (hxEq ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩).symm
    simpa [List.getElem_idxOf] using hi
  have hmem_l : (Sum.inr (l.1, f ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩), l.2) ∈
      liftedClause c f := by
    dsimp only [liftedClause]
    refine List.mem_append_right _ (List.mem_map.2 ⟨l, hl, ?_⟩)
    split_ifs with h
    · rfl
    · exact absurd hmem h
  have hl_false := hall _ hmem_l
  simp only [Literal.eval, σ, Sum.elim_inr, bobAssign, hfl] at hl_false
  have hl_true : (y l.1 (x l.1) == l.2) = true := by
    simp only [ind_apply] at hlv
    simp [hlv]
  rw [hl_true] at hl_false
  contradiction

theorem liftedClause_eval_iff {n b : ℕ} (c : Clause (Fin n))
    (f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b))
    (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool) :
    (liftedClause c f).eval (Sum.elim (aliceAssign x) (bobAssign y)) = false ↔
      (∀ i : Fin (c.map Prod.fst).dedup.length,
        x (c.map Prod.fst).dedup[i] = f i) ∧ c.eval (ind x y) = false := by
  classical
  refine ⟨liftedClause_eval_false_mp c f x y, ?_⟩
  let vs := (c.map Prod.fst).dedup
  let σ := Sum.elim (aliceAssign x) (bobAssign y)
  rintro ⟨hxEq, hc_false⟩
  by_contra hne
  have hct : (liftedClause c f).eval σ = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨lit, hlit, hlit_eq⟩ := (Clause.eval_eq_true_iff _ _).1 hct
  dsimp only [liftedClause] at hlit
  rcases List.mem_append.1 hlit with hL | hR
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hL
    obtain ⟨i, j, rfl⟩ := hL
    have hf := (liftedClause_alice_eval_iff c f x y).2 hxEq i j
    have ht : Literal.eval σ (Sum.inl (vs[i], j), !((f i).val.testBit j.val)) = true :=
      (Literal.eval_eq_true_iff _ _).2 hlit_eq
    rw [ht] at hf
    contradiction
  · simp only [List.mem_map] at hR
    obtain ⟨l, hl, rfl⟩ := hR
    have hmem : l.1 ∈ vs := List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
    have hfl : f ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩ = x l.1 := by
      have hi := (hxEq ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩).symm
      simpa [vs, List.getElem_idxOf] using hi
    have hlit_eq' : y l.1 (x l.1) = l.2 := by
      simpa only [vs, σ, Sum.elim_inr, bobAssign, hmem, ↓reduceDIte, hfl] using hlit_eq
    have hct' : c.eval (ind x y) = true :=
      (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, by simpa [ind_apply] using hlit_eq'⟩
    rw [hct'] at hc_false
    contradiction

theorem liftedCNF_eval_iff {n b : ℕ} (φ : CNF (Fin n))
    (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool) :
    (liftedCNF φ b).eval (Sum.elim (aliceAssign x) (bobAssign y)) = true ↔
      φ.eval (ind x y) = true := by
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [liftedCNF, List.mem_flatMap, List.mem_map]
  constructor
  · intro h c hc
    let vs := (c.map Prod.fst).dedup
    let f : Fin vs.length → Fin (2 ^ b) := fun i => x vs[i]
    have hcl := h (liftedClause c f) ⟨c, hc, f, mem_allMaps f, rfl⟩
    by_contra hcf
    have hcf' : c.eval (ind x y) = false := by cases hc' : c.eval (ind x y) <;> simp_all
    have hfalse := (liftedClause_eval_iff c f x y).2 ⟨fun _ => rfl, hcf'⟩
    rw [hcl] at hfalse
    contradiction
  · rintro h cl ⟨c, hc, f, _, rfl⟩
    by_contra hclf
    have hclf' : (liftedClause c f).eval (Sum.elim (aliceAssign x) (bobAssign y)) = false := by
      cases hc' : (liftedClause c f).eval (Sum.elim (aliceAssign x) (bobAssign y)) <;> simp_all
    have hbad := (liftedClause_eval_iff c f x y).1 hclf'
    rw [h c hc] at hbad
    exact absurd hbad.2 (by decide)

/-- Lifting an unsatisfiable CNF preserves unsatisfiability under the binary-encoded index
gadget `liftedCNF`. -/
theorem liftedCNF_not_satisfiable {n b : ℕ} {φ : CNF (Fin n)} (hunsat : ¬ φ.Satisfiable) :
    ¬ (liftedCNF φ b).Satisfiable := by
  rintro ⟨σ, hσ⟩
  let x : Fin n → Fin (2 ^ b) := fun i => BitString.equivFin b fun j => σ (.inl (i, j))
  let y : Fin n → Fin (2 ^ b) → Bool := fun i v => σ (.inr (i, v))
  have hσeq : Sum.elim (aliceAssign x) (bobAssign y) = σ := by
    funext w
    cases w with
    | inl p => exact BitString.testBit_equivFin (fun j => σ (.inl (p.1, j))) p.2
    | inr p => rfl
  have heval : (liftedCNF φ b).eval (Sum.elim (aliceAssign x) (bobAssign y)) = true := by
    rw [hσeq]
    exact hσ
  exact hunsat ⟨ind x y, (liftedCNF_eval_iff φ x y).1 heval⟩

end LiftedCNF

/-! ### Semantic and syntactic Cutting Planes lower bounds -/

section CuttingPlanesRefutations

private theorem exists_weights_not_holds_iff {X Y : Type*} [Finite X] [Finite Y]
    (J : Ineq (X ⊕ Y)) :
    ∃ (a : (X → Bool) → ℤ) (b : (Y → Bool) → ℤ),
      ∀ x y, a x < b y ↔ ¬ J.Holds (Sum.elim x y) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine ⟨fun x => ∑ u : X, J.coeff (.inl u) * (x u).toInt,
          fun y => J.bound - ∑ w : Y, J.coeff (.inr w) * (y w).toInt, fun x y => ?_⟩
  have hs : J.lhs (Sum.elim x y) =
      (∑ u : X, J.coeff (.inl u) * (x u).toInt) +
      (∑ w : Y, J.coeff (.inr w) * (y w).toInt) := by
    rw [Ineq.lhs_eq_sum]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [Ineq.Holds, hs, not_le]
  omega

private theorem isSemanticRefutation_ineq_step {X Y : Type*}
    [DecidableEq X] [DecidableEq Y] {φ : CNF (X ⊕ Y)} {k : ℕ}
    {D : Fin k → Set ((X ⊕ Y) → Bool)} {I : Fin k → Ineq (X ⊕ Y)}
    (hderiv : IsSemanticDerivation ((fun J : Ineq (X ⊕ Y) => {σ | J.Holds σ}) '' φ.toIneqs) D)
    (hI : ∀ j, D j = {σ | (I j).Holds σ})
    {lhsX : Fin k → (X → Bool) → ℤ} {rhsY : Fin k → (Y → Bool) → ℤ}
    (hlt_iff : ∀ j x y, lhsX j x < rhsY j y ↔ ¬ (I j).Holds (Sum.elim x y))
    (c₀ : Clause (X ⊕ Y)) (j : Fin k) :
    (∃ c, ∀ x y, lhsX j x < rhsY j y → c ∈ φ ∧ c.eval (Sum.elim x y) = false) ∨
      ∃ i₁ i₂ : Fin j.val, ∀ x y, lhsX j x < rhsY j y →
        lhsX (Fin.castLE j.isLt.le i₁) x < rhsY (Fin.castLE j.isLt.le i₁) y ∨
        lhsX (Fin.castLE j.isLt.le i₂) x < rhsY (Fin.castLE j.isLt.le i₂) y := by
  rcases hderiv j with hinit | huniv | ⟨i₁, i₂, hi₁, hi₂, hsub⟩
  · obtain ⟨_, ⟨c, hc, rfl⟩, hJeq⟩ := hinit
    refine .inl ⟨c, fun x y hlt => ⟨hc, ?_⟩⟩
    rw [hlt_iff] at hlt
    have hnotMem : Sum.elim x y ∉ D j := by
      rw [hI]
      exact hlt
    rw [← hJeq] at hnotMem
    change ¬ c.toIneq.Holds (Sum.elim x y) at hnotMem
    rw [Clause.holds_toIneq_iff] at hnotMem
    cases hc' : c.eval (Sum.elim x y)
    · rfl
    · exact absurd hc' hnotMem
  · refine .inl ⟨c₀, fun x y hlt => ?_⟩
    exfalso
    rw [hlt_iff] at hlt
    apply hlt
    change Sum.elim x y ∈ {σ | (I j).Holds σ}
    rw [← hI j, huniv]
    trivial
  · refine .inr ⟨⟨i₁.val, hi₁⟩, ⟨i₂.val, hi₂⟩, fun x y hlt => ?_⟩
    rw [hlt_iff] at hlt
    by_contra hboth
    push Not at hboth
    have h₁ : (I i₁).Holds (Sum.elim x y) := by
      by_contra hn
      exact absurd ((hlt_iff i₁ x y).2 hn) (not_lt_of_ge hboth.1)
    have h₂ : (I i₂).Holds (Sum.elim x y) := by
      by_contra hn
      exact absurd ((hlt_iff i₂ x y).2 hn) (not_lt_of_ge hboth.2)
    have hmem₁ : Sum.elim x y ∈ D i₁ := by
      rw [hI]
      exact h₁
    have hmem₂ : Sum.elim x y ∈ D i₂ := by
      rw [hI]
      exact h₂
    have hm : Sum.elim x y ∈ D j := hsub ⟨hmem₁, hmem₂⟩
    rw [hI] at hm
    exact hlt hm

private theorem exists_triangleDag_search_of_isSemanticRefutation_ineq {X Y : Type*}
    [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y] {φ : CNF (X ⊕ Y)} {k : ℕ}
    {D : Fin k → Set ((X ⊕ Y) → Bool)} {I : Fin k → Ineq (X ⊕ Y)}
    (hD : IsSemanticRefutation ((fun J : Ineq (X ⊕ Y) => {σ | J.Holds σ}) '' φ.toIneqs) D)
    (hI : ∀ j, D j = {σ | (I j).Holds σ}) :
    Nonempty (TriangleDag (fun (x : X → Bool) (y : Y → Bool) c =>
      c ∈ φ ∧ c.eval (Sum.elim x y) = false) k) := by
  have hunsat : ¬ φ.Satisfiable := by
    rintro ⟨σ, hσ⟩
    refine hD.not_exists_forall_mem ⟨σ, ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    exact (CNF.holds_toIneqs_iff σ φ).2 hσ J hJ
  have hne : φ ≠ [] := by
    intro h0
    subst h0
    exact hunsat ⟨fun _ => false, rfl⟩
  let c₀ : Clause (X ⊕ Y) := φ.head hne
  obtain ⟨hderiv, root, hrootEmpty⟩ := hD
  let wPair (j : Fin k) := exists_weights_not_holds_iff (I j)
  let lhsX : Fin k → (X → Bool) → ℤ := fun j => (wPair j).choose
  let rhsY : Fin k → (Y → Bool) → ℤ := fun j => (wPair j).choose_spec.choose
  have hlt_iff : ∀ j x y, lhsX j x < rhsY j y ↔ ¬ (I j).Holds (Sum.elim x y) :=
    fun j => (wPair j).choose_spec.choose_spec
  refine ⟨⟨lhsX, rhsY, root, ?_, isSemanticRefutation_ineq_step hderiv hI hlt_iff c₀⟩⟩
  intro x y
  rw [hlt_iff]
  intro holds
  have hm : Sum.elim x y ∈ D root := by
    rw [hI]
    exact holds
  rw [hrootEmpty] at hm
  exact hm

/-- Every `k`-line semantic refutation (`IsSemanticRefutation`) of
`(fun I => {σ | I.Holds σ}) '' (liftedCNF φ b).toIneqs` whose lines are arbitrary-weight integer
inequalities `I : Fin k → Ineq (liftedVar n b)` yields a binary `TriangleDag` of size `k` solving
`CnfSearch φ (2 ^ b)`. -/
theorem exists_triangleDag_of_isSemanticRefutation_ineq {n b k : ℕ} {φ : CNF (Fin n)}
    {D : Fin k → Set (liftedVar n b → Bool)} {I : Fin k → Ineq (liftedVar n b)}
    (hD : IsSemanticRefutation
      ((fun J : Ineq (liftedVar n b) => {σ | J.Holds σ}) '' (liftedCNF φ b).toIneqs) D)
    (hI : ∀ j, D j = {σ | (I j).Holds σ}) :
    Nonempty (TriangleDag (CnfSearch φ (2 ^ b)) k) := by
  classical
  have hunsat : ¬ φ.Satisfiable := by
    rintro ⟨σ, hσ⟩
    let x : Fin n → Fin (2 ^ b) := fun _ => ⟨0, Nat.two_pow_pos b⟩
    let y : Fin n → Fin (2 ^ b) → Bool := fun i _ => σ i
    have hind : ind x y = σ := funext fun _ => rfl
    have hlifted : (liftedCNF φ b).eval (Sum.elim (aliceAssign x) (bobAssign y)) = true :=
      (liftedCNF_eval_iff φ x y).2 (hind.symm ▸ hσ)
    refine hD.not_exists_forall_mem ⟨Sum.elim (aliceAssign x) (bobAssign y), ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    exact (CNF.holds_toIneqs_iff _ _).2 hlifted J hJ
  obtain ⟨TD⟩ := exists_triangleDag_search_of_isSemanticRefutation_ineq hD hI
  have hnonempty_φ : φ ≠ [] := by
    intro h0
    subst h0
    exact hunsat ⟨fun _ => false, rfl⟩
  let c₀ : Clause (Fin n) := φ.head hnonempty_φ
  refine ⟨{
    aliceWeight := fun v x => TD.aliceWeight v (aliceAssign x)
    bobWeight := fun v y => TD.bobWeight v (bobAssign y)
    root := TD.root
    rootUniv := fun x y => TD.rootUniv (aliceAssign x) (bobAssign y)
    step := fun v => ?_
  }⟩
  rcases TD.step v with ⟨c', hc'⟩ | ⟨i₁, i₂, hi⟩
  · by_cases hne : ∃ x y, TD.aliceWeight v (aliceAssign x) < TD.bobWeight v (bobAssign y)
    · obtain ⟨x₀, y₀, hlt₀⟩ := hne
      obtain ⟨c, hcφ, f, rfl⟩ := mem_liftedCNF_iff.1 (hc' (aliceAssign x₀) (bobAssign y₀) hlt₀).1
      exact .inl ⟨c, fun x y hlt => ⟨hcφ,
        ((liftedClause_eval_iff c f x y).1 (hc' (aliceAssign x) (bobAssign y) hlt).2).2⟩⟩
    · exact .inl ⟨c₀, fun x y hlt => False.elim (hne ⟨x, y, hlt⟩)⟩
  · exact .inr ⟨i₁, i₂, fun x y hlt => hi (aliceAssign x) (bobAssign y) hlt⟩

/-- Exponential size lower bound for arbitrary-weight semantic Cutting Planes refutations of
`liftedCNF φ (1000 * ⌈log₂ n⌉)`. -/
theorem two_pow_lt_of_isSemanticRefutation_liftedCNF {n w₀ d cWidth k : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    {D : Fin k → Set (liftedVar n (1000 * Nat.clog 2 n) → Bool)}
    {I : Fin k → Ineq (liftedVar n (1000 * Nat.clog 2 n))}
    (hD : IsSemanticRefutation
      ((fun J : Ineq _ => {σ | J.Holds σ}) '' (liftedCNF φ (1000 * Nat.clog 2 n)).toIneqs) D)
    (hI : ∀ j, D j = {σ | (I j).Holds σ}) :
    2 ^ (Nat.clog 2 n * d) < k := by
  obtain ⟨TD⟩ := exists_triangleDag_of_isSemanticRefutation_ineq hD hI
  exact two_pow_lt_triangleDag_of_duplicatorStrategy S hn2 hd1 hd hdc hcw TD

/-- Index a reverse-chronological Cutting Planes proof list in forward derivation order. -/
private def revLine {V : Type*} (ls : List (Ineq V)) (j : Fin ls.length) : Ineq V :=
  ls.reverse[j.val]'(ls.length_reverse.symm ▸ j.isLt)

private theorem revLine_cons_lt {V : Type*} (head : Ineq V) (ls : List (Ineq V))
    (j : Fin ls.length) :
    revLine (head :: ls) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = revLine ls j := by
  simp only [revLine, List.reverse_cons]
  exact List.getElem_append_left (ls.length_reverse.symm ▸ j.isLt)

private theorem revLine_cons_last {V : Type*} (head : Ineq V) (ls : List (Ineq V))
    (j : Fin (head :: ls).length) (hj : j.val = ls.length) :
    revLine (head :: ls) j = head := by
  have hj' : j.val = ls.reverse.length := by rw [hj, List.length_reverse]
  simp [revLine, List.reverse_cons, hj']

private theorem cuttingPlanes_step_derivation {V : Type*} {Γ : Set (Ineq V)}
    {ls : List (Ineq V)} {head : Ineq V}
    (ih : IsSemanticDerivation ((fun J : Ineq V => {σ | J.Holds σ}) '' Γ)
      (fun j : Fin ls.length => {σ | (revLine ls j).Holds σ}))
    (hhead :
      ({σ | head.Holds σ} ∈ (fun J : Ineq V => {σ | J.Holds σ}) '' Γ) ∨
      ({σ | head.Holds σ} = Set.univ) ∨
      ∃ i₁ i₂ : Fin ls.length,
        {σ | (revLine ls i₁).Holds σ} ∩ {σ | (revLine ls i₂).Holds σ} ⊆
          {σ | head.Holds σ}) :
    IsSemanticDerivation ((fun J : Ineq V => {σ | J.Holds σ}) '' Γ)
      (fun j : Fin (head :: ls).length => {σ | (revLine (head :: ls) j).Holds σ}) := by
  intro j
  dsimp only
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 j.isLt) with hj | hj
  · have hlen : ls.length < (head :: ls).length := by simp
    have hgetj : revLine (head :: ls) j = revLine ls ⟨j.val, hj⟩ :=
      revLine_cons_lt head ls ⟨j.val, hj⟩
    rcases ih ⟨j.val, hj⟩ with hinit | huniv | ⟨i₁, i₂, hi₁, hi₂, hsub⟩
    · left
      dsimp only at hinit
      rwa [hgetj]
    · right
      left
      dsimp only at huniv
      rwa [hgetj]
    · refine .inr (.inr ⟨⟨i₁.val, i₁.isLt.trans hlen⟩, ⟨i₂.val, i₂.isLt.trans hlen⟩, hi₁, hi₂, ?_⟩)
      dsimp only at hsub
      rw [hgetj, revLine_cons_lt head ls i₁, revLine_cons_lt head ls i₂]
      exact hsub
  · have hlast : revLine (head :: ls) j = head := revLine_cons_last head ls j hj
    rcases hhead with hinit | huniv | ⟨i₁, i₂, hsub⟩
    · left
      rwa [hlast]
    · right
      left
      rwa [hlast]
    · have hlen : ls.length < (head :: ls).length := by simp
      refine .inr (.inr ⟨⟨i₁.val, i₁.isLt.trans hlen⟩, ⟨i₂.val, i₂.isLt.trans hlen⟩,
        Fin.mk_lt_mk.2 (Nat.lt_of_lt_of_eq i₁.isLt hj.symm),
        Fin.mk_lt_mk.2 (Nat.lt_of_lt_of_eq i₂.isLt hj.symm), ?_⟩)
      rw [hlast, revLine_cons_lt head ls i₁, revLine_cons_lt head ls i₂]
      exact hsub

private theorem cuttingPlanes_isProof_derivation {V : Type*} {Γ : Set (Ineq V)}
    {ls : List (Ineq V)} (h : CuttingPlanes.IsProof Γ ls) :
    IsSemanticDerivation ((fun J : Ineq V => {σ | J.Holds σ}) '' Γ)
      (fun j : Fin ls.length => {σ | (revLine ls j).Holds σ}) := by
  induction h with
  | nil =>
    intro j
    exact j.elim0
  | hyp _ hΓ ih => exact cuttingPlanes_step_derivation ih (.inl ⟨_, hΓ, rfl⟩)
  | nonneg _ v ih =>
    exact cuttingPlanes_step_derivation ih
      (.inr (.inl (Set.eq_univ_of_forall fun σ => Ineq.holds_nonneg σ v)))
  | leOne _ v ih =>
    exact cuttingPlanes_step_derivation ih
      (.inr (.inl (Set.eq_univ_of_forall fun σ => Ineq.holds_leOne σ v)))
  | @add ls I J _ hI hJ ih =>
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hI)
    obtain ⟨i₂, hi₂, hi₂_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hJ)
    have hi₁' : i₁ < ls.length := ls.length_reverse ▸ hi₁
    have hi₂' : i₂ < ls.length := ls.length_reverse ▸ hi₂
    refine cuttingPlanes_step_derivation ih
      (.inr (.inr ⟨⟨i₁, hi₁'⟩, ⟨i₂, hi₂'⟩, fun σ ⟨h1, h2⟩ => ?_⟩))
    change (ls.reverse[i₁]).Holds σ at h1
    change (ls.reverse[i₂]).Holds σ at h2
    rw [hi₁_eq] at h1
    rw [hi₂_eq] at h2
    exact Ineq.Holds.add h1 h2
  | @smul ls I _ c _ hI ih =>
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hI)
    have hi₁' : i₁ < ls.length := ls.length_reverse ▸ hi₁
    refine cuttingPlanes_step_derivation ih
      (.inr (.inr ⟨⟨i₁, hi₁'⟩, ⟨i₁, hi₁'⟩, fun σ ⟨h1, _⟩ => ?_⟩))
    exact Ineq.Holds.nsmul c (hi₁_eq ▸ h1)
  | @div ls I _ c _ hdvd hI ih =>
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hI)
    have hi₁' : i₁ < ls.length := ls.length_reverse ▸ hi₁
    refine cuttingPlanes_step_derivation ih
      (.inr (.inr ⟨⟨i₁, hi₁'⟩, ⟨i₁, hi₁'⟩, fun σ ⟨h1, _⟩ => ?_⟩))
    exact Ineq.Holds.div hdvd (hi₁_eq ▸ h1)

/-- Exponential size lower bound for syntactic Cutting Planes refutations
(`CuttingPlanes.RefutableInSize`) of `liftedCNF φ (1000 * ⌈log₂ n⌉)`. -/
theorem two_pow_lt_of_cuttingPlanes_refutableInSize_liftedCNF {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (href : CuttingPlanes.RefutableInSize (liftedCNF φ (1000 * Nat.clog 2 n)).toIneqs s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  obtain ⟨ls, hproof, hcontra, hlen⟩ := href
  obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hcontra)
  let root : Fin ls.length := ⟨r, ls.length_reverse ▸ hr⟩
  have hroot_empty : ({σ | (revLine ls root).Holds σ} :
      Set (liftedVar n (1000 * Nat.clog 2 n) → Bool)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ => ?_
    change ¬ (ls.reverse[r]).Holds σ
    rw [hr_eq]
    exact Ineq.not_holds_contra σ
  have hlt := two_pow_lt_of_isSemanticRefutation_liftedCNF S hn2 hd1 hd hdc hcw
    (D := fun j : Fin ls.length => {σ | (revLine ls j).Holds σ})
    (I := revLine ls)
    ⟨cuttingPlanes_isProof_derivation hproof, root, hroot_empty⟩
    (fun _ => rfl)
  exact lt_of_lt_of_le hlt hlen

end CuttingPlanesRefutations

end Cslib.Communication.Lifting
