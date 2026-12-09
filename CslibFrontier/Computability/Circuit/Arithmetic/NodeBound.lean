/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fin.VecNotation

/-!
# Arithmetic circuits with node-count bounds and affine projections

This module provides a variable-polymorphic node-count complexity predicate for formal multivariate
polynomials computed by arithmetic circuits, together with constant-relabeling laws for the
arithmetic signature and closure under univariate-affine projections.

## Main definitions

* `Cslib.Circuits.ArithOp.mapConst`: arity-preserving signature morphism relabeling constant gates
  along an arbitrary function.
* `Cslib.Circuits.Arithmetic.NodeBound`: `NodeBound P s` states that `P : MvPolynomial σ K` is
  obtained by variable renaming from a single-output arithmetic circuit whose total node count
  (inputs plus gates) is at most `s`.
* `Cslib.Circuits.Arithmetic.IsAffinePoly`: univariate-affine polynomials (`C b` or
  `C a * X i + C b`).
* `Cslib.Circuits.Arithmetic.IsAffineProj`: affine projections via substituting univariate-affine
  polynomials.

## Main results

* `Cslib.Circuits.Circuit.rename_polynomial_eq`, `Cslib.Circuits.Circuit.map_eval_arith_hom`,
  `Cslib.Circuits.Circuit.polynomial_mapConst`,
  `Cslib.Circuits.Circuit.polynomial_mapConst_ringHom`: renaming, semiring-homomorphism, and
  constant-relabeling laws for arithmetic circuit evaluation.
* `Cslib.Circuits.Arithmetic.nodeBound_X`, `Cslib.Circuits.Arithmetic.nodeBound_C`,
  `Cslib.Circuits.Arithmetic.NodeBound.add`, `Cslib.Circuits.Arithmetic.NodeBound.mul`,
  `Cslib.Circuits.Arithmetic.NodeBound.sum`, `Cslib.Circuits.Arithmetic.NodeBound.prod`,
  `Cslib.Circuits.Arithmetic.NodeBound.rename`, `Cslib.Circuits.Arithmetic.NodeBound.map`:
  algebraic and structural closure of `NodeBound`.
* `Cslib.Circuits.Arithmetic.NodeBound.exists_steps`: straight-line program characterization.
* `Cslib.Circuits.Arithmetic.NodeBound.exists_finset_lift`: finite-support constant lifting.
* `Cslib.Circuits.Arithmetic.NodeBound.of_isAffineProjection`: closure under affine projections
  with node factor `5`.
* `Cslib.Circuits.Arithmetic.mem_VP_iff_nodeBound`: characterization of `VP K` via `NodeBound`.
-/

public section

namespace Cslib.Circuits

universe u

/-! ### Arithmetic signature constant relabeling and evaluation laws -/

/-- Renaming the variables of a circuit's formal output polynomial agrees with evaluating the
circuit at the renamed indeterminates. -/
theorem Circuit.rename_polynomial_eq {K : Type u} [CommSemiring K] {n m : ℕ} {σ : Type*}
    (c : Circuit (arithSignature K) n m) (x : Fin n → σ) (j : Fin m) :
    MvPolynomial.rename x (c.polynomial j) =
      c.eval (arithInterpretationWith K MvPolynomial.C) (MvPolynomial.X ∘ x) j := by
  have hren : MvPolynomial.rename (R := K) x = MvPolynomial.aeval (MvPolynomial.X ∘ x) :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [hren, c.aeval_polynomial_mvPolynomial]

/-- The signature morphism relabeling constant gates of `arithSignature K` along `f : K → L`. -/
@[expose] def ArithOp.mapConst {K : Type u} {L : Type*} (f : K → L) :
    (arithSignature K).Hom (arithSignature L) where
  toFun
    | .add => .add
    | .mul => .mul
    | .const a => .const (f a)
  arity_eq
    | .add => rfl
    | .mul => rfl
    | .const _ => rfl

/-- Constant relabeling is functorial with respect to signature-morphism composition. -/
theorem ArithOp.mapConst_comp {K : Type u} {L M : Type*} (f : K → L) (f' : L → M) :
    (ArithOp.mapConst f').comp (ArithOp.mapConst f) = ArithOp.mapConst (f' ∘ f) := by
  ext op
  cases op <;> rfl

/-- Relabeling constant gates along `f` preserves arithmetic interpretation when constants are
interpreted via `constant ∘ f` on the source and `constant` on the target. -/
instance ArithOp.mapConst_preserves {K : Type u} {L R : Type*} [Add R] [Mul R]
    (f : K → L) (constant : L → R) :
    (ArithOp.mapConst f).Preserves (arithInterpretationWith K (constant ∘ f))
      (arithInterpretationWith L constant) where
  interpret_eq
    | .add, _ => rfl
    | .mul, _ => rfl
    | .const _, _ => rfl

/-- Evaluating an arithmetic circuit commutes with any semiring homomorphism between non-associative
semirings. -/
theorem Circuit.map_eval_arith_hom {K : Type u} {n m : ℕ} {A B : Type*}
    [NonAssocSemiring A] [NonAssocSemiring B]
    (h : A →+* B) (c : Circuit (arithSignature K) n m) (constant : K → A) (x : Fin n → A)
    (j : Fin m) :
    h (c.eval (arithInterpretationWith K constant) x j) =
      c.eval (arithInterpretationWith K (h ∘ constant)) (h ∘ x) j := by
  let hom : Homomorphism (arithInterpretationWith K constant)
      (arithInterpretationWith K (h ∘ constant)) :=
    ⟨h, fun op args => by cases op <;> simp [arithInterpretationWith]⟩
  exact congrFun (c.map_eval hom x) j

/-- Taking the formal output polynomial of a constant-relabeled circuit agrees with evaluating the
original circuit with constants interpreted via `MvPolynomial.C ∘ f`. -/
theorem Circuit.polynomial_mapConst {K : Type u} {n m : ℕ} {L : Type*} [CommSemiring L]
    (f : K → L) (c : Circuit (arithSignature K) n m) (j : Fin m) :
    (c.mapOp (ArithOp.mapConst f)).polynomial j =
      c.eval (arithInterpretationWith K (MvPolynomial.C ∘ f)) MvPolynomial.X j :=
  congrFun (c.eval_mapOp (φ := ArithOp.mapConst f) MvPolynomial.X) j

/-- Relabeling constant gates along a semiring homomorphism `φ` maps the coefficients of the
computed formal polynomial by `φ`. -/
theorem Circuit.polynomial_mapConst_ringHom {K : Type u} [CommSemiring K] {n m : ℕ}
    {L : Type*} [CommSemiring L] (φ : K →+* L)
    (c : Circuit (arithSignature K) n m) (j : Fin m) :
    (c.mapOp (ArithOp.mapConst φ)).polynomial j = MvPolynomial.map φ (c.polynomial j) := by
  rw [c.polynomial_mapConst, Circuit.polynomial, Circuit.map_eval_arith_hom]
  have hC : (MvPolynomial.map φ ∘ MvPolynomial.C : K → MvPolynomial (Fin n) L) =
      MvPolynomial.C ∘ φ := funext fun a => MvPolynomial.map_C φ a
  have hX : (MvPolynomial.map φ ∘ MvPolynomial.X : Fin n → MvPolynomial (Fin n) L) =
      MvPolynomial.X := funext fun i => MvPolynomial.map_X φ i
  rw [hC, hX]

namespace Arithmetic

/-! ### Node-count bounded arithmetic circuits -/

/-- `NodeBound P s` holds when `P : MvPolynomial σ K` is obtained by renaming the inputs of a
single-output arithmetic circuit with at most `s` total nodes (inputs plus gates). -/
@[expose] def NodeBound {K : Type u} [CommSemiring K] {σ : Type*}
    (P : MvPolynomial σ K) (s : ℕ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → σ) (c : Circuit (arithSignature K) n 1),
    n + c.size ≤ s ∧ MvPolynomial.rename x (c.polynomial 0) = P

/-- Monotonicity of the node-count budget. -/
theorem NodeBound.mono {K : Type u} [CommSemiring K] {σ : Type*}
    {P : MvPolynomial σ K} {s t : ℕ} (h : NodeBound P s) (hst : s ≤ t) :
    NodeBound P t :=
  let ⟨n, x, c, hs, hc⟩ := h
  ⟨n, x, c, hs.trans hst, hc⟩

/-- Every polynomial computable within `s` nodes requires a strictly positive budget. -/
theorem NodeBound.pos {K : Type u} [CommSemiring K] {σ : Type*}
    {P : MvPolynomial σ K} {s : ℕ} (h : NodeBound P s) :
    0 < s := by
  obtain ⟨n, _, c, hs, _⟩ := h
  cases c.outputs 0 with
  | input i => exact Nat.lt_of_lt_of_le i.pos (Nat.le_trans (Nat.le_add_right _ _) hs)
  | gate k => exact Nat.lt_of_lt_of_le k.pos (Nat.le_trans (Nat.le_add_left _ _) hs)

/-- Variable renaming preserves a node-count bound. -/
theorem NodeBound.rename {K : Type u} [CommSemiring K] {σ τ : Type*}
    {P : MvPolynomial σ K} {s : ℕ} (f : σ → τ) (h : NodeBound P s) :
    NodeBound (MvPolynomial.rename f P) s := by
  obtain ⟨n, x, c, hs, rfl⟩ := h
  exact ⟨n, f ∘ x, c, hs, (MvPolynomial.rename_rename x f (c.polynomial 0)).symm⟩

/-- Mapping coefficients along a semiring homomorphism preserves a node-count bound. -/
theorem NodeBound.map {K : Type u} [CommSemiring K] {σ : Type*}
    {P : MvPolynomial σ K} {s : ℕ} {L : Type*} [CommSemiring L]
    (φ : K →+* L) (h : NodeBound P s) :
    NodeBound (MvPolynomial.map φ P) s := by
  obtain ⟨n, x, c, hs, rfl⟩ := h
  refine ⟨n, x, c.mapOp (ArithOp.mapConst φ), hs, ?_⟩
  rw [c.polynomial_mapConst_ringHom, MvPolynomial.map_rename]

/-- A single variable is computable within `1` node. -/
theorem nodeBound_X {K : Type u} [CommSemiring K] {σ : Type*} (i : σ) :
    NodeBound (MvPolynomial.X i : MvPolynomial σ K) 1 :=
  ⟨1, fun _ => i, Circuit.wiring (arithSignature K) id, le_rfl, by
    rw [Circuit.rename_polynomial_eq]
    rfl⟩

/-- A constant polynomial is computable within `1` node. -/
theorem nodeBound_C {K : Type u} [CommSemiring K] {σ : Type*} (a : K) :
    NodeBound (MvPolynomial.C a : MvPolynomial σ K) 1 :=
  ⟨0, Fin.elim0, Circuit.oneGate (σ := arithSignature K) (.const a) Fin.elim0, le_rfl, by
    rw [Circuit.rename_polynomial_eq]
    rfl⟩

/-- Combine two node-bounded polynomials using a single binary arithmetic gate. -/
private theorem NodeBound.binOp {K : Type u} [CommSemiring K] {σ : Type*}
    {P Q : MvPolynomial σ K} {s t : ℕ} (op : ArithOp K) (harity : op.arity = 2)
    (hP : NodeBound P s) (hQ : NodeBound Q t) :
    NodeBound (arithInterpretationWith K MvPolynomial.C op (fun a => ![P, Q] (Fin.cast harity a)))
      (s + t + 1) := by
  obtain ⟨n₁, x₁, c₁, hs₁, rfl⟩ := hP
  obtain ⟨n₂, x₂, c₂, hs₂, rfl⟩ := hQ
  let gate : Circuit (arithSignature K) 2 1 :=
    Circuit.oneGate (σ := arithSignature K) op (Fin.cast harity)
  let c : Circuit (arithSignature K) (n₁ + n₂) 1 :=
    gate.comp ((c₁.mapInputs (Fin.castAdd n₂)).append (c₂.mapInputs (Fin.natAdd n₁)))
  refine ⟨n₁ + n₂, Fin.append x₁ x₂, c, ?_, ?_⟩
  · change n₁ + n₂ + ((c₁.size + c₂.size) + 1) ≤ s + t + 1
    omega
  · rw [Circuit.rename_polynomial_eq]
    simp only [c, gate, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append,
      Circuit.eval_mapInputs]
    congr 1
    have hargs : ∀ b : Fin 2,
        Fin.append
          (c₁.eval (arithInterpretationWith K MvPolynomial.C)
            ((MvPolynomial.X ∘ Fin.append x₁ x₂) ∘ Fin.castAdd n₂))
          (c₂.eval (arithInterpretationWith K MvPolynomial.C)
            ((MvPolynomial.X ∘ Fin.append x₁ x₂) ∘ Fin.natAdd n₁)) b =
        ![MvPolynomial.rename x₁ (c₁.polynomial 0),
          MvPolynomial.rename x₂ (c₂.polynomial 0)] b := by
      intro b
      fin_cases b
      · change c₁.eval (arithInterpretationWith K MvPolynomial.C)
            ((MvPolynomial.X ∘ Fin.append x₁ x₂) ∘ Fin.castAdd n₂) 0 = _
        rw [Circuit.rename_polynomial_eq]
        congr 1
        funext i
        exact congrArg MvPolynomial.X (Fin.append_left x₁ x₂ i)
      · change c₂.eval (arithInterpretationWith K MvPolynomial.C)
            ((MvPolynomial.X ∘ Fin.append x₁ x₂) ∘ Fin.natAdd n₁) 0 =
            MvPolynomial.rename x₂ (c₂.polynomial 0)
        rw [Circuit.rename_polynomial_eq]
        congr 1
        funext i
        exact congrArg MvPolynomial.X (Fin.append_right x₁ x₂ i)
    funext a
    exact hargs (Fin.cast harity a)

/-- Addition of node-bounded polynomials adds one node. -/
theorem NodeBound.add {K : Type u} [CommSemiring K] {σ : Type*}
    {P Q : MvPolynomial σ K} {s t : ℕ} (hP : NodeBound P s) (hQ : NodeBound Q t) :
    NodeBound (P + Q) (s + t + 1) :=
  hP.binOp .add rfl hQ

/-- Multiplication of node-bounded polynomials adds one node. -/
theorem NodeBound.mul {K : Type u} [CommSemiring K] {σ : Type*}
    {P Q : MvPolynomial σ K} {s t : ℕ} (hP : NodeBound P s) (hQ : NodeBound Q t) :
    NodeBound (P * Q) (s + t + 1) :=
  hP.binOp .mul rfl hQ

/-- Fold a commutative associative operation over a finite set of node-bounded polynomials. -/
private theorem NodeBound.finsetFold {K : Type u} [CommSemiring K] {σ : Type*} {s : ℕ}
    {ι : Type*} (op : MvPolynomial σ K → MvPolynomial σ K → MvPolynomial σ K)
    [Std.Commutative op] [Std.Associative op] (b : MvPolynomial σ K) (hb : NodeBound b 1)
    (hop : ∀ {P Q a c}, NodeBound P a → NodeBound Q c → NodeBound (op P Q) (a + c + 1))
    (A : Finset ι) {f : ι → MvPolynomial σ K} (h : ∀ i ∈ A, NodeBound (f i) s) :
    NodeBound (A.fold op b f) (A.card * (s + 1) + 1) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using hb
  | @insert a B ha ih =>
    rw [Finset.fold_insert ha, Finset.card_insert_of_notMem ha]
    have hstep := hop (h a (Finset.mem_insert_self a B))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine hstep.mono ?_
    rw [Nat.add_mul, one_mul]
    omega

/-- Finite sums of node-bounded polynomials satisfy a linear node bound. -/
theorem NodeBound.sum {K : Type u} [CommSemiring K] {σ : Type*} {s : ℕ}
    {ι : Type*} (A : Finset ι) {f : ι → MvPolynomial σ K}
    (h : ∀ i ∈ A, NodeBound (f i) s) :
    NodeBound (∑ i ∈ A, f i) (A.card * (s + 1) + 1) := by
  simpa [Finset.sum_eq_fold] using
    NodeBound.finsetFold (· + ·) 0 (by simpa using nodeBound_C (K := K) (σ := σ) 0)
      (fun hP hQ => hP.add hQ) A h

/-- Finite products of node-bounded polynomials satisfy a linear node bound. -/
theorem NodeBound.prod {K : Type u} [CommSemiring K] {σ : Type*} {s : ℕ}
    {ι : Type*} (A : Finset ι) {f : ι → MvPolynomial σ K}
    (h : ∀ i ∈ A, NodeBound (f i) s) :
    NodeBound (∏ i ∈ A, f i) (A.card * (s + 1) + 1) := by
  simpa [Finset.prod_eq_fold] using
    NodeBound.finsetFold (· * ·) 1 (by simpa using nodeBound_C (K := K) (σ := σ) 1)
      (fun hP hQ => hP.mul hQ) A h

/-- Straight-line program characterization of `NodeBound`: every polynomial computable within `s`
nodes occurs among the first `s` entries of a straight-line arithmetic sequence. -/
theorem NodeBound.exists_steps {K : Type u} [CommSemiring K] {σ : Type*}
    {P : MvPolynomial σ K} {s : ℕ} (h : NodeBound P s) :
    ∃ l : ℕ → MvPolynomial σ K,
      (∀ k < s,
        (∃ i, l k = MvPolynomial.X i) ∨
        (∃ a, l k = MvPolynomial.C a) ∨
        (∃ i < k, ∃ j < k, l k = l i + l j) ∨
        (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
      ∃ k < s, l k = P := by
  obtain ⟨n, x, c, hs, rfl⟩ := h
  let I := arithInterpretationWith K (MvPolynomial.C : K → MvPolynomial σ K)
  let vx : Fin n → MvPolynomial σ K := MvPolynomial.X ∘ x
  let wireIdx : Wire n c.size → ℕ
    | .input i => i.val
    | .gate g => n + g.val
  let l : ℕ → MvPolynomial σ K := fun k =>
    if hk : k < n then MvPolynomial.X (x ⟨k, hk⟩)
    else if hkg : k < n + c.size then c.program.trace I vx (.gate ⟨k - n, by omega⟩)
    else MvPolynomial.C 0
  have hwire_lt : ∀ w : Wire n c.size, wireIdx w < n + c.size := fun w => by
    cases w with
    | input i => exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
    | gate g => exact Nat.add_lt_add_left g.isLt n
  have hwire_eq : ∀ w : Wire n c.size, l (wireIdx w) = c.program.trace I vx w := fun w => by
    cases w with
    | input i => simp [wireIdx, l, i.isLt, vx]
    | gate g =>
      have h1 : ¬ n + g.val < n := by omega
      have h2 : n + g.val < n + c.size := Nat.add_lt_add_left g.isLt n
      simp [wireIdx, l, h1, h2]
  refine ⟨l, fun k hk => ?_, wireIdx (c.outputs 0), Nat.lt_of_lt_of_le (hwire_lt _) hs, ?_⟩
  · by_cases hkn : k < n
    · exact Or.inl ⟨x ⟨k, hkn⟩, by simp [l, hkn]⟩
    · by_cases hkg : k < n + c.size
      · let g : Fin c.size := ⟨k - n, by omega⟩
        have hlk : l k = I (c.program.lines g).op
            (fun a => l (wireIdx ((c.program.lines g).wires a))) := by
          have h1 : l k = c.program.trace I vx (.gate g) := by simp [l, hkn, hkg, g]
          rw [h1, c.program.trace_gate]
          simp [hwire_eq]
        have harg_lt : ∀ a, wireIdx ((c.program.lines g).wires a) < k := fun a => by
          cases hw : (c.program.lines g).wires a with
          | input i =>
            simp only [wireIdx]
            omega
          | gate j =>
            have hj : j.val < k - n := c.program.lt_of_lines_wires_eq_gate g a j hw
            simp only [wireIdx]
            omega
        generalize c.program.lines g = line at hlk harg_lt
        rcases line with ⟨op, wires⟩
        cases op with
        | const a => exact Or.inr (Or.inl ⟨a, hlk⟩)
        | add => exact Or.inr (Or.inr (Or.inl ⟨wireIdx (wires 0), harg_lt 0,
            wireIdx (wires 1), harg_lt 1, hlk⟩))
        | mul => exact Or.inr (Or.inr (Or.inr ⟨wireIdx (wires 0), harg_lt 0,
            wireIdx (wires 1), harg_lt 1, hlk⟩))
      · exact Or.inr (Or.inl ⟨0, by simp [l, hkn, hkg]⟩)
  · rw [hwire_eq, Circuit.rename_polynomial_eq]
    rfl

/-- Finite-support constant lifting: every node-bounded polynomial over `K` lifts along any
semiring homomorphism whose range contains the finite set of constants used by its circuit. -/
theorem NodeBound.exists_finset_lift {K : Type u} [CommSemiring K] {σ : Type*}
    {P : MvPolynomial σ K} {s : ℕ} (h : NodeBound P s) :
    ∃ S : Finset K, ∀ {B : Type*} [CommSemiring B] (ι : B →+* K),
      (S : Set K) ⊆ Set.range ι →
        ∃ Q : MvPolynomial σ B, NodeBound Q s ∧ MvPolynomial.map ι Q = P := by
  classical
  obtain ⟨n, x, c, hs, rfl⟩ := h
  let S : Finset K := Finset.univ.biUnion fun k : Fin c.size =>
    match (c.program.lines k).op with
    | .const a => {a}
    | _ => ∅
  refine ⟨S, fun {B} _ ι hS => ?_⟩
  let lift : K → B := fun a => if ha : a ∈ Set.range ι then ha.choose else 0
  let cB : Circuit (arithSignature B) n 1 := c.mapOp (ArithOp.mapConst lift)
  refine ⟨MvPolynomial.rename x (cB.polynomial 0), ⟨n, x, cB, hs, rfl⟩, ?_⟩
  rw [MvPolynomial.map_rename, ← cB.polynomial_mapConst_ringHom]
  congr 1
  rw [← Circuit.mapOp_comp, ArithOp.mapConst_comp, c.polynomial_mapConst, Circuit.polynomial]
  refine c.program.trace_rel Eq (fun _ => rfl) (fun k a b hab => ?_) (c.outputs 0)
  have hop_mem : ∀ r, (c.program.lines k).op = .const r → r ∈ S := fun r hr =>
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [hr]⟩
  generalize (c.program.lines k).op = op at a b hab hop_mem
  cases op with
  | add => simp [arithInterpretationWith, hab 0, hab 1]
  | mul => simp [arithInterpretationWith, hab 0, hab 1]
  | const r =>
    have hrRange : r ∈ Set.range ι := hS (hop_mem r rfl)
    simp only [arithInterpretationWith_const, Function.comp_apply, lift, hrRange, ↓reduceDIte]
    exact congrArg MvPolynomial.C hrRange.choose_spec

/-! ### Univariate-affine polynomials and affine projections -/

/-- A polynomial is univariate-affine if it is either constant or of the form `C a * X i + C b`. -/
@[expose] def IsAffinePoly {K : Type u} [CommSemiring K] {σ : Type*}
    (P : MvPolynomial σ K) : Prop :=
  (∃ b, P = MvPolynomial.C b) ∨ ∃ i a b, P = MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C b

/-- Every univariate-affine polynomial has total degree at most `1`. -/
theorem IsAffinePoly.totalDegree_le {K : Type u} [CommSemiring K] {σ : Type*}
    {P : MvPolynomial σ K} (hP : IsAffinePoly P) :
    P.totalDegree ≤ 1 := by
  rcases hP with ⟨b, rfl⟩ | ⟨i, a, b, rfl⟩
  · simp
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- Univariate-affine polynomials are closed under substituting univariate-affine polynomials. -/
theorem IsAffinePoly.aeval {K : Type u} [CommSemiring K] {σ τ : Type*}
    {P : MvPolynomial τ K} (hP : IsAffinePoly P)
    {ρ : τ → MvPolynomial σ K} (hρ : ∀ i, IsAffinePoly (ρ i)) :
    IsAffinePoly (MvPolynomial.aeval ρ P) := by
  rcases hP with ⟨b, rfl⟩ | ⟨i, a, b, rfl⟩
  · exact Or.inl ⟨b, by simp⟩
  · rcases hρ i with ⟨d, hd⟩ | ⟨j, c, d, hd⟩
    · exact Or.inl ⟨a * d + b, by simp [hd, map_add, map_mul]⟩
    · refine Or.inr ⟨j, a * c, a * d + b, ?_⟩
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, hd]
      ring

/-- `P` is an affine projection of `Q` when `P` is obtained from `Q` by substituting a
univariate-affine polynomial for every variable. -/
@[expose] def IsAffineProj {K : Type u} [CommSemiring K] {σ τ : Type*}
    (P : MvPolynomial σ K) (Q : MvPolynomial τ K) : Prop :=
  ∃ ρ : τ → MvPolynomial σ K, (∀ i, IsAffinePoly (ρ i)) ∧ MvPolynomial.aeval ρ Q = P

/-- Every variable-or-constant projection is an affine projection. -/
theorem IsProjection.isAffineProj {K : Type u} [CommSemiring K] {σ τ : Type*}
    {P : MvPolynomial σ K} {Q : MvPolynomial τ K} (h : IsProjection P Q) :
    IsAffineProj P Q := by
  obtain ⟨ρ, rfl⟩ := h
  refine ⟨fun i => Sum.elim MvPolynomial.X MvPolynomial.C (ρ i), fun i => ?_, rfl⟩
  rcases hρ : ρ i with k | b
  · exact Or.inr ⟨k, 1, 0, by simp [hρ]⟩
  · exact Or.inl ⟨b, by simp [hρ]⟩

/-- Four-gate circuit computing `C a * X i + C b` on input wire `i`. -/
private def affineGateCircuit {K : Type u} {n : ℕ} (a b : K) (i : Fin n) :
    Circuit (arithSignature K) n 1 where
  size := 4
  program :=
    let p0 : Program (arithSignature K) n 0 := .empty
    let p1 := p0.gate ⟨ArithOp.const a, Fin.elim0⟩
    let p2 := p1.gate ⟨ArithOp.mul, ![Wire.gate 0, Wire.input i]⟩
    let p3 := p2.gate ⟨ArithOp.const b, Fin.elim0⟩
    p3.gate ⟨ArithOp.add, ![Wire.gate 1, Wire.gate 2]⟩
  outputs := fun _ => .gate 3

/-- Evaluating `affineGateCircuit a b i` yields `constant a * x i + constant b`. -/
private theorem eval_affineGateCircuit {K : Type u} {R : Type*} [Add R] [Mul R] {n : ℕ}
    (constant : K → R) (a b : K) (i : Fin n) (x : Fin n → R) :
    (affineGateCircuit a b i).eval (arithInterpretationWith K constant) x 0 =
      constant a * x i + constant b :=
  rfl

/-- Affine projection closure of `NodeBound` with node factor `5`. -/
theorem NodeBound.of_isAffineProjection {K : Type u} [CommSemiring K] {σ τ : Type*}
    {P : MvPolynomial σ K} {Q : MvPolynomial τ K} {s : ℕ}
    (hQ : NodeBound Q s) (h : IsAffineProj P Q) :
    NodeBound P (5 * s) := by
  obtain ⟨n, y, c, hs, rfl⟩ := hQ
  obtain ⟨ρ, hρ, rfl⟩ := h
  by_cases hσ : Nonempty σ
  · obtain ⟨s₀⟩ := hσ
    have haff : ∀ i : Fin n, ∃ k a b,
        ρ (y i) = MvPolynomial.C a * MvPolynomial.X k + MvPolynomial.C b := fun i => by
      rcases hρ (y i) with ⟨b, hb⟩ | ⟨k, a, b, hb⟩
      · exact ⟨s₀, 0, b, by simpa using hb⟩
      · exact ⟨k, a, b, hb⟩
    choose x a b hval using haff
    let sub : Circuit (arithSignature K) n n :=
      Circuit.pi fun i => affineGateCircuit (a i) (b i) i
    refine ⟨n, x, c.comp sub, ?_, ?_⟩
    · have hsize : sub.size = 4 * n := by
        simp [sub, affineGateCircuit, mul_comm]
      rw [Circuit.size_comp, hsize]
      omega
    · rw [Circuit.rename_polynomial_eq, Circuit.eval_comp, MvPolynomial.aeval_rename,
        c.aeval_polynomial_mvPolynomial]
      congr 1
      funext i
      rw [Circuit.eval_pi]
      exact (eval_affineGateCircuit MvPolynomial.C (a i) (b i) i (MvPolynomial.X ∘ x)).trans
        (hval i).symm
  · have hconst : ∀ i : Fin n, ∃ b, ρ (y i) = MvPolynomial.C b := fun i => by
      rcases hρ (y i) with ⟨b, hb⟩ | ⟨k, _, _, _⟩
      · exact ⟨b, hb⟩
      · exact False.elim (hσ ⟨k⟩)
    choose b hb using hconst
    let sub : Circuit (arithSignature K) 0 n :=
      Circuit.pi fun i => Circuit.oneGate (σ := arithSignature K) (.const (b i)) Fin.elim0
    refine ⟨0, Fin.elim0, c.comp sub, ?_, ?_⟩
    · have hsize : sub.size = n := by simp [sub]
      rw [Circuit.size_comp, hsize]
      omega
    · rw [Circuit.rename_polynomial_eq, Circuit.eval_comp, MvPolynomial.aeval_rename,
        c.aeval_polynomial_mvPolynomial]
      congr 1
      funext i
      rw [Circuit.eval_pi]
      exact (hb i).symm

/-! ### Characterization of `VP` -/

/-- A polynomial family lies in `VP K` if and only if it is a p-family whose members have
polynomially bounded `NodeBound`. -/
theorem mem_VP_iff_nodeBound {K : Type u} [CommSemiring K] {f : PolynomialFamily K} :
    f ∈ VP K ↔ f.IsPFamily ∧ ∃ b : ℕ → ℕ, PolynomiallyBounded b ∧
      ∀ n, NodeBound (f.poly n) (b n) := by
  constructor
  · rintro ⟨hf, c, hc, hpoly⟩
    refine ⟨hf, fun n => f.vars n + (c n).size, hf.1.add hc, fun n => ?_⟩
    exact ⟨f.vars n, id, c n, le_rfl, by simp [hpoly n]⟩
  · rintro ⟨hf, b, hb, hnb⟩
    choose m x c hsize hpoly using hnb
    refine ⟨hf, fun n => (c n).mapInputs (x n), ?_, fun n => ?_⟩
    · exact hb.mono_of_le fun n => Nat.le_trans (Nat.le_add_left _ _) (hsize n)
    · rw [Circuit.polynomial, Circuit.eval_mapInputs, ← Circuit.rename_polynomial_eq, hpoly n]

end Arithmetic

end Cslib.Circuits
