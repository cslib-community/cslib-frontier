/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-!
# Extended Frege and Frege simulate in linear `IPS` (`EF ≤ IPS_LIN`, `Frege ≤ VP-IPS_LIN`)

Every Extended Frege (`EF`) refutation `L` of a CNF `φ` (encoded via `Clause.toFormula`) compiles
constructively along a shared straight-line arithmetic DAG into a **linear-in-axioms Ideal Proof
System (`IPS_LIN`)** refutation (`Cslib.Logic.PL.IPS.IsLinearRefutation`) over **every** commutative
ring `R` (all characteristics, including `char R = 2`), using only constants in `{0, 1, -1}` and
no PIT axioms [GrochowPitassi2018] (building on Pitassi's algebraic simulation of Frege).

1. **Proposition arithmetization (`Proposition.truthPoly`, `Proposition.falsityPoly`):**
   Maps propositions to multivariate polynomials over `R` with `1 = true` and `0 = false` for
   `truthPoly`, and `0 = true`, `1 = false` for `falsityPoly` (`1 - truthPoly`). Connects
   `Frege/Resolution`'s `Clause.toFormula` directly to `Algebraic/CNF/Boolean`'s `Clause.toBoolPoly`
   via `Clause.falsityPoly_toFormula : c.toFormula.falsityPoly R = c.dedup.toBoolPoly R`.
2. **Shared-DAG linear-in-axioms compiler (`EF ≤ IPS_LIN`):**
   Maintains a variable environment storing, for each active variable `u`, both its substituted
   truth polynomial `ρ u` (with `ρ u = X u` on `φ.vars`, `ρ u = 0` on fresh non-extension atoms,
   and `ρ v = aeval ρ (ψ.truthPoly R)` on Cook–Reckhow extension atoms `v ↔ ψ`) and an
   `IsLinearInAxioms` Booleanity lift `B_u` satisfying `substAxioms F B_u = ρ u * (1 - ρ u)`.
   - Duplicate literals in `c` are reduced to `c.dedup` via
     `(1 - l.truthPoly R)^2 - (1 - l.truthPoly R) = boolAxiom l.1` in `≤ 7 * c.length^2 + 2` nodes
     (and `1` node when `c.Nodup`).
   - All 9 `Frege.IsAxiom` schemas (`k`, `s`, `dne`, `andElimL`, `andElimR`, `andIntro`,
     `orIntroL`, `orIntroR`, `orElim`), modus ponens (`(1 - b) * Q_ψ + Q_{ψ → χ}`), and extension
     axioms (`(2 - t*(1-t)) * B_ψ`, encoding `2` as `1 + 1`) preserve `IsLinearInAxioms` and add
     at most `23 * line.size` nodes per proof line.
3. **Simultaneous size-and-degree simulation for Frege (`Frege ≤ VP-IPS_LIN`):**
   Because `Frege.IsProof` has no `ext` rule, every active atom satisfies `deg(ρ u) ≤ 1` and
   `deg(B_u) ≤ 1`, so the same compiler bounds both circuit node size (`≤ 23 * Frege.proofSize L`
   for duplicate-free CNFs, `≤ 23 * Frege.proofSize L + 7 * ∑ c.length^2 + 2 * φ.length` in general)
   and formal certificate degree (`≤ Frege.proofSize L + (φ.map List.length).sum + 1`).

**Scope note:** This module proves unconditional algebraic circuit *size* simulation
(`EF ≤ IPS_LIN`) and simultaneous size-and-degree simulation (`Frege ≤ VP-IPS_LIN`) over arbitrary
commutative rings `R`. Nested `EF` extensions can yield exponential formal degree while keeping
circuit size linear, so `EF` targets unrestricted-degree `IPS.RefutableInLinearSize` rather than
`IPS.RefutableInLinearSizeAndDegree`. Machine-level `MultiTapeTM` polynomial-time compilation
(`p`-simulation) and the conditional reverse direction `IPS ≤_p EF` (requiring PIT axioms) are
separate milestones.

## Main definitions

* `Cslib.Logic.PL.Proposition.truthPoly`: arithmetic truth polynomial (`1 = true`, `0 = false`).
* `Cslib.Logic.PL.Proposition.falsityPoly`: arithmetic falsity polynomial (`1 - truthPoly`).

## Main results

* `Cslib.Logic.PL.Proposition.eval_truthPoly`, `Cslib.Logic.PL.Proposition.eval_falsityPoly`:
  pointwise Boolean-cube evaluation.
* `Cslib.Logic.PL.Proposition.aeval_truthPoly_congr`,
  `Cslib.Logic.PL.Proposition.aeval_falsityPoly_congr`: dependence only on `Proposition.atoms`.
* `Cslib.Logic.PL.Clause.falsityPoly_toFormula`,
  `Cslib.Logic.PL.Clause.falsityPoly_toFormula_of_nodup`: exact equality with `Clause.toBoolPoly`.
* `Cslib.Logic.PL.IPS.exists_isLinearRefutation_of_ef`,
  `Cslib.Logic.PL.IPS.exists_isLinearRefutation_of_ef_of_nodup`: general `EF ≤ IPS_LIN` compiler
  over arbitrary `[DecidableEq V]` and `[CommRing R]`.
* `Cslib.Logic.PL.CNF.ips_refutableInLinearSize_of_ef_of_nodup`,
  `Cslib.Logic.PL.CNF.ips_refutableInLinearSize_of_ef`: CNF `EF ≤ IPS_LIN` simulation.
* `Cslib.Logic.PL.CNF.ips_refutableInLinearSizeAndDegree_of_frege`,
  `Cslib.Logic.PL.CNF.ips_refutableInLinearSizeAndDegree_of_frege_of_nodup`: `Frege ≤ VP-IPS_LIN`.

## References

* [J. A. Grochow, T. Pitassi, *Circuit Complexity, Proof Complexity, and Polynomial Identity
  Testing: The Ideal Proof System*][GrochowPitassi2018]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Cslib.BitString Cslib.Circuits Cslib.Logic.PL.Algebraic

/-! ### 1. Proposition arithmetization and CNF clause compatibility -/

section Translations

variable {V : Type*}

/-- Arithmetic truth polynomial (`1 = true`, `0 = false`) of a proposition over a commutative
ring `R` [GrochowPitassi2018]. -/
@[expose] noncomputable def Proposition.truthPoly (R : Type*) [CommRing R] :
    Proposition V → MvPolynomial V R
  | .atom v => X v
  | .falsum => 0
  | .and A B => A.truthPoly R * B.truthPoly R
  | .or A B => 1 - (1 - A.truthPoly R) * (1 - B.truthPoly R)
  | .imp A B => 1 - A.truthPoly R * (1 - B.truthPoly R)

/-- Arithmetic falsity polynomial (`0 = true`, `1 = false`), matching `Clause.toBoolPoly R`. -/
@[expose] noncomputable def Proposition.falsityPoly (R : Type*) [CommRing R]
    (φ : Proposition V) : MvPolynomial V R :=
  1 - φ.truthPoly R

variable {R : Type*} [CommRing R]

@[simp] theorem Proposition.truthPoly_atom (v : V) :
    (Proposition.atom v).truthPoly R = X v := rfl

@[simp] theorem Proposition.truthPoly_falsum :
    (Proposition.falsum : Proposition V).truthPoly R = 0 := rfl

@[simp] theorem Proposition.truthPoly_bot :
    ((⊥ : Frege.Formula V)).truthPoly R = 0 := rfl

@[simp] theorem Proposition.falsityPoly_bot :
    ((⊥ : Frege.Formula V)).falsityPoly R = 1 := by
  simp [Proposition.falsityPoly]

@[simp] theorem Proposition.truthPoly_neg (A : Proposition V) :
    (Proposition.neg A).truthPoly R = 1 - A.truthPoly R := by
  change 1 - A.truthPoly R * (1 - 0) = 1 - A.truthPoly R
  ring

/-- Pointwise Boolean-cube evaluation of `Proposition.truthPoly`. -/
theorem Proposition.eval_truthPoly (σ : V → Bool) (φ : Proposition V) :
    MvPolynomial.eval (bitPoint σ) (φ.truthPoly R) = if φ.eval σ then 1 else 0 := by
  induction φ with
  | atom v =>
    cases h : σ v <;> simp [truthPoly, Proposition.eval, bitPoint, bitVal, h]
  | falsum => simp [truthPoly, Proposition.eval]
  | and A B ihA ihB =>
    simp only [truthPoly, map_mul, ihA, ihB, Proposition.eval_and_bool]
    by_cases hA : A.eval σ = true <;> by_cases hB : B.eval σ = true <;> simp [hA, hB]
  | or A B ihA ihB =>
    simp only [truthPoly, map_sub, map_one, map_mul, ihA, ihB, Proposition.eval_or_bool]
    by_cases hA : A.eval σ = true <;> by_cases hB : B.eval σ = true <;> simp [hA, hB]
  | imp A B ihA ihB =>
    simp only [truthPoly, map_sub, map_one, map_mul, ihA, ihB, Proposition.eval_imp_bool]
    by_cases hA : A.eval σ = true <;> by_cases hB : B.eval σ = true <;> simp [hA, hB]

/-- Pointwise Boolean-cube evaluation of `Proposition.falsityPoly`. -/
theorem Proposition.eval_falsityPoly (σ : V → Bool) (φ : Proposition V) :
    MvPolynomial.eval (bitPoint σ) (φ.falsityPoly R) = if φ.eval σ then 0 else 1 := by
  rw [falsityPoly, map_sub, map_one, eval_truthPoly]
  cases φ.eval σ <;> simp

/-- `aeval ρ (φ.truthPoly R)` depends only on the values of `ρ` at atoms in `φ.atoms`. -/
theorem Proposition.aeval_truthPoly_congr {ρ₁ ρ₂ : V → MvPolynomial V R} {φ : Proposition V}
    (h : ∀ v ∈ φ.atoms, ρ₁ v = ρ₂ v) :
    aeval ρ₁ (φ.truthPoly R) = aeval ρ₂ (φ.truthPoly R) := by
  induction φ with
  | atom v =>
    simp only [truthPoly, aeval_X]
    exact h v List.mem_cons_self
  | falsum => simp [truthPoly]
  | and A B ihA ihB =>
    simp only [truthPoly, map_mul]
    rw [ihA fun v hv => h v (List.mem_append_left _ hv),
      ihB fun v hv => h v (List.mem_append_right _ hv)]
  | or A B ihA ihB =>
    simp only [truthPoly, map_sub, map_one, map_mul]
    rw [ihA fun v hv => h v (List.mem_append_left _ hv),
      ihB fun v hv => h v (List.mem_append_right _ hv)]
  | imp A B ihA ihB =>
    simp only [truthPoly, map_sub, map_one, map_mul]
    rw [ihA fun v hv => h v (List.mem_append_left _ hv),
      ihB fun v hv => h v (List.mem_append_right _ hv)]

/-- `aeval ρ (φ.falsityPoly R)` depends only on the values of `ρ` at atoms in `φ.atoms`. -/
theorem Proposition.aeval_falsityPoly_congr {ρ₁ ρ₂ : V → MvPolynomial V R} {φ : Proposition V}
    (h : ∀ v ∈ φ.atoms, ρ₁ v = ρ₂ v) :
    aeval ρ₁ (φ.falsityPoly R) = aeval ρ₂ (φ.falsityPoly R) := by
  simp only [falsityPoly, map_sub, map_one, aeval_truthPoly_congr h]

private theorem truthPoly_negFormula (l : Literal V) :
    l.negFormula.truthPoly R = 1 - l.truthPoly R := by
  obtain ⟨v, b⟩ := l
  cases b with
  | true =>
    simp only [Literal.negFormula, ↓reduceIte, Proposition.truthPoly_neg,
      Proposition.truthPoly_atom, Literal.truthPoly]
  | false =>
    simp only [Literal.negFormula, Bool.false_eq_true, ↓reduceIte, Proposition.truthPoly_atom,
      Literal.truthPoly, sub_sub_cancel]

private theorem falsityPoly_imps_negFormula_bot (Δ : List (Literal V)) :
    (Frege.Formula.imps (Δ.map Literal.negFormula) ⊥).falsityPoly R =
      Clause.toBoolPoly R Δ := by
  induction Δ with
  | nil => simp [Clause.toBoolPoly]
  | cons l Δ ih =>
    rw [List.map_cons, Frege.Formula.imps_cons, Clause.toBoolPoly_cons, ← ih]
    change 1 - (1 - l.negFormula.truthPoly R *
      (1 - (Frege.Formula.imps (Δ.map Literal.negFormula) ⊥).truthPoly R)) =
      (1 - l.truthPoly R) * (1 - (Frege.Formula.imps (Δ.map Literal.negFormula) ⊥).truthPoly R)
    rw [truthPoly_negFormula]
    ring

/-- **Exact clause translation compatibility**: the falsity polynomial of `c.toFormula`
(`Frege/Resolution`) equals `Clause.toBoolPoly R c.dedup` (`Algebraic/CNF/Boolean`). -/
theorem Clause.falsityPoly_toFormula [DecidableEq V] (c : Clause V) :
    c.toFormula.falsityPoly R = Clause.toBoolPoly R c.dedup :=
  falsityPoly_imps_negFormula_bot c.dedup

/-- For a duplicate-free clause `c`, `c.toFormula.falsityPoly R = c.toBoolPoly R`. -/
theorem Clause.falsityPoly_toFormula_of_nodup [DecidableEq V] {c : Clause V} (hc : c.Nodup) :
    c.toFormula.falsityPoly R = c.toBoolPoly R := by
  rw [Clause.falsityPoly_toFormula, hc.dedup]

private theorem mem_atoms_imps {Δ : List (Frege.Formula V)} {ψ : Frege.Formula V} {v : V} :
    v ∈ (Frege.Formula.imps Δ ψ).atoms ↔ (∃ δ ∈ Δ, v ∈ δ.atoms) ∨ v ∈ ψ.atoms := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih =>
    simp only [Frege.Formula.imps_cons, Frege.Formula.imp, Proposition.atoms, List.mem_append,
      ih, List.mem_cons]
    constructor
    · rintro (h | ⟨δ', hδ', hv⟩ | h)
      · exact Or.inl ⟨δ, Or.inl rfl, h⟩
      · exact Or.inl ⟨δ', Or.inr hδ', hv⟩
      · exact Or.inr h
    · rintro (⟨δ', rfl | hδ', hv⟩ | h)
      · exact Or.inl hv
      · exact Or.inr (Or.inl ⟨δ', hδ', hv⟩)
      · exact Or.inr (Or.inr h)

private theorem mem_atoms_toFormula_iff [DecidableEq V] {c : Clause V} {v : V} :
    v ∈ c.toFormula.atoms ↔ ∃ b : Bool, (v, b) ∈ c := by
  rw [Clause.toFormula, mem_atoms_imps]
  simp only [List.mem_map, Proposition.atoms, List.not_mem_nil, or_false, List.mem_dedup]
  constructor
  · rintro ⟨_, ⟨⟨u, b⟩, hmem, rfl⟩, hv⟩
    cases b with
    | false =>
      have huv : v = u := by
        simpa [Literal.negFormula, Frege.Formula.var, Proposition.atoms] using hv
      exact ⟨false, huv ▸ hmem⟩
    | true =>
      have huv : v = u := by
        simpa [Literal.negFormula, Frege.Formula.var, Proposition.neg, Proposition.atoms] using hv
      exact ⟨true, huv ▸ hmem⟩
  · rintro ⟨b, hmem⟩
    refine ⟨Literal.negFormula (v, b), ⟨(v, b), hmem, rfl⟩, ?_⟩
    cases b <;> simp [Literal.negFormula, Frege.Formula.var, Proposition.neg, Proposition.atoms]

private theorem notMem_cnf_vars_of_forall_toFormula [DecidableEq V] {φ : CNF V} {v : V}
    (h : ∀ γ ∈ φ.map Clause.toFormula, v ∉ γ.atoms) : v ∉ φ.vars := by
  rw [CNF.mem_vars]
  rintro ⟨c, hc, b, hmem⟩
  exact h c.toFormula (List.mem_map.2 ⟨c, hc, rfl⟩) (mem_atoms_toFormula_iff.2 ⟨b, hmem⟩)

end Translations

/-! ### 2. Straight-line arithmetic DAG builder -/

section DAGBuilder

variable {V R : Type*} [CommRing R]

private structure DAGState (V R : Type*) (m : ℕ) where
  n : ℕ
  g : ℕ
  wire : Fin n → V ⊕ Fin m
  prog : Program (arithSignature R) n g

private def DAGState.empty {m : ℕ} : DAGState V R m :=
  ⟨0, 0, Fin.elim0, .empty⟩

private def DAGState.nodes {m : ℕ} (st : DAGState V R m) : ℕ :=
  st.n + st.g

private noncomputable def DAGState.eval {m : ℕ} (st : DAGState V R m) (w : Wire st.n st.g) :
    MvPolynomial (V ⊕ Fin m) R :=
  st.prog.trace (arithInterpretationWith R C) (X ∘ st.wire) w

private structure DAGExt {m : ℕ} (s t : DAGState V R m) where
  lift : Wire s.n s.g → Wire t.n t.g
  eval_lift : ∀ w, t.eval (lift w) = s.eval w

private def DAGExt.refl {m : ℕ} (s : DAGState V R m) : DAGExt s s where
  lift := id
  eval_lift _ := rfl

private def DAGExt.trans {m : ℕ} {s t u : DAGState V R m}
    (e₁ : DAGExt s t) (e₂ : DAGExt t u) : DAGExt s u where
  lift := e₂.lift ∘ e₁.lift
  eval_lift w := (e₂.eval_lift (e₁.lift w)).trans (e₁.eval_lift w)

private theorem DAGState.addInput {m : ℕ} (st : DAGState V R m) (u : V ⊕ Fin m) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 1 ∧ st'.eval out = X u := by
  let wire' : Fin (st.n + 1) → V ⊕ Fin m := Fin.snoc st.wire u
  let st' : DAGState V R m := ⟨st.n + 1, st.g, wire', st.prog.mapInputs Fin.castSucc⟩
  have hcomp :
      (X ∘ wire') ∘ Fin.castSucc = (X ∘ st.wire : Fin st.n → MvPolynomial (V ⊕ Fin m) R) := by
    funext i
    simp [wire', Fin.snoc_castSucc]
  refine ⟨st',
    { lift := fun w => w.mapInputs Fin.castSucc
      eval_lift := fun w => by
        cases w with
        | input i => simp [DAGState.eval, st', wire', Fin.snoc_castSucc]
        | gate k =>
          simp only [DAGState.eval, st', Wire.mapInputs_gate, Program.trace_gateWire,
            Program.gateFunction, Program.eval_mapInputs]
          rw [hcomp] },
    .input (Fin.last st.n), ?_, ?_⟩
  · simp only [DAGState.nodes, st']
    omega
  · change (st.prog.mapInputs Fin.castSucc).trace _ (X ∘ wire') (.input (Fin.last st.n)) = X u
    simp [wire', Fin.snoc_last]

private theorem DAGState.addConst {m : ℕ} (st : DAGState V R m) (a : R) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 1 ∧ st'.eval out = C a := by
  let st' : DAGState V R m := ⟨st.n, st.g + 1, st.wire, st.prog.gate ⟨.const a, Fin.elim0⟩⟩
  refine ⟨st',
    { lift := Wire.castSucc
      eval_lift := fun w => Program.trace_gate_castSucc _ _ _ _ w },
    .gate (Fin.last st.g), rfl, ?_⟩
  change (st.prog.gate ⟨.const a, Fin.elim0⟩).trace _ _ (.gate (Fin.last st.g)) = C a
  simp [Line.eval, arithInterpretationWith]

private theorem DAGState.addAdd {m : ℕ} (st : DAGState V R m) (w₁ w₂ : Wire st.n st.g) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 1 ∧ st'.eval out = st.eval w₁ + st.eval w₂ := by
  let st' : DAGState V R m := ⟨st.n, st.g + 1, st.wire, st.prog.gate ⟨.add, ![w₁, w₂]⟩⟩
  refine ⟨st',
    { lift := Wire.castSucc
      eval_lift := fun w => Program.trace_gate_castSucc _ _ _ _ w },
    .gate (Fin.last st.g), rfl, ?_⟩
  change (st.prog.gate ⟨.add, ![w₁, w₂]⟩).trace _ _ (.gate (Fin.last st.g)) = _
  simp only [Program.trace_gate_last, arithInterpretationWith, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, DAGState.eval, st']

private theorem DAGState.addMul {m : ℕ} (st : DAGState V R m) (w₁ w₂ : Wire st.n st.g) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 1 ∧ st'.eval out = st.eval w₁ * st.eval w₂ := by
  let st' : DAGState V R m := ⟨st.n, st.g + 1, st.wire, st.prog.gate ⟨.mul, ![w₁, w₂]⟩⟩
  refine ⟨st',
    { lift := Wire.castSucc
      eval_lift := fun w => Program.trace_gate_castSucc _ _ _ _ w },
    .gate (Fin.last st.g), rfl, ?_⟩
  change (st.prog.gate ⟨.mul, ![w₁, w₂]⟩).trace _ _ (.gate (Fin.last st.g)) = _
  simp only [Program.trace_gate_last, arithInterpretationWith, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, DAGState.eval, st']

private theorem DAGState.addNeg {m : ℕ} (st : DAGState V R m) (w : Wire st.n st.g) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 2 ∧ st'.eval out = -(st.eval w) := by
  obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addConst (-1)
  obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addMul w₁ (e₁.lift w)
  refine ⟨st₂, e₁.trans e₂, w₂, by omega, ?_⟩
  rw [hw₂, hw₁, e₁.eval_lift, map_neg, map_one, neg_mul, one_mul]

private theorem DAGState.addSub {m : ℕ} (st : DAGState V R m) (w₁ w₂ : Wire st.n st.g) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 3 ∧ st'.eval out = st.eval w₁ - st.eval w₂ := by
  obtain ⟨st₁, e₁, wn, hn₁, hwn⟩ := st.addNeg w₂
  obtain ⟨st₂, e₂, wo, hn₂, hwo⟩ := st₁.addAdd (e₁.lift w₁) wn
  refine ⟨st₂, e₁.trans e₂, wo, by omega, ?_⟩
  rw [hwo, e₁.eval_lift, hwn, sub_eq_add_neg]

private theorem DAGState.addOneSub {m : ℕ} (st : DAGState V R m) (w : Wire st.n st.g) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 4 ∧ st'.eval out = 1 - st.eval w := by
  obtain ⟨st₁, e₁, w1, hn₁, hw1⟩ := st.addConst 1
  obtain ⟨st₂, e₂, wo, hn₂, hwo⟩ := st₁.addSub w1 (e₁.lift w)
  refine ⟨st₂, e₁.trans e₂, wo, by omega, ?_⟩
  rw [hwo, hw1, e₁.eval_lift, map_one]

private theorem DAGState.addBoolComb {m : ℕ} (st : DAGState V R m)
    (c₁ b₁ c₂ b₂ : Wire st.n st.g) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 3 ∧
      st'.eval out = st.eval c₁ * st.eval b₁ + st.eval c₂ * st.eval b₂ := by
  obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addMul c₁ b₁
  obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addMul (e₁.lift c₂) (e₁.lift b₂)
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addAdd (e₂.lift w₁) w₂
  refine ⟨st₃, (e₁.trans e₂).trans e₃, w₃, by omega, ?_⟩
  rw [hw₃, e₂.eval_lift, hw₁, hw₂, e₁.eval_lift, e₁.eval_lift]

private theorem DAGState.addSqBoolComb {m : ℕ} (st : DAGState V R m)
    (c₁ b₁ c₂ b₂ : Wire st.n st.g) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (out : Wire st'.n st'.g),
      st'.nodes = st.nodes + 4 ∧
      st'.eval out = (st.eval c₁ * st.eval c₁) * st.eval b₁ + st.eval c₂ * st.eval b₂ := by
  obtain ⟨st₀, e₀, w₀, hn₀, hw₀⟩ := st.addMul c₁ c₁
  obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ :=
    st₀.addBoolComb w₀ (e₀.lift b₁) (e₀.lift c₂) (e₀.lift b₂)
  refine ⟨st₁, e₀.trans e₁, w₁, by omega, ?_⟩
  rw [hw₁, hw₀, e₀.eval_lift, e₀.eval_lift, e₀.eval_lift]

/-! ### 3. Degree and `IsLinearInAxioms` closure helpers -/

private theorem totalDegree_one_sub_le {σ : Type*} {P : MvPolynomial σ R} {d : ℕ}
    (hP : P.totalDegree ≤ d) : (1 - P).totalDegree ≤ d :=
  totalDegree_sub_le (by simp) hP

private theorem totalDegree_neg_le {σ : Type*} {P : MvPolynomial σ R} {d : ℕ}
    (hP : P.totalDegree ≤ d) : (-P).totalDegree ≤ d := by
  rwa [totalDegree_neg]

private theorem rename_one_sub {m : ℕ} (p : MvPolynomial V R) :
    (1 : MvPolynomial (V ⊕ Fin m) R) - rename Sum.inl p = rename Sum.inl (1 - p) := by
  simp

private theorem isLinearInAxioms_neg {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R}
    (hP : IPS.IsLinearInAxioms P) : IPS.IsLinearInAxioms (-P) := by
  have h : -P = C (-1 : R) * P := by simp only [map_neg, map_one, neg_mul, one_mul]
  rw [h]
  exact hP.C_mul (-1)

private theorem isLinearInAxioms_sub {m : ℕ} {P Q : MvPolynomial (V ⊕ Fin m) R}
    (hP : IPS.IsLinearInAxioms P) (hQ : IPS.IsLinearInAxioms Q) :
    IPS.IsLinearInAxioms (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add (isLinearInAxioms_neg hQ)

private theorem substAxioms_rename_inl (F : List (MvPolynomial V R)) (p : MvPolynomial V R) :
    IPS.substAxioms F (rename Sum.inl p) = p := by
  simp only [IPS.substAxioms, aeval_rename, Function.comp_def, Sum.elim_inl, aeval_X_left_apply]

private theorem substAxioms_add (F : List (MvPolynomial V R))
    (P Q : MvPolynomial (V ⊕ Fin F.length) R) :
    IPS.substAxioms F (P + Q) = IPS.substAxioms F P + IPS.substAxioms F Q :=
  map_add _ P Q

private theorem substAxioms_sub (F : List (MvPolynomial V R))
    (P Q : MvPolynomial (V ⊕ Fin F.length) R) :
    IPS.substAxioms F (P - Q) = IPS.substAxioms F P - IPS.substAxioms F Q :=
  map_sub _ P Q

private theorem substAxioms_mul (F : List (MvPolynomial V R))
    (P Q : MvPolynomial (V ⊕ Fin F.length) R) :
    IPS.substAxioms F (P * Q) = IPS.substAxioms F P * IPS.substAxioms F Q :=
  map_mul _ P Q

private theorem substAxioms_neg (F : List (MvPolynomial V R))
    (P : MvPolynomial (V ⊕ Fin F.length) R) :
    IPS.substAxioms F (-P) = -IPS.substAxioms F P :=
  map_neg _ P

/-! ### 4. Duplicate-literal clause reduction in the shared DAG -/

private theorem toBoolPoly_eq_mul_erase [DecidableEq V] {l : Literal V} {c : Clause V}
    (hl : l ∈ c) :
    c.toBoolPoly R = (1 - l.truthPoly R) * Clause.toBoolPoly R (c.erase l) := by
  induction c with
  | nil => cases hl
  | cons a c ih =>
    by_cases ha : a = l
    · subst ha
      simp only [List.erase_cons_head, Clause.toBoolPoly_cons]
    · have hlc : l ∈ c := (List.mem_cons.1 hl).resolve_left (Ne.symm ha)
      rw [List.erase_cons_tail (by simp [ha]), Clause.toBoolPoly_cons, Clause.toBoolPoly_cons,
        ih hlc, mul_left_comm]

private theorem one_sub_truthPoly_sq_sub (l : Literal V) :
    (1 - l.truthPoly R) * (1 - l.truthPoly R) - (1 - l.truthPoly R) = boolAxiom l.1 := by
  obtain ⟨v, b⟩ := l
  cases b <;>
    simp only [Literal.truthPoly, boolAxiom, ↓reduceIte, Bool.false_eq_true] <;>
    ring

private theorem compilePureLit {m : ℕ} (st : DAGState V R m) (l : Literal V) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (w : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 5 ∧
      st'.eval w = rename Sum.inl (1 - l.truthPoly R) := by
  obtain ⟨v, b⟩ := l
  cases b with
  | true =>
    obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addInput (Sum.inl v)
    obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addOneSub w₁
    refine ⟨st₂, e₁.trans e₂, w₂, by omega, ?_⟩
    rw [hw₂, hw₁]
    simp [Literal.truthPoly]
  | false =>
    obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addInput (Sum.inl v)
    refine ⟨st₁, e₁, w₁, by omega, ?_⟩
    rw [hw₁]
    simp [Literal.truthPoly]

private theorem compilePureClause {m : ℕ} (st : DAGState V R m) (c : Clause V) :
    ∃ (st' : DAGState V R m) (_ : DAGExt st st') (w : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 6 * c.length + 1 ∧
      st'.eval w = rename Sum.inl (c.toBoolPoly R) := by
  induction c with
  | nil =>
    obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addConst 1
    refine ⟨st₁, e₁, w₁, by omega, ?_⟩
    rw [hw₁]
    simp [Clause.toBoolPoly]
  | cons l c ih =>
    obtain ⟨st₁, e₁, w₁, hn₁, he₁⟩ := ih
    obtain ⟨st₂, e₂, wl, hn₂, hel⟩ := compilePureLit st₁ l
    obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addMul wl (e₂.lift w₁)
    refine ⟨st₃, (e₁.trans e₂).trans e₃, w₃, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [hw₃, hel, e₂.eval_lift, he₁, Clause.toBoolPoly_cons, map_mul]

private theorem compileClauseDedup_step_mem {F : List (MvPolynomial V R)}
    {l : Literal V} {c : Clause V} (hlc : l ∈ c)
    (hbool_l : (boolAxiom l.1 : MvPolynomial V R) ∈ F)
    (st : DAGState V R F.length) {p : MvPolynomial V R} {dp : ℕ}
    (hpdeg : p.totalDegree ≤ dp) (pw qw : Wire st.n st.g)
    (hpw : st.eval pw = rename Sum.inl p)
    (hqlin : IPS.IsLinearInAxioms (st.eval qw))
    (hqsub : IPS.substAxioms F (st.eval qw) = p * Clause.toBoolPoly R (l :: c))
    (hqdeg : (st.eval qw).totalDegree ≤ dp + (l :: c).length + 1) :
    ∃ (st' : DAGState V R F.length) (ext : DAGExt st st') (w' : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 6 * c.length + 7 ∧
      st'.eval (ext.lift pw) = rename Sum.inl p ∧
      IPS.IsLinearInAxioms (st'.eval w') ∧
      IPS.substAxioms F (st'.eval w') = p * Clause.toBoolPoly R c ∧
      (st'.eval w').totalDegree ≤ (dp + 1) + c.length + 1 := by
  classical
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hbool_l
  obtain ⟨st₁, e₁, wr, hn₁, her⟩ := compilePureClause st (c.erase l)
  obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addMul (e₁.lift pw) wr
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addInput (Sum.inr idx)
  obtain ⟨st₄, e₄, w₄, hn₄, hw₄⟩ := st₃.addMul (e₃.lift w₂) w₃
  obtain ⟨st₅, e₅, w₅, hn₅, hw₅⟩ :=
    st₄.addSub (e₄.lift (e₃.lift (e₂.lift (e₁.lift qw)))) w₄
  let ext : DAGExt st st₅ := (((e₁.trans e₂).trans e₃).trans e₄).trans e₅
  have hev_w₂ : st₂.eval w₂ = rename Sum.inl (p * Clause.toBoolPoly R (c.erase l)) := by
    rw [hw₂, e₁.eval_lift, hpw, her, map_mul]
  have hev_w₅ : st₅.eval w₅ =
      st.eval qw - rename Sum.inl (p * Clause.toBoolPoly R (c.erase l)) * X (Sum.inr idx) := by
    rw [hw₅, e₄.eval_lift, e₃.eval_lift, e₂.eval_lift, e₁.eval_lift,
      hw₄, e₃.eval_lift, hev_w₂, hw₃]
  have herase_len : (c.erase l).length = c.length - 1 := List.length_erase_of_mem hlc
  have hc_pos : 1 ≤ c.length := List.length_pos_of_mem hlc
  refine ⟨st₅, ext, w₅, by omega, by rw [ext.eval_lift, hpw], ?_, ?_, ?_⟩
  · rw [hev_w₅]
    exact isLinearInAxioms_sub hqlin ((IPS.isLinearInAxioms_X_inr idx).rename_inl_mul _)
  · rw [hev_w₅, substAxioms_sub, substAxioms_mul, hqsub, substAxioms_rename_inl,
      IPS.substAxioms_X_inr, hidx, Clause.toBoolPoly_cons,
      toBoolPoly_eq_mul_erase (R := R) hlc, ← one_sub_truthPoly_sq_sub (R := R) l]
    ring
  · rw [hev_w₅]
    refine totalDegree_sub_le ?_ ?_
    · simp only [List.length_cons] at hqdeg
      omega
    · have hd1 : (rename (Sum.inl : V → V ⊕ Fin F.length)
          (p * Clause.toBoolPoly R (c.erase l))).totalDegree ≤ dp + (c.length - 1) :=
        (totalDegree_rename_le _ _).trans
          (totalDegree_mul_le hpdeg ((Clause.totalDegree_toBoolPoly_le _).trans (by omega)))
      exact (totalDegree_mul_le hd1 (totalDegree_X_le _)).trans (by omega)

private theorem compileClauseDedupAux [DecidableEq V] {F : List (MvPolynomial V R)}
    (c : Clause V)
    (hbool : ∀ l ∈ c, (boolAxiom l.1 : MvPolynomial V R) ∈ F)
    (st : DAGState V R F.length) (p : MvPolynomial V R) (dp : ℕ)
    (hpdeg : p.totalDegree ≤ dp)
    (pw qw : Wire st.n st.g)
    (hpw : st.eval pw = rename Sum.inl p)
    (hqlin : IPS.IsLinearInAxioms (st.eval qw))
    (hqsub : IPS.substAxioms F (st.eval qw) = p * c.toBoolPoly R)
    (hqdeg : (st.eval qw).totalDegree ≤ dp + c.length + 1) :
    ∃ (st' : DAGState V R F.length) (_ : DAGExt st st') (qw' : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 7 * c.length ^ 2 ∧
      IPS.IsLinearInAxioms (st'.eval qw') ∧
      IPS.substAxioms F (st'.eval qw') = p * Clause.toBoolPoly R c.dedup ∧
      (st'.eval qw').totalDegree ≤ dp + c.length + 1 := by
  induction c generalizing st p dp with
  | nil =>
    exact ⟨st, DAGExt.refl st, qw, by simp, hqlin, by simpa using hqsub, hqdeg⟩
  | cons l c ih =>
    have hbool_c : ∀ l' ∈ c, (boolAxiom l'.1 : MvPolynomial V R) ∈ F :=
      fun l' hl' => hbool l' (List.mem_cons_of_mem _ hl')
    have hsq_eq : 7 * (c.length + 1) ^ 2 = 7 * c.length ^ 2 + 14 * c.length + 7 := by ring
    by_cases hlc : l ∈ c
    · obtain ⟨st₁, ext₁, w₁, hn₁, hpw', hlin₁, hsub₁, hdeg₁⟩ :=
        compileClauseDedup_step_mem hlc (hbool l List.mem_cons_self) st hpdeg pw qw
          hpw hqlin hqsub hqdeg
      obtain ⟨st', ext₂, qw', hn', hlin', hsub', hdeg'⟩ :=
        ih hbool_c st₁ p (dp + 1) (hpdeg.trans (Nat.le_succ _)) (ext₁.lift pw) w₁
          hpw' hlin₁ hsub₁ hdeg₁
      refine ⟨st', ext₁.trans ext₂, qw', ?_, hlin', ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · rwa [List.dedup_cons_of_mem hlc]
      · simp only [List.length_cons]
        omega
    · obtain ⟨st₁, e₁, wl, hn₁, hel⟩ := compilePureLit st l
      obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addMul (e₁.lift pw) wl
      let ext₁ : DAGExt st st₂ := e₁.trans e₂
      let p' : MvPolynomial V R := p * (1 - l.truthPoly R)
      have hpw' : st₂.eval w₂ = rename Sum.inl p' := by
        rw [hw₂, e₁.eval_lift, hpw, hel, map_mul]
      have hqsub' : IPS.substAxioms F (st₂.eval (ext₁.lift qw)) =
          p' * Clause.toBoolPoly R c := by
        rw [ext₁.eval_lift, hqsub, Clause.toBoolPoly_cons, mul_assoc]
      have hp'deg : p'.totalDegree ≤ dp + 1 :=
        totalDegree_mul_le hpdeg (totalDegree_one_sub_le (Literal.totalDegree_truthPoly_le l))
      have hqdeg' : (st₂.eval (ext₁.lift qw)).totalDegree ≤ (dp + 1) + c.length + 1 := by
        rw [ext₁.eval_lift]
        simp only [List.length_cons] at hqdeg
        omega
      obtain ⟨st', ext₂, qw', hn', hlin', hsub', hdeg'⟩ :=
        ih hbool_c st₂ p' (dp + 1) hp'deg w₂ (ext₁.lift qw) hpw'
          (by rwa [ext₁.eval_lift]) hqsub' hqdeg'
      refine ⟨st', ext₁.trans ext₂, qw', ?_, hlin', ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · rw [List.dedup_cons_of_notMem hlc, Clause.toBoolPoly_cons, ← mul_assoc]
        exact hsub'
      · simp only [List.length_cons]
        omega

private theorem compileClauseDedup [DecidableEq V] {F : List (MvPolynomial V R)}
    (st : DAGState V R F.length) (c : Clause V)
    (hcF : c.toBoolPoly R ∈ F)
    (hbool : ∀ l ∈ c, (boolAxiom l.1 : MvPolynomial V R) ∈ F) :
    ∃ (st' : DAGState V R F.length) (_ : DAGExt st st') (w : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + (7 * c.length ^ 2 + 2) ∧
      IPS.IsLinearInAxioms (st'.eval w) ∧
      IPS.substAxioms F (st'.eval w) = c.toFormula.falsityPoly R ∧
      (st'.eval w).totalDegree ≤ c.length + 1 := by
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hcF
  obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addConst 1
  obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addInput (Sum.inr idx)
  have hpw : st₂.eval (e₂.lift w₁) = rename Sum.inl (1 : MvPolynomial V R) := by
    rw [e₂.eval_lift, hw₁, map_one, map_one]
  have hqlin : IPS.IsLinearInAxioms (st₂.eval w₂) := by
    rw [hw₂]
    exact IPS.isLinearInAxioms_X_inr idx
  have hqsub : IPS.substAxioms F (st₂.eval w₂) = 1 * c.toBoolPoly R := by
    rw [hw₂, IPS.substAxioms_X_inr, hidx, one_mul]
  have hqdeg : (st₂.eval w₂).totalDegree ≤ 0 + c.length + 1 := by
    rw [hw₂]
    exact (totalDegree_X_le _).trans (by omega)
  obtain ⟨st', ext₁, qw', hn, hlin, hsub, hdeg⟩ :=
    compileClauseDedupAux c hbool st₂ 1 0 (by simp) (e₂.lift w₁) w₂ hpw hqlin hqsub hqdeg
  refine ⟨st', (e₁.trans e₂).trans ext₁, qw', by omega, hlin, ?_, by omega⟩
  rw [hsub, one_mul, Clause.falsityPoly_toFormula]

private theorem compileAllClauses [DecidableEq V] {F : List (MvPolynomial V R)}
    (φ : CNF V)
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F) :
    ∃ (st : DAGState V R F.length) (cw : Fin φ.length → Wire st.n st.g),
      st.nodes ≤ 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length ∧
      (∀ i : Fin φ.length,
        IPS.IsLinearInAxioms (st.eval (cw i)) ∧
        IPS.substAxioms F (st.eval (cw i)) = (φ.get i).toFormula.falsityPoly R ∧
        (st.eval (cw i)).totalDegree ≤ (φ.get i).length + 1) := by
  induction φ with
  | nil =>
    exact ⟨DAGState.empty, fun i => i.elim0, by simp [DAGState.empty, DAGState.nodes],
      fun i => i.elim0⟩
  | cons c φ ih =>
    have hφF' : ∀ c' ∈ φ, c'.toBoolPoly R ∈ F := fun c' hc' => hφF c' (List.mem_cons_of_mem _ hc')
    have hboolF' : ∀ u ∈ CNF.vars φ, (boolAxiom u : MvPolynomial V R) ∈ F := fun u hu => by
      apply hboolF u
      rw [CNF.mem_vars] at hu ⊢
      obtain ⟨c', hc', b, hl⟩ := hu
      exact ⟨c', List.mem_cons_of_mem _ hc', b, hl⟩
    obtain ⟨st₀, cw₀, hn₀, hinv₀⟩ := ih hφF' hboolF'
    have hbool_c : ∀ l ∈ c, (boolAxiom l.1 : MvPolynomial V R) ∈ F := fun l hl =>
      hboolF l.1 (CNF.mem_vars.2 ⟨c, List.mem_cons_self, l.2, hl⟩)
    obtain ⟨st₁, ext, wc, hn₁, hlin_c, hsub_c, hdeg_c⟩ :=
      compileClauseDedup st₀ c (hφF c List.mem_cons_self) hbool_c
    refine ⟨st₁, Fin.cases wc (fun i => ext.lift (cw₀ i)), ?_, fun i => ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · refine Fin.cases ?_ (fun i' => ?_) i
      · exact ⟨hlin_c, hsub_c, hdeg_c⟩
      · simp only [Fin.cases_succ, ext.eval_lift]
        exact hinv₀ i'

/-! ### 5. Variable environment and simultaneous `truthPoly` / Booleanity DAG synthesis -/

private structure VarWires (n g : ℕ) where
  val : Wire n g
  bool : Wire n g

private def VarWires.lift {m : ℕ} {s t : DAGState V R m} (e : DAGExt s t)
    (vw : VarWires s.n s.g) : VarWires t.n t.g :=
  ⟨e.lift vw.val, e.lift vw.bool⟩

private abbrev VarEnv (V : Type*) (n g : ℕ) := V → Option (VarWires n g)

private def liftEnv {m : ℕ} {s t : DAGState V R m} (e : DAGExt s t)
    (env : VarEnv V s.n s.g) : VarEnv V t.n t.g :=
  fun u => (env u).map (VarWires.lift e)

private def EnvOK {F : List (MvPolynomial V R)} (boundDeg : Bool)
    (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) : Prop :=
  ∀ u vw, env u = some vw →
    st.eval vw.val = rename Sum.inl (ρ u) ∧
    IPS.IsLinearInAxioms (st.eval vw.bool) ∧
    IPS.substAxioms F (st.eval vw.bool) = ρ u * (1 - ρ u) ∧
    (boundDeg = true → (st.eval vw.val).totalDegree ≤ 1 ∧ (st.eval vw.bool).totalDegree ≤ 1)

private theorem envOK_lift {F : List (MvPolynomial V R)} {boundDeg : Bool}
    {s t : DAGState V R F.length} (e : DAGExt s t) {ρ : V → MvPolynomial V R}
    {env : VarEnv V s.n s.g} (h : EnvOK boundDeg s ρ env) :
    EnvOK boundDeg t ρ (liftEnv e env) := by
  intro u vw hvw
  simp only [liftEnv, Option.map_eq_some_iff] at hvw
  obtain ⟨vw₀, hvw₀, rfl⟩ := hvw
  simpa only [VarWires.lift, e.eval_lift] using h u vw₀ hvw₀

private theorem env_update_invariants [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    {boundDeg : Bool} {s t : DAGState V R F.length} (e : DAGExt s t)
    {ρ : V → MvPolynomial V R} {env : VarEnv V s.n s.g} (henv : EnvOK boundDeg s ρ env)
    (hunbound : ∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0)
    {v : V} (hlookup : env v = none) (res : VarWires t.n t.g)
    (hres : t.eval res.val = rename Sum.inl (ρ v) ∧
      IPS.IsLinearInAxioms (t.eval res.bool) ∧
      IPS.substAxioms F (t.eval res.bool) = ρ v * (1 - ρ v) ∧
      (boundDeg = true → (t.eval res.val).totalDegree ≤ 1 ∧ (t.eval res.bool).totalDegree ≤ 1)) :
    let env' := Function.update (liftEnv e env) v (some res)
    EnvOK boundDeg t ρ env' ∧
    (∀ u vw, env u = some vw → env' u = some (vw.lift e)) ∧
    (∀ u, env' u ≠ none → env u ≠ none ∨ u = v) ∧
    (∀ u, env' u = none → ρ u = if u ∈ φ.vars then X u else 0) := by
  intro env'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u vw hvw
    by_cases huv : u = v
    · subst huv
      simp only [env', Function.update_self, Option.some.injEq] at hvw
      subst hvw
      exact hres
    · simp only [env', Function.update_of_ne huv] at hvw
      exact envOK_lift e henv u vw hvw
  · intro u vw hvw
    have huv : u ≠ v := by
      rintro rfl
      rw [hlookup] at hvw
      cases hvw
    simp only [env', Function.update_of_ne huv, liftEnv, hvw, Option.map_some]
  · intro u hu
    by_cases huv : u = v
    · exact Or.inr huv
    · simp only [env', Function.update_of_ne huv, liftEnv, ne_eq, Option.map_eq_none_iff] at hu
      exact Or.inl hu
  · intro u hu
    have huv : u ≠ v := by
      rintro rfl
      simp [env'] at hu
    simp only [env', Function.update_of_ne huv, liftEnv, Option.map_eq_none_iff] at hu
    exact hunbound u hu

private theorem env_pres_bin {m : ℕ} {s₀ s₁ s₂ s₃ : DAGState V R m}
    {e₁ : DAGExt s₀ s₁} {e₂ : DAGExt s₁ s₂} {e₃ : DAGExt s₂ s₃}
    {env₀ : VarEnv V s₀.n s₀.g} {env₁ : VarEnv V s₁.n s₁.g} {env₂ : VarEnv V s₂.n s₂.g}
    (hp₁ : ∀ u vw, env₀ u = some vw → env₁ u = some (vw.lift e₁))
    (hp₂ : ∀ u vw, env₁ u = some vw → env₂ u = some (vw.lift e₂)) :
    ∀ u vw, env₀ u = some vw →
      liftEnv e₃ env₂ u = some (vw.lift ((e₁.trans e₂).trans e₃)) := by
  intro u vw h
  simp only [liftEnv, hp₂ u _ (hp₁ u vw h), Option.map_some, VarWires.lift, DAGExt.trans,
    Function.comp_apply]

private theorem env_dom_bin {m : ℕ} {s₀ s₁ s₂ s₃ : DAGState V R m} {e₃ : DAGExt s₂ s₃}
    {env₀ : VarEnv V s₀.n s₀.g} {env₁ : VarEnv V s₁.n s₁.g} {env₂ : VarEnv V s₂.n s₂.g}
    {S₁ S₂ T : List V}
    (hd₁ : ∀ u, env₁ u ≠ none → env₀ u ≠ none ∨ u ∈ S₁)
    (hd₂ : ∀ u, env₂ u ≠ none → env₁ u ≠ none ∨ u ∈ S₂)
    (hS₁ : ∀ u ∈ S₁, u ∈ T) (hS₂ : ∀ u ∈ S₂, u ∈ T) :
    ∀ u, liftEnv e₃ env₂ u ≠ none → env₀ u ≠ none ∨ u ∈ T := by
  intro u hu
  simp only [liftEnv, ne_eq, Option.map_eq_none_iff] at hu
  rcases hd₂ u hu with h1 | h2
  · rcases hd₁ u h1 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (hS₁ u h1')
  · exact Or.inr (hS₂ u h2)

private theorem env_pres_tern {m : ℕ} {s₀ s₁ s₂ s₃ s₄ : DAGState V R m}
    {e₁ : DAGExt s₀ s₁} {e₂ : DAGExt s₁ s₂} {e₃ : DAGExt s₂ s₃} {e₄ : DAGExt s₃ s₄}
    {env₀ : VarEnv V s₀.n s₀.g} {env₁ : VarEnv V s₁.n s₁.g}
    {env₂ : VarEnv V s₂.n s₂.g} {env₃ : VarEnv V s₃.n s₃.g}
    (hp₁ : ∀ u vw, env₀ u = some vw → env₁ u = some (vw.lift e₁))
    (hp₂ : ∀ u vw, env₁ u = some vw → env₂ u = some (vw.lift e₂))
    (hp₃ : ∀ u vw, env₂ u = some vw → env₃ u = some (vw.lift e₃)) :
    ∀ u vw, env₀ u = some vw →
      liftEnv e₄ env₃ u = some (vw.lift (((e₁.trans e₂).trans e₃).trans e₄)) := by
  intro u vw h
  simp only [liftEnv, hp₃ u _ (hp₂ u _ (hp₁ u vw h)), Option.map_some, VarWires.lift,
    DAGExt.trans, Function.comp_apply]

private theorem env_dom_tern {m : ℕ} {s₀ s₁ s₂ s₃ s₄ : DAGState V R m} {e₄ : DAGExt s₃ s₄}
    {env₀ : VarEnv V s₀.n s₀.g} {env₁ : VarEnv V s₁.n s₁.g}
    {env₂ : VarEnv V s₂.n s₂.g} {env₃ : VarEnv V s₃.n s₃.g}
    {S₁ S₂ S₃ T : List V}
    (hd₁ : ∀ u, env₁ u ≠ none → env₀ u ≠ none ∨ u ∈ S₁)
    (hd₂ : ∀ u, env₂ u ≠ none → env₁ u ≠ none ∨ u ∈ S₂)
    (hd₃ : ∀ u, env₃ u ≠ none → env₂ u ≠ none ∨ u ∈ S₃)
    (hS₁ : ∀ u ∈ S₁, u ∈ T) (hS₂ : ∀ u ∈ S₂, u ∈ T) (hS₃ : ∀ u ∈ S₃, u ∈ T) :
    ∀ u, liftEnv e₄ env₃ u ≠ none → env₀ u ≠ none ∨ u ∈ T := by
  intro u hu
  simp only [liftEnv, ne_eq, Option.map_eq_none_iff] at hu
  rcases hd₃ u hu with h2 | h3
  · rcases hd₂ u h2 with h1 | h2'
    · rcases hd₁ u h1 with h0 | h1'
      · exact Or.inl h0
      · exact Or.inr (hS₁ u h1')
    · exact Or.inr (hS₂ u h2')
  · exact Or.inr (hS₃ u h3)

private def PropCompiled [DecidableEq V] (φ : CNF V) (F : List (MvPolynomial V R))
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (ψ : Proposition V) : Prop :=
  ∃ (st' : DAGState V R F.length) (ext : DAGExt st st') (env' : VarEnv V st'.n st'.g)
    (res : VarWires st'.n st'.g),
    st'.nodes ≤ st.nodes + 17 * ψ.size ∧
    EnvOK boundDeg st' ρ env' ∧
    (∀ u vw, env u = some vw → env' u = some (vw.lift ext)) ∧
    (∀ u, env' u ≠ none → env u ≠ none ∨ u ∈ ψ.atoms) ∧
    (∀ u, env' u = none → ρ u = if u ∈ φ.vars then X u else 0) ∧
    st'.eval res.val = rename Sum.inl (aeval ρ (ψ.truthPoly R)) ∧
    IPS.IsLinearInAxioms (st'.eval res.bool) ∧
    IPS.substAxioms F (st'.eval res.bool) =
      aeval ρ (ψ.truthPoly R) * (1 - aeval ρ (ψ.truthPoly R)) ∧
    (boundDeg = true →
      (st'.eval res.val).totalDegree ≤ ψ.size ∧
      (st'.eval res.bool).totalDegree ≤ 2 * ψ.size)

private theorem compileProp_atom [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (henv : EnvOK boundDeg st ρ env)
    (hunbound : ∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0) (v : V) :
    PropCompiled φ F boundDeg st ρ env (.atom v) := by
  cases hlookup : env v with
  | some vw =>
    obtain ⟨hv, hbl, hbs, hbd⟩ := henv v vw hlookup
    refine ⟨st, DAGExt.refl st, env, vw, by simp [Proposition.size], henv,
      fun _ _ h => h, fun _ h => Or.inl h, hunbound,
      by simpa only [Proposition.truthPoly_atom, aeval_X] using hv, hbl,
      by simpa only [Proposition.truthPoly_atom, aeval_X] using hbs, fun hb => ?_⟩
    obtain ⟨hd1, hd2⟩ := hbd hb
    simp only [Proposition.size]
    exact ⟨hd1, hd2.trans (by omega)⟩
  | none =>
    have hρv := hunbound v hlookup
    by_cases hv : v ∈ φ.vars
    · simp only [hv, ↓reduceIte] at hρv
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hboolF v hv)
      obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addInput (Sum.inl v)
      obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addInput (Sum.inr idx)
      obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addNeg w₂
      let ext : DAGExt st st₃ := (e₁.trans e₂).trans e₃
      let res : VarWires st₃.n st₃.g := ⟨e₃.lift (e₂.lift w₁), w₃⟩
      have hval : st₃.eval res.val = rename Sum.inl (X v) := by
        rw [e₃.eval_lift, e₂.eval_lift, hw₁, rename_X]
      have hbool : st₃.eval res.bool = -X (Sum.inr idx) := by rw [hw₃, hw₂]
      have hblin : IPS.IsLinearInAxioms (st₃.eval res.bool) :=
        hbool ▸ isLinearInAxioms_neg (IPS.isLinearInAxioms_X_inr idx)
      have hbsub : IPS.substAxioms F (st₃.eval res.bool) = X v * (1 - X v) := by
        rw [hbool, substAxioms_neg, IPS.substAxioms_X_inr, hidx, boolAxiom]
        ring
      have hbd : (st₃.eval res.val).totalDegree ≤ 1 ∧ (st₃.eval res.bool).totalDegree ≤ 1 := by
        rw [hval, hbool, rename_X]
        exact ⟨totalDegree_X_le _, totalDegree_neg_le (totalDegree_X_le _)⟩
      obtain ⟨h1, h2, h3, h4⟩ := env_update_invariants ext henv hunbound hlookup res
        ⟨hρv ▸ hval, hblin, hρv ▸ hbsub, fun _ => hbd⟩
      refine ⟨st₃, ext, _, res, ?_, h1, h2,
        fun u hu => (h3 u hu).imp_right fun huv => by simp [Proposition.atoms, huv], h4,
        by simpa only [Proposition.truthPoly_atom, aeval_X, hρv] using hval, hblin,
        by simpa only [Proposition.truthPoly_atom, aeval_X, hρv] using hbsub, fun _ => ?_⟩
      · simp only [Proposition.size]
        omega
      · simp only [Proposition.size]
        exact ⟨hbd.1, hbd.2.trans (by omega)⟩
    · simp only [hv, ↓reduceIte] at hρv
      obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addConst 0
      let res : VarWires st₁.n st₁.g := ⟨w₁, w₁⟩
      have hval : st₁.eval res.val = 0 := by rw [hw₁, map_zero]
      obtain ⟨h1, h2, h3, h4⟩ := env_update_invariants e₁ henv hunbound hlookup res
        ⟨by simp [res, hval, hρv], by simp [res, hval],
          by simp [res, hval, hρv, IPS.substAxioms], fun _ => by simp [res, hval]⟩
      refine ⟨st₁, e₁, _, res, ?_, h1, h2,
        fun u hu => (h3 u hu).imp_right fun huv => by simp [Proposition.atoms, huv], h4,
        by simp [Proposition.truthPoly_atom, hρv, hval], by simp [res, hval],
        by simp [res, hval, hρv, IPS.substAxioms], fun _ => by simp [res, hval]⟩
      simp only [Proposition.size]
      omega

private theorem compileProp_and [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    {boundDeg : Bool} {st : DAGState V R F.length} {ρ : V → MvPolynomial V R}
    {env : VarEnv V st.n st.g} {A B : Proposition V}
    (hA : PropCompiled φ F boundDeg st ρ env A)
    (hB : ∀ st₁ env₁, EnvOK boundDeg st₁ ρ env₁ →
      (∀ u, env₁ u = none → ρ u = if u ∈ φ.vars then X u else 0) →
      PropCompiled φ F boundDeg st₁ ρ env₁ B) :
    PropCompiled φ F boundDeg st ρ env (.and A B) := by
  obtain ⟨st₁, e₁, env₁, rA, hn₁, he₁, hp₁, hd₁, hub₁, hvalA, hblinA, hbsubA, hbdA⟩ := hA
  obtain ⟨st₂, e₂, env₂, rB, hn₂, he₂, hp₂, hd₂, hub₂, hvalB, hblinB, hbsubB, hbdB⟩ :=
    hB st₁ env₁ he₁ hub₁
  let aW := e₂.lift rA.val
  let baW := e₂.lift rA.bool
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addMul aW rB.val
  obtain ⟨st₄, e₄, w₄, hn₄, hw₄⟩ :=
    st₃.addSqBoolComb (e₃.lift rB.val) (e₃.lift baW) (e₃.lift aW) (e₃.lift rB.bool)
  let eTail : DAGExt st₂ st₄ := e₃.trans e₄
  let res : VarWires st₄.n st₄.g := ⟨e₄.lift w₃, w₄⟩
  have hval_res : st₄.eval res.val = st₁.eval rA.val * st₂.eval rB.val := by
    simp only [res, e₄.eval_lift, hw₃, aW, e₂.eval_lift]
  have hbool_res : st₄.eval res.bool =
      (st₂.eval rB.val * st₂.eval rB.val) * st₁.eval rA.bool +
        st₁.eval rA.val * st₂.eval rB.bool := by
    simp only [res, hw₄, e₃.eval_lift, aW, baW, e₂.eval_lift]
  refine ⟨st₄, (e₁.trans e₂).trans eTail, liftEnv eTail env₂, res, ?_, envOK_lift _ he₂,
    env_pres_bin hp₁ hp₂,
    env_dom_bin hd₁ hd₂
      (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun u hu => hub₂ u (by simpa [liftEnv] using hu), ?_, ?_, ?_, ?_⟩
  · simp only [Proposition.size]
    omega
  · rw [hval_res, hvalA, hvalB, Proposition.truthPoly, map_mul, map_mul]
  · rw [hbool_res, hvalB, hvalA, ← map_mul]
    exact (hblinA.rename_inl_mul _).add (hblinB.rename_inl_mul _)
  · rw [hbool_res, hvalB, hvalA, ← map_mul, substAxioms_add, substAxioms_mul, substAxioms_mul,
      substAxioms_rename_inl, substAxioms_rename_inl, hbsubA, hbsubB, Proposition.truthPoly,
      map_mul]
    ring
  · intro hb
    obtain ⟨hdA1, hdA2⟩ := hbdA hb
    obtain ⟨hdB1, hdB2⟩ := hbdB hb
    simp only [Proposition.size]
    constructor
    · rw [hval_res]
      exact (totalDegree_mul_le hdA1 hdB1).trans (by omega)
    · rw [hbool_res]
      exact totalDegree_add_le
        ((totalDegree_mul_le (totalDegree_mul_le hdB1 hdB1) hdA2).trans (by omega))
        ((totalDegree_mul_le hdA1 hdB2).trans (by omega))

private theorem compileProp_or [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    {boundDeg : Bool} {st : DAGState V R F.length} {ρ : V → MvPolynomial V R}
    {env : VarEnv V st.n st.g} {A B : Proposition V}
    (hA : PropCompiled φ F boundDeg st ρ env A)
    (hB : ∀ st₁ env₁, EnvOK boundDeg st₁ ρ env₁ →
      (∀ u, env₁ u = none → ρ u = if u ∈ φ.vars then X u else 0) →
      PropCompiled φ F boundDeg st₁ ρ env₁ B) :
    PropCompiled φ F boundDeg st ρ env (.or A B) := by
  obtain ⟨st₁, e₁, env₁, rA, hn₁, he₁, hp₁, hd₁, hub₁, hvalA, hblinA, hbsubA, hbdA⟩ := hA
  obtain ⟨st₂, e₂, env₂, rB, hn₂, he₂, hp₂, hd₂, hub₂, hvalB, hblinB, hbsubB, hbdB⟩ :=
    hB st₁ env₁ he₁ hub₁
  let aW := e₂.lift rA.val
  let baW := e₂.lift rA.bool
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addOneSub aW
  obtain ⟨st₄, e₄, w₄, hn₄, hw₄⟩ := st₃.addOneSub (e₃.lift rB.val)
  obtain ⟨st₅, e₅, w₅, hn₅, hw₅⟩ := st₄.addMul (e₄.lift w₃) w₄
  obtain ⟨st₆, e₆, w₆, hn₆, hw₆⟩ := st₅.addOneSub w₅
  obtain ⟨st₇, e₇, w₇, hn₇, hw₇⟩ := st₆.addSqBoolComb
    (e₆.lift (e₅.lift w₄)) (e₆.lift (e₅.lift (e₄.lift (e₃.lift baW))))
    (e₆.lift (e₅.lift (e₄.lift w₃))) (e₆.lift (e₅.lift (e₄.lift (e₃.lift rB.bool))))
  let eTail : DAGExt st₂ st₇ := (((e₃.trans e₄).trans e₅).trans e₆).trans e₇
  have hval_res : st₇.eval (e₇.lift w₆) = 1 - (1 - st₁.eval rA.val) * (1 - st₂.eval rB.val) := by
    simp only [e₇.eval_lift, hw₆, hw₅, e₄.eval_lift, hw₃, hw₄, e₃.eval_lift, aW, e₂.eval_lift]
  have hbool_res : st₇.eval w₇ =
      ((1 - st₂.eval rB.val) * (1 - st₂.eval rB.val)) * st₁.eval rA.bool +
        (1 - st₁.eval rA.val) * st₂.eval rB.bool := by
    simp only [hw₇, e₆.eval_lift, e₅.eval_lift, e₄.eval_lift, e₃.eval_lift, hw₄, hw₃, aW, baW,
      e₂.eval_lift]
  refine ⟨st₇, (e₁.trans e₂).trans eTail, liftEnv eTail env₂, ⟨e₇.lift w₆, w₇⟩, ?_,
    envOK_lift _ he₂, env_pres_bin hp₁ hp₂,
    env_dom_bin hd₁ hd₂
      (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun u hu => hub₂ u (by simpa [liftEnv] using hu), ?_, ?_, ?_, ?_⟩
  · simp only [Proposition.size]
    omega
  · rw [hval_res, hvalA, hvalB, Proposition.truthPoly, rename_one_sub, rename_one_sub,
      ← map_mul, rename_one_sub]
    simp only [map_sub, map_one, map_mul]
  · rw [hbool_res, hvalA, hvalB, rename_one_sub, rename_one_sub, ← map_mul]
    exact (hblinA.rename_inl_mul _).add (hblinB.rename_inl_mul _)
  · rw [hbool_res, hvalA, hvalB, rename_one_sub, rename_one_sub, ← map_mul,
      substAxioms_add, substAxioms_mul, substAxioms_mul, substAxioms_rename_inl,
      substAxioms_rename_inl, hbsubA, hbsubB, Proposition.truthPoly,
      map_sub, map_one, map_mul, map_sub, map_one, map_sub, map_one]
    ring
  · intro hb
    obtain ⟨hdA1, hdA2⟩ := hbdA hb
    obtain ⟨hdB1, hdB2⟩ := hbdB hb
    simp only [Proposition.size]
    constructor
    · rw [hval_res]
      exact totalDegree_one_sub_le
        ((totalDegree_mul_le (totalDegree_one_sub_le hdA1) (totalDegree_one_sub_le hdB1)).trans
          (by omega))
    · rw [hbool_res]
      exact totalDegree_add_le
        ((totalDegree_mul_le
          (totalDegree_mul_le (totalDegree_one_sub_le hdB1) (totalDegree_one_sub_le hdB1))
          hdA2).trans (by omega))
        ((totalDegree_mul_le (totalDegree_one_sub_le hdA1) hdB2).trans (by omega))

private theorem compileProp_imp [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    {boundDeg : Bool} {st : DAGState V R F.length} {ρ : V → MvPolynomial V R}
    {env : VarEnv V st.n st.g} {A B : Proposition V}
    (hA : PropCompiled φ F boundDeg st ρ env A)
    (hB : ∀ st₁ env₁, EnvOK boundDeg st₁ ρ env₁ →
      (∀ u, env₁ u = none → ρ u = if u ∈ φ.vars then X u else 0) →
      PropCompiled φ F boundDeg st₁ ρ env₁ B) :
    PropCompiled φ F boundDeg st ρ env (.imp A B) := by
  obtain ⟨st₁, e₁, env₁, rA, hn₁, he₁, hp₁, hd₁, hub₁, hvalA, hblinA, hbsubA, hbdA⟩ := hA
  obtain ⟨st₂, e₂, env₂, rB, hn₂, he₂, hp₂, hd₂, hub₂, hvalB, hblinB, hbsubB, hbdB⟩ :=
    hB st₁ env₁ he₁ hub₁
  let aW := e₂.lift rA.val
  let baW := e₂.lift rA.bool
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addOneSub rB.val
  obtain ⟨st₄, e₄, w₄, hn₄, hw₄⟩ := st₃.addMul (e₃.lift aW) w₃
  obtain ⟨st₅, e₅, w₅, hn₅, hw₅⟩ := st₄.addOneSub w₄
  obtain ⟨st₆, e₆, w₆, hn₆, hw₆⟩ := st₅.addSqBoolComb
    (e₅.lift (e₄.lift w₃)) (e₅.lift (e₄.lift (e₃.lift baW)))
    (e₅.lift (e₄.lift (e₃.lift aW))) (e₅.lift (e₄.lift (e₃.lift rB.bool)))
  let eTail : DAGExt st₂ st₆ := ((e₃.trans e₄).trans e₅).trans e₆
  have hval_res : st₆.eval (e₆.lift w₅) = 1 - st₁.eval rA.val * (1 - st₂.eval rB.val) := by
    simp only [e₆.eval_lift, hw₅, hw₄, e₃.eval_lift, hw₃, aW, e₂.eval_lift]
  have hbool_res : st₆.eval w₆ =
      ((1 - st₂.eval rB.val) * (1 - st₂.eval rB.val)) * st₁.eval rA.bool +
        st₁.eval rA.val * st₂.eval rB.bool := by
    simp only [hw₆, e₅.eval_lift, e₄.eval_lift, e₃.eval_lift, hw₃, aW, baW, e₂.eval_lift]
  refine ⟨st₆, (e₁.trans e₂).trans eTail, liftEnv eTail env₂, ⟨e₆.lift w₅, w₆⟩, ?_,
    envOK_lift _ he₂, env_pres_bin hp₁ hp₂,
    env_dom_bin hd₁ hd₂
      (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun u hu => hub₂ u (by simpa [liftEnv] using hu), ?_, ?_, ?_, ?_⟩
  · simp only [Proposition.size]
    omega
  · rw [hval_res, hvalA, hvalB, Proposition.truthPoly, rename_one_sub, ← map_mul, rename_one_sub]
    simp only [map_sub, map_one, map_mul]
  · rw [hbool_res, hvalA, hvalB, rename_one_sub, ← map_mul]
    exact (hblinA.rename_inl_mul _).add (hblinB.rename_inl_mul _)
  · rw [hbool_res, hvalA, hvalB, rename_one_sub, ← map_mul,
      substAxioms_add, substAxioms_mul, substAxioms_mul, substAxioms_rename_inl,
      substAxioms_rename_inl, hbsubA, hbsubB, Proposition.truthPoly,
      map_sub, map_one, map_mul, map_sub, map_one]
    ring
  · intro hb
    obtain ⟨hdA1, hdA2⟩ := hbdA hb
    obtain ⟨hdB1, hdB2⟩ := hbdB hb
    simp only [Proposition.size]
    constructor
    · rw [hval_res]
      exact totalDegree_one_sub_le
        ((totalDegree_mul_le hdA1 (totalDegree_one_sub_le hdB1)).trans (by omega))
    · rw [hbool_res]
      exact totalDegree_add_le
        ((totalDegree_mul_le
          (totalDegree_mul_le (totalDegree_one_sub_le hdB1) (totalDegree_one_sub_le hdB1))
          hdA2).trans (by omega))
        ((totalDegree_mul_le hdA1 hdB2).trans (by omega))

private theorem compileProp [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (henv : EnvOK boundDeg st ρ env)
    (hunbound : ∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0)
    (ψ : Proposition V) : PropCompiled φ F boundDeg st ρ env ψ := by
  induction ψ generalizing st with
  | atom v => exact compileProp_atom hboolF boundDeg st ρ env henv hunbound v
  | falsum =>
    obtain ⟨st₁, e₁, w₁, hn₁, hw₁⟩ := st.addConst 0
    have h0 : st₁.eval w₁ = 0 := by rw [hw₁, map_zero]
    refine ⟨st₁, e₁, liftEnv e₁ env, ⟨w₁, w₁⟩, ?_, envOK_lift e₁ henv,
      fun u vw h => by simp [liftEnv, h],
      fun u hu => Or.inl (by simpa [liftEnv] using hu),
      fun u hu => hunbound u (by simpa [liftEnv] using hu),
      by simp [h0], by simp [h0], by simp [h0, IPS.substAxioms], fun _ => by simp [h0]⟩
    simp only [Proposition.size]
    omega
  | and A B ihA ihB => exact compileProp_and (ihA st env henv hunbound) ihB
  | or A B ihA ihB => exact compileProp_or (ihA st env henv hunbound) ihB
  | imp A B ihA ihB => exact compileProp_imp (ihA st env henv hunbound) ihB

/-! ### 6. Compilation of all 9 `Frege.IsAxiom` schemas -/

private theorem compileAxiomS_build {F : List (MvPolynomial V R)}
    (st : DAGState V R F.length) {a b c : MvPolynomial V R}
    (rA rB rC : VarWires st.n st.g)
    (hA : st.eval rA.val = rename Sum.inl a)
    (hB : st.eval rB.val = rename Sum.inl b)
    (hC : st.eval rC.val = rename Sum.inl c) :
    ∃ (st' : DAGState V R F.length) (_ : DAGExt st st') (w : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 26 ∧
      st'.eval w =
        rename Sum.inl ((1 - a * b * (1 - c)) * (1 - c) * (1 - b)) * st.eval rA.bool +
        rename Sum.inl ((1 - c) * (1 - c)) *
          (rename Sum.inl (b * b) * st.eval rA.bool + rename Sum.inl a * st.eval rB.bool) +
        rename Sum.inl (a * b) * st.eval rC.bool := by
  obtain ⟨st1, e1, w1, hn1, hw1⟩ := st.addOneSub rB.val
  obtain ⟨st2, e2, w2, hn2, hw2⟩ := st1.addOneSub (e1.lift rC.val)
  obtain ⟨st3, e3, w3, hn3, hw3⟩ := st2.addMul w2 w2
  obtain ⟨st4, e4, w4, hn4, hw4⟩ :=
    st3.addMul (e3.lift (e2.lift (e1.lift rA.val))) (e3.lift (e2.lift (e1.lift rB.val)))
  obtain ⟨st5, e5, w5, hn5, hw5⟩ := st4.addMul w4 (e4.lift (e3.lift w2))
  obtain ⟨st6, e6, w6, hn6, hw6⟩ := st5.addOneSub w5
  obtain ⟨st7, e7, w7, hn7, hw7⟩ := st6.addMul w6 (e6.lift (e5.lift (e4.lift (e3.lift w2))))
  obtain ⟨st8, e8, w8, hn8, hw8⟩ :=
    st7.addMul w7 (e7.lift (e6.lift (e5.lift (e4.lift (e3.lift (e2.lift w1))))))
  obtain ⟨st9, e9, w9, hn9, hw9⟩ := st8.addMul w8
    (e8.lift (e7.lift (e6.lift (e5.lift (e4.lift (e3.lift (e2.lift (e1.lift rA.bool))))))))
  let e09 : DAGExt st st9 :=
    (((((((e1.trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9
  obtain ⟨st10, e10, w10, hn10, hw10⟩ :=
    st9.addSqBoolComb (e09.lift rB.val) (e09.lift rA.bool) (e09.lift rA.val) (e09.lift rB.bool)
  let e3_10 : DAGExt st3 st10 :=
    (((((e4.trans e5).trans e6).trans e7).trans e8).trans e9).trans e10
  obtain ⟨st11, e11, w11, hn11, hw11⟩ := st10.addMul (e3_10.lift w3) w10
  let e4_11 : DAGExt st4 st11 :=
    (((((e5.trans e6).trans e7).trans e8).trans e9).trans e10).trans e11
  obtain ⟨st12, e12, w12, hn12, hw12⟩ :=
    st11.addMul (e4_11.lift w4) (e11.lift (e10.lift (e09.lift rC.bool)))
  obtain ⟨st13, e13, w13, hn13, hw13⟩ :=
    st12.addAdd (e12.lift (e11.lift (e10.lift w9))) (e12.lift w11)
  obtain ⟨st14, e14, w14, hn14, hw14⟩ := st13.addAdd w13 (e13.lift w12)
  have hs1 : st1.eval w1 = rename Sum.inl (1 - b) := by
    rw [hw1, hB, rename_one_sub]
  have hs2 : st2.eval w2 = rename Sum.inl (1 - c) := by
    rw [hw2, e1.eval_lift, hC, rename_one_sub]
  have hs3 : st3.eval w3 = rename Sum.inl ((1 - c) * (1 - c)) := by rw [hw3, hs2, map_mul]
  have hs4 : st4.eval w4 = rename Sum.inl (a * b) := by
    rw [hw4, e3.eval_lift, e2.eval_lift, e1.eval_lift, hA,
      e3.eval_lift, e2.eval_lift, e1.eval_lift, hB, map_mul]
  have hs6 : st6.eval w6 = rename Sum.inl (1 - a * b * (1 - c)) := by
    rw [hw6, hw5, hs4, e4.eval_lift, e3.eval_lift, hs2, ← map_mul, rename_one_sub]
  refine ⟨st14, ((((e09.trans e10).trans e11).trans e12).trans e13).trans e14, w14, by omega, ?_⟩
  rw [hw14, hw13, e12.eval_lift, e11.eval_lift, e10.eval_lift, hw9, hw8, hw7, hs6,
    e6.eval_lift, e5.eval_lift, e4.eval_lift, e3.eval_lift, hs2,
    e7.eval_lift, e6.eval_lift, e5.eval_lift, e4.eval_lift, e3.eval_lift, e2.eval_lift, hs1,
    e8.eval_lift, e7.eval_lift, e6.eval_lift, e5.eval_lift, e4.eval_lift, e3.eval_lift,
    e2.eval_lift, e1.eval_lift, e12.eval_lift, hw11, e3_10.eval_lift, hs3, hw10,
    e09.eval_lift, e09.eval_lift, e09.eval_lift, e09.eval_lift, hB, hA,
    e13.eval_lift, hw12, e4_11.eval_lift, hs4, e11.eval_lift, e10.eval_lift, e09.eval_lift,
    ← map_mul, ← map_mul, ← map_mul]

private theorem compileAxiomS_deg {m : ℕ} {a b c : MvPolynomial V R}
    {ba bb bc : MvPolynomial (V ⊕ Fin m) R} {dA dB dC : ℕ}
    (ha : (rename (Sum.inl : V → V ⊕ Fin m) a).totalDegree ≤ dA)
    (hb : (rename (Sum.inl : V → V ⊕ Fin m) b).totalDegree ≤ dB)
    (hc : (rename (Sum.inl : V → V ⊕ Fin m) c).totalDegree ≤ dC)
    (hba : ba.totalDegree ≤ 2 * dA) (hbb : bb.totalDegree ≤ 2 * dB)
    (hbc : bc.totalDegree ≤ 2 * dC) :
    (rename (Sum.inl : V → V ⊕ Fin m) ((1 - a * b * (1 - c)) * (1 - c) * (1 - b)) * ba +
      rename Sum.inl ((1 - c) * (1 - c)) *
        (rename Sum.inl (b * b) * ba + rename Sum.inl a * bb) +
      rename Sum.inl (a * b) * bc).totalDegree ≤ 3 * dA + 2 * dB + 2 * dC := by
  have hnb : (rename (Sum.inl : V → V ⊕ Fin m) (1 - b)).totalDegree ≤ dB := by
    rw [map_sub, map_one]
    exact totalDegree_one_sub_le hb
  have hnc : (rename (Sum.inl : V → V ⊕ Fin m) (1 - c)).totalDegree ≤ dC := by
    rw [map_sub, map_one]
    exact totalDegree_one_sub_le hc
  have hab : (rename (Sum.inl : V → V ⊕ Fin m) (a * b)).totalDegree ≤ dA + dB := by
    rw [map_mul]
    exact totalDegree_mul_le ha hb
  have ht1 : (rename (Sum.inl : V → V ⊕ Fin m)
      ((1 - a * b * (1 - c)) * (1 - c) * (1 - b))).totalDegree ≤ dA + 2 * dB + 2 * dC := by
    rw [map_mul, map_mul, map_sub, map_one, map_mul]
    exact (totalDegree_mul_le (totalDegree_mul_le
      (totalDegree_one_sub_le (totalDegree_mul_le hab hnc)) hnc) hnb).trans (by omega)
  have ht2 :
      (rename (Sum.inl : V → V ⊕ Fin m) ((1 - c) * (1 - c))).totalDegree ≤ 2 * dC := by
    rw [map_mul]
    exact (totalDegree_mul_le hnc hnc).trans (by omega)
  have hbb' : (rename (Sum.inl : V → V ⊕ Fin m) (b * b)).totalDegree ≤ 2 * dB := by
    rw [map_mul]
    exact (totalDegree_mul_le hb hb).trans (by omega)
  refine totalDegree_add_le (totalDegree_add_le ?_ ?_) ?_
  · exact (totalDegree_mul_le ht1 hba).trans (by omega)
  · exact (totalDegree_mul_le ht2 (totalDegree_add_le (d := 2 * dA + 2 * dB)
      ((totalDegree_mul_le hbb' hba).trans (by omega))
      ((totalDegree_mul_le ha hbb).trans (by omega)))).trans (by omega)
  · exact (totalDegree_mul_le hab hbc).trans (by omega)

private theorem compileAxiomS {F : List (MvPolynomial V R)} {boundDeg : Bool}
    (st : DAGState V R F.length) {a b c : MvPolynomial V R} {dA dB dC : ℕ}
    (rA rB rC : VarWires st.n st.g)
    (hA : st.eval rA.val = rename Sum.inl a) (hB : st.eval rB.val = rename Sum.inl b)
    (hC : st.eval rC.val = rename Sum.inl c)
    (hbaL : IPS.IsLinearInAxioms (st.eval rA.bool))
    (hbbL : IPS.IsLinearInAxioms (st.eval rB.bool))
    (hbcL : IPS.IsLinearInAxioms (st.eval rC.bool))
    (hbaS : IPS.substAxioms F (st.eval rA.bool) = a * (1 - a))
    (hbbS : IPS.substAxioms F (st.eval rB.bool) = b * (1 - b))
    (hbcS : IPS.substAxioms F (st.eval rC.bool) = c * (1 - c))
    (hdA : boundDeg = true →
      (st.eval rA.val).totalDegree ≤ dA ∧ (st.eval rA.bool).totalDegree ≤ 2 * dA)
    (hdB : boundDeg = true →
      (st.eval rB.val).totalDegree ≤ dB ∧ (st.eval rB.bool).totalDegree ≤ 2 * dB)
    (hdC : boundDeg = true →
      (st.eval rC.val).totalDegree ≤ dC ∧ (st.eval rC.bool).totalDegree ≤ 2 * dC) :
    ∃ (st' : DAGState V R F.length) (_ : DAGExt st st') (w : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 26 ∧
      IPS.IsLinearInAxioms (st'.eval w) ∧
      IPS.substAxioms F (st'.eval w) =
        (1 - a * (1 - (1 - b * (1 - c)))) *
          (1 - (1 - (1 - a * (1 - b)) * (1 - (1 - a * (1 - c))))) ∧
      (boundDeg = true → (st'.eval w).totalDegree ≤ 3 * dA + 2 * dB + 2 * dC) := by
  obtain ⟨st', ext, w, hnodes, hev⟩ := compileAxiomS_build st rA rB rC hA hB hC
  refine ⟨st', ext, w, hnodes, ?_, ?_, fun hb => ?_⟩
  · rw [hev]
    exact ((hbaL.rename_inl_mul _).add
      (((hbaL.rename_inl_mul _).add (hbbL.rename_inl_mul _)).rename_inl_mul _)).add
        (hbcL.rename_inl_mul _)
  · rw [hev]
    simp only [substAxioms_add, substAxioms_mul, substAxioms_rename_inl, hbaS, hbbS, hbcS]
    ring
  · rw [hev]
    exact compileAxiomS_deg (hA ▸ (hdA hb).1) (hB ▸ (hdB hb).1) (hC ▸ (hdC hb).1)
      (hdA hb).2 (hdB hb).2 (hdC hb).2

private theorem compileAxiomOrElim_build {F : List (MvPolynomial V R)}
    (st : DAGState V R F.length) {a b c : MvPolynomial V R}
    (rA rB rC : VarWires st.n st.g)
    (hA : st.eval rA.val = rename Sum.inl a)
    (hB : st.eval rB.val = rename Sum.inl b)
    (hC : st.eval rC.val = rename Sum.inl c) :
    ∃ (st' : DAGState V R F.length) (_ : DAGExt st st') (w : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 31 ∧
      st'.eval w =
        rename Sum.inl (1 - b * (1 - c)) *
          (rename Sum.inl ((1 - c) * (1 - c)) * st.eval rA.bool +
            rename Sum.inl a * st.eval rC.bool) +
        rename Sum.inl ((1 - a * (1 - c)) * (1 - a)) *
          (rename Sum.inl ((1 - c) * (1 - c)) * st.eval rB.bool +
            rename Sum.inl b * st.eval rC.bool) := by
  obtain ⟨st1, e1, w1, hn1, hw1⟩ := st.addOneSub rA.val
  obtain ⟨st2, e2, w2, hn2, hw2⟩ := st1.addOneSub (e1.lift rC.val)
  obtain ⟨st3, e3, w3, hn3, hw3⟩ := st2.addMul w2 w2
  obtain ⟨st4, e4, w4, hn4, hw4⟩ :=
    st3.addMul (e3.lift (e2.lift (e1.lift rB.val))) (e3.lift w2)
  obtain ⟨st5, e5, w5, hn5, hw5⟩ := st4.addOneSub w4
  let e05 : DAGExt st st5 := (((e1.trans e2).trans e3).trans e4).trans e5
  obtain ⟨st6, e6, w6, hn6, hw6⟩ :=
    st5.addBoolComb (e5.lift (e4.lift w3)) (e05.lift rA.bool) (e05.lift rA.val) (e05.lift rC.bool)
  obtain ⟨st7, e7, w7, hn7, hw7⟩ := st6.addMul (e6.lift w5) w6
  let e07 : DAGExt st st7 := (e05.trans e6).trans e7
  let e2_7 : DAGExt st2 st7 := (((e3.trans e4).trans e5).trans e6).trans e7
  obtain ⟨st8, e8, w8, hn8, hw8⟩ := st7.addMul (e07.lift rA.val) (e2_7.lift w2)
  obtain ⟨st9, e9, w9, hn9, hw9⟩ := st8.addOneSub w8
  let e1_9 : DAGExt st1 st9 := (e2.trans e2_7).trans (e8.trans e9)
  obtain ⟨st10, e10, w10, hn10, hw10⟩ := st9.addMul w9 (e1_9.lift w1)
  let e010 : DAGExt st st10 := ((e07.trans e8).trans e9).trans e10
  let e3_10 : DAGExt st3 st10 :=
    (((((e4.trans e5).trans e6).trans e7).trans e8).trans e9).trans e10
  obtain ⟨st11, e11, w11, hn11, hw11⟩ :=
    st10.addBoolComb (e3_10.lift w3) (e010.lift rB.bool) (e010.lift rB.val) (e010.lift rC.bool)
  obtain ⟨st12, e12, w12, hn12, hw12⟩ := st11.addMul (e11.lift w10) w11
  let e7_12 : DAGExt st7 st12 := (((e8.trans e9).trans e10).trans e11).trans e12
  obtain ⟨st13, e13, w13, hn13, hw13⟩ := st12.addAdd (e7_12.lift w7) w12
  have hs1 : st1.eval w1 = rename Sum.inl (1 - a) := by rw [hw1, hA, rename_one_sub]
  have hs2 : st2.eval w2 = rename Sum.inl (1 - c) := by
    rw [hw2, e1.eval_lift, hC, rename_one_sub]
  have hs3 : st3.eval w3 = rename Sum.inl ((1 - c) * (1 - c)) := by rw [hw3, hs2, map_mul]
  have hs5 : st5.eval w5 = rename Sum.inl (1 - b * (1 - c)) := by
    rw [hw5, hw4, e3.eval_lift, e2.eval_lift, e1.eval_lift, hB, e3.eval_lift, hs2,
      ← map_mul, rename_one_sub]
  have hs10 : st10.eval w10 = rename Sum.inl ((1 - a * (1 - c)) * (1 - a)) := by
    rw [hw10, hw9, hw8, e07.eval_lift, hA, e2_7.eval_lift, hs2, e1_9.eval_lift, hs1,
      ← map_mul, rename_one_sub, ← map_mul]
  refine ⟨st13, ((e010.trans e11).trans e12).trans e13, w13, by omega, ?_⟩
  rw [hw13, e7_12.eval_lift, hw7, e6.eval_lift, hs5, hw6, e5.eval_lift, e4.eval_lift, hs3,
    e05.eval_lift, e05.eval_lift, hA, e05.eval_lift, hw12, e11.eval_lift, hs10, hw11,
    e3_10.eval_lift, hs3, e010.eval_lift, e010.eval_lift, hB, e010.eval_lift]

private theorem compileAxiomOrElim_deg {m : ℕ} {a b c : MvPolynomial V R}
    {ba bb bc : MvPolynomial (V ⊕ Fin m) R} {dA dB dC : ℕ}
    (ha : (rename (Sum.inl : V → V ⊕ Fin m) a).totalDegree ≤ dA)
    (hb : (rename (Sum.inl : V → V ⊕ Fin m) b).totalDegree ≤ dB)
    (hc : (rename (Sum.inl : V → V ⊕ Fin m) c).totalDegree ≤ dC)
    (hba : ba.totalDegree ≤ 2 * dA) (hbb : bb.totalDegree ≤ 2 * dB)
    (hbc : bc.totalDegree ≤ 2 * dC) :
    (rename (Sum.inl : V → V ⊕ Fin m) (1 - b * (1 - c)) *
        (rename Sum.inl ((1 - c) * (1 - c)) * ba + rename Sum.inl a * bc) +
      rename Sum.inl ((1 - a * (1 - c)) * (1 - a)) *
        (rename Sum.inl ((1 - c) * (1 - c)) * bb + rename Sum.inl b * bc)).totalDegree ≤
      2 * dA + 2 * dB + 3 * dC := by
  have hna : (rename (Sum.inl : V → V ⊕ Fin m) (1 - a)).totalDegree ≤ dA := by
    rw [map_sub, map_one]
    exact totalDegree_one_sub_le ha
  have hnc : (rename (Sum.inl : V → V ⊕ Fin m) (1 - c)).totalDegree ≤ dC := by
    rw [map_sub, map_one]
    exact totalDegree_one_sub_le hc
  have hnc2 :
      (rename (Sum.inl : V → V ⊕ Fin m) ((1 - c) * (1 - c))).totalDegree ≤ 2 * dC := by
    rw [map_mul]
    exact (totalDegree_mul_le hnc hnc).trans (by omega)
  have h1bc :
      (rename (Sum.inl : V → V ⊕ Fin m) (1 - b * (1 - c))).totalDegree ≤ dB + dC := by
    rw [map_sub, map_one, map_mul]
    exact totalDegree_one_sub_le (totalDegree_mul_le hb hnc)
  have h1ac : (rename (Sum.inl : V → V ⊕ Fin m)
      ((1 - a * (1 - c)) * (1 - a))).totalDegree ≤ 2 * dA + dC := by
    rw [map_mul, map_sub, map_one, map_mul]
    exact (totalDegree_mul_le (totalDegree_one_sub_le (totalDegree_mul_le ha hnc)) hna).trans
      (by omega)
  refine totalDegree_add_le ?_ ?_
  · exact (totalDegree_mul_le h1bc (totalDegree_add_le (d := 2 * dA + 2 * dC)
      ((totalDegree_mul_le hnc2 hba).trans (by omega))
      ((totalDegree_mul_le ha hbc).trans (by omega)))).trans (by omega)
  · exact (totalDegree_mul_le h1ac (totalDegree_add_le (d := 2 * dB + 2 * dC)
      ((totalDegree_mul_le hnc2 hbb).trans (by omega))
      ((totalDegree_mul_le hb hbc).trans (by omega)))).trans (by omega)

private theorem compileAxiomOrElim {F : List (MvPolynomial V R)} {boundDeg : Bool}
    (st : DAGState V R F.length) {a b c : MvPolynomial V R} {dA dB dC : ℕ}
    (rA rB rC : VarWires st.n st.g)
    (hA : st.eval rA.val = rename Sum.inl a) (hB : st.eval rB.val = rename Sum.inl b)
    (hC : st.eval rC.val = rename Sum.inl c)
    (hbaL : IPS.IsLinearInAxioms (st.eval rA.bool))
    (hbbL : IPS.IsLinearInAxioms (st.eval rB.bool))
    (hbcL : IPS.IsLinearInAxioms (st.eval rC.bool))
    (hbaS : IPS.substAxioms F (st.eval rA.bool) = a * (1 - a))
    (hbbS : IPS.substAxioms F (st.eval rB.bool) = b * (1 - b))
    (hbcS : IPS.substAxioms F (st.eval rC.bool) = c * (1 - c))
    (hdA : boundDeg = true →
      (st.eval rA.val).totalDegree ≤ dA ∧ (st.eval rA.bool).totalDegree ≤ 2 * dA)
    (hdB : boundDeg = true →
      (st.eval rB.val).totalDegree ≤ dB ∧ (st.eval rB.bool).totalDegree ≤ 2 * dB)
    (hdC : boundDeg = true →
      (st.eval rC.val).totalDegree ≤ dC ∧ (st.eval rC.bool).totalDegree ≤ 2 * dC) :
    ∃ (st' : DAGState V R F.length) (_ : DAGExt st st') (w : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 31 ∧
      IPS.IsLinearInAxioms (st'.eval w) ∧
      IPS.substAxioms F (st'.eval w) =
        (1 - a * (1 - c)) * (1 - (1 - (1 - b * (1 - c)) *
          (1 - (1 - (1 - (1 - a) * (1 - b)) * (1 - c))))) ∧
      (boundDeg = true → (st'.eval w).totalDegree ≤ 2 * dA + 2 * dB + 3 * dC) := by
  obtain ⟨st', ext, w, hnodes, hev⟩ := compileAxiomOrElim_build st rA rB rC hA hB hC
  refine ⟨st', ext, w, hnodes, ?_, ?_, fun hb => ?_⟩
  · rw [hev]
    exact (((hbaL.rename_inl_mul _).add (hbcL.rename_inl_mul _)).rename_inl_mul _).add
      (((hbbL.rename_inl_mul _).add (hbcL.rename_inl_mul _)).rename_inl_mul _)
  · rw [hev]
    simp only [substAxioms_add, substAxioms_mul, substAxioms_rename_inl, hbaS, hbbS, hbcS]
    ring
  · rw [hev]
    exact compileAxiomOrElim_deg (hA ▸ (hdA hb).1) (hB ▸ (hdB hb).1) (hC ▸ (hdC hb).1)
      (hdA hb).2 (hdB hb).2 (hdC hb).2

private def AxiomCompiled [DecidableEq V] (φ : CNF V) (F : List (MvPolynomial V R))
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (ψ : Frege.Formula V) : Prop :=
  ∃ (st' : DAGState V R F.length) (ext : DAGExt st st') (env' : VarEnv V st'.n st'.g)
    (w : Wire st'.n st'.g),
    st'.nodes ≤ st.nodes + 17 * ψ.size ∧
    EnvOK boundDeg st' ρ env' ∧
    (∀ u vw, env u = some vw → env' u = some (vw.lift ext)) ∧
    (∀ u, env' u ≠ none → env u ≠ none ∨ u ∈ ψ.atoms) ∧
    (∀ u, env' u = none → ρ u = if u ∈ φ.vars then X u else 0) ∧
    IPS.IsLinearInAxioms (st'.eval w) ∧
    IPS.substAxioms F (st'.eval w) = aeval ρ (ψ.falsityPoly R) ∧
    (boundDeg = true → (st'.eval w).totalDegree ≤ ψ.size)

/-- Shared compiler for binary schemas whose falsity polynomial is `b * (a * (1 - a))`
(or `(1 - b) * (a * (1 - a))` when `negateVal = true`), covering `k`, `andElimL`, `andElimR`,
`orIntroL`, and `orIntroR`. -/
private theorem prop_size_pos (A : Proposition V) : 1 ≤ A.size := by
  cases A <;> simp [Proposition.size]

private theorem compileAxiom_binMul [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (henv : EnvOK boundDeg st ρ env)
    (hunbound : ∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0)
    (A B : Frege.Formula V) (ψ : Frege.Formula V) (negateVal : Bool)
    (hvarsA : ∀ u ∈ A.atoms, u ∈ ψ.atoms) (hvarsB : ∀ u ∈ B.atoms, u ∈ ψ.atoms)
    (hdeg : 2 * A.size + B.size ≤ ψ.size)
    (hpoly : aeval ρ (ψ.falsityPoly R) =
      (if negateVal then 1 - aeval ρ (B.truthPoly R) else aeval ρ (B.truthPoly R)) *
        (aeval ρ (A.truthPoly R) * (1 - aeval ρ (A.truthPoly R)))) :
    AxiomCompiled φ F boundDeg st ρ env ψ := by
  have hApos := prop_size_pos A
  obtain ⟨st₁, e₁, env₁, rA, hn₁, he₁, hp₁, hd₁, hu₁, _, hlA, hsA, hbdA⟩ :=
    compileProp hboolF boundDeg st ρ env henv hunbound A
  obtain ⟨st₂, e₂, env₂, rB, hn₂, he₂, hp₂, hd₂, hu₂, hvB, _, _, hbdB⟩ :=
    compileProp hboolF boundDeg st₁ ρ env₁ he₁ hu₁ B
  cases negateVal with
  | false =>
    obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addMul rB.val (e₂.lift rA.bool)
    refine ⟨st₃, (e₁.trans e₂).trans e₃, liftEnv e₃ env₂, w₃, by omega, envOK_lift _ he₂,
      env_pres_bin hp₁ hp₂, env_dom_bin hd₁ hd₂ hvarsA hvarsB,
      fun u hu => hu₂ u (by simpa [liftEnv] using hu), ?_, ?_, fun hb => ?_⟩
    · rw [hw₃, hvB, e₂.eval_lift]
      exact hlA.rename_inl_mul _
    · rw [hw₃, hvB, e₂.eval_lift, substAxioms_mul, substAxioms_rename_inl, hsA, hpoly]
      rfl
    · rw [hw₃, e₂.eval_lift]
      exact (totalDegree_mul_le (hbdB hb).1 (hbdA hb).2).trans (by omega)
  | true =>
    obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addOneSub rB.val
    obtain ⟨st₄, e₄, w₄, hn₄, hw₄⟩ := st₃.addMul w₃ (e₃.lift (e₂.lift rA.bool))
    refine ⟨st₄, (e₁.trans e₂).trans (e₃.trans e₄), liftEnv (e₃.trans e₄) env₂, w₄, by omega,
      envOK_lift _ he₂, env_pres_bin hp₁ hp₂, env_dom_bin hd₁ hd₂ hvarsA hvarsB,
      fun u hu => hu₂ u (by simpa [liftEnv] using hu), ?_, ?_, fun hb => ?_⟩
    · rw [hw₄, hw₃, hvB, e₃.eval_lift, e₂.eval_lift, rename_one_sub]
      exact hlA.rename_inl_mul _
    · rw [hw₄, hw₃, hvB, e₃.eval_lift, e₂.eval_lift, rename_one_sub, substAxioms_mul,
        substAxioms_rename_inl, hsA, hpoly]
      rfl
    · rw [hw₄, hw₃, e₃.eval_lift, e₂.eval_lift]
      exact (totalDegree_mul_le (totalDegree_one_sub_le (hbdB hb).1) (hbdA hb).2).trans (by omega)

private theorem compileAxiom_andIntro [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (henv : EnvOK boundDeg st ρ env)
    (hunbound : ∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0)
    (A B : Frege.Formula V) :
    AxiomCompiled φ F boundDeg st ρ env
      (Frege.Formula.imp A (Frege.Formula.imp B (.and A B))) := by
  obtain ⟨st₁, e₁, env₁, rA, hn₁, he₁, hp₁, hd₁, hu₁, hvA, hlA, hsA, hbdA⟩ :=
    compileProp hboolF boundDeg st ρ env henv hunbound A
  obtain ⟨st₂, e₂, env₂, rB, hn₂, he₂, hp₂, hd₂, hu₂, hvB, hlB, hsB, hbdB⟩ :=
    compileProp hboolF boundDeg st₁ ρ env₁ he₁ hu₁ B
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ :=
    st₂.addSqBoolComb rB.val (e₂.lift rA.bool) (e₂.lift rA.val) rB.bool
  refine ⟨st₃, (e₁.trans e₂).trans e₃, liftEnv e₃ env₂, w₃, ?_, envOK_lift _ he₂,
    env_pres_bin hp₁ hp₂,
    env_dom_bin hd₁ hd₂ (fun _ h => by simp [Proposition.atoms, h])
      (fun _ h => by simp [Proposition.atoms, h]),
    fun u hu => hu₂ u (by simpa [liftEnv] using hu), ?_, ?_, fun hb => ?_⟩
  · simp only [Proposition.size]
    omega
  · rw [hw₃, hvB, e₂.eval_lift, e₂.eval_lift, hvA, ← map_mul]
    exact (hlA.rename_inl_mul _).add (hlB.rename_inl_mul _)
  · rw [hw₃, hvB, e₂.eval_lift, e₂.eval_lift, hvA, ← map_mul, substAxioms_add, substAxioms_mul,
      substAxioms_mul, substAxioms_rename_inl, substAxioms_rename_inl, hsA, hsB,
      Proposition.falsityPoly, Frege.Formula.imp]
    simp only [Proposition.truthPoly, map_sub, map_one, map_mul]
    ring
  · rw [hw₃, e₂.eval_lift, e₂.eval_lift]
    simp only [Proposition.size]
    exact totalDegree_add_le
      ((totalDegree_mul_le (totalDegree_mul_le (hbdB hb).1 (hbdB hb).1) (hbdA hb).2).trans
        (by omega))
      ((totalDegree_mul_le (hbdA hb).1 (hbdB hb).2).trans (by omega))

private theorem compileAxiom_tern_combine {F : List (MvPolynomial V R)} {boundDeg : Bool}
    (st₃ : DAGState V R F.length) (ρ : V → MvPolynomial V R) (A B C : Frege.Formula V)
    (isS : Bool) (wA wB wC : VarWires st₃.n st₃.g)
    (hvA : st₃.eval wA.val = rename Sum.inl (aeval ρ (A.truthPoly R)))
    (hvB : st₃.eval wB.val = rename Sum.inl (aeval ρ (B.truthPoly R)))
    (hvC : st₃.eval wC.val = rename Sum.inl (aeval ρ (C.truthPoly R)))
    (hlA : IPS.IsLinearInAxioms (st₃.eval wA.bool))
    (hlB : IPS.IsLinearInAxioms (st₃.eval wB.bool))
    (hlC : IPS.IsLinearInAxioms (st₃.eval wC.bool))
    (hsA : IPS.substAxioms F (st₃.eval wA.bool) =
      aeval ρ (A.truthPoly R) * (1 - aeval ρ (A.truthPoly R)))
    (hsB : IPS.substAxioms F (st₃.eval wB.bool) =
      aeval ρ (B.truthPoly R) * (1 - aeval ρ (B.truthPoly R)))
    (hsC : IPS.substAxioms F (st₃.eval wC.bool) =
      aeval ρ (C.truthPoly R) * (1 - aeval ρ (C.truthPoly R)))
    (hbdA : boundDeg = true →
      (st₃.eval wA.val).totalDegree ≤ A.size ∧ (st₃.eval wA.bool).totalDegree ≤ 2 * A.size)
    (hbdB : boundDeg = true →
      (st₃.eval wB.val).totalDegree ≤ B.size ∧ (st₃.eval wB.bool).totalDegree ≤ 2 * B.size)
    (hbdC : boundDeg = true →
      (st₃.eval wC.val).totalDegree ≤ C.size ∧ (st₃.eval wC.bool).totalDegree ≤ 2 * C.size) :
    let ψ := if isS then
      Frege.Formula.imp (Frege.Formula.imp A (Frege.Formula.imp B C))
        (Frege.Formula.imp (Frege.Formula.imp A B) (Frege.Formula.imp A C))
    else
      Frege.Formula.imp (Frege.Formula.imp A C)
        (Frege.Formula.imp (Frege.Formula.imp B C) (Frege.Formula.imp (.or A B) C))
    ∃ (st₄ : DAGState V R F.length) (_ : DAGExt st₃ st₄) (w : Wire st₄.n st₄.g),
      st₄.nodes ≤ st₃.nodes + 31 ∧ IPS.IsLinearInAxioms (st₄.eval w) ∧
      IPS.substAxioms F (st₄.eval w) = aeval ρ (ψ.falsityPoly R) ∧
      (boundDeg = true → (st₄.eval w).totalDegree ≤ ψ.size) := by
  cases isS with
  | true =>
    obtain ⟨st₄, e₄, w, hn₄, hlW, hsW, hbdW⟩ := compileAxiomS (boundDeg := boundDeg) st₃
      wA wB wC hvA hvB hvC hlA hlB hlC hsA hsB hsC hbdA hbdB hbdC
    refine ⟨st₄, e₄, w, by omega, hlW, ?_, fun hb => ?_⟩
    · rw [hsW]
      simp only [↓reduceIte, Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one,
        map_mul]
      ring
    · have hle := hbdW hb
      simp only [↓reduceIte, Proposition.size]
      omega
  | false =>
    obtain ⟨st₄, e₄, w, hn₄, hlW, hsW, hbdW⟩ := compileAxiomOrElim (boundDeg := boundDeg) st₃
      wA wB wC hvA hvB hvC hlA hlB hlC hsA hsB hsC hbdA hbdB hbdC
    refine ⟨st₄, e₄, w, by omega, hlW, ?_, fun hb => ?_⟩
    · rw [hsW]
      simp only [Bool.false_eq_true, ↓reduceIte, Proposition.falsityPoly, Proposition.truthPoly,
        map_sub, map_one, map_mul]
      ring
    · have hle := hbdW hb
      simp only [Bool.false_eq_true, ↓reduceIte, Proposition.size]
      omega

private theorem compileAxiom_tern [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (henv : EnvOK boundDeg st ρ env)
    (hunbound : ∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0)
    (A B C : Frege.Formula V) (isS : Bool) :
    AxiomCompiled φ F boundDeg st ρ env
      (if isS then
        Frege.Formula.imp (Frege.Formula.imp A (Frege.Formula.imp B C))
          (Frege.Formula.imp (Frege.Formula.imp A B) (Frege.Formula.imp A C))
      else
        Frege.Formula.imp (Frege.Formula.imp A C)
          (Frege.Formula.imp (Frege.Formula.imp B C) (Frege.Formula.imp (.or A B) C))) := by
  obtain ⟨st₁, e₁, env₁, rA, hn₁, he₁, hp₁, hd₁, hu₁, hvA, hlA, hsA, hbdA⟩ :=
    compileProp hboolF boundDeg st ρ env henv hunbound A
  obtain ⟨st₂, e₂, env₂, rB, hn₂, he₂, hp₂, hd₂, hu₂, hvB, hlB, hsB, hbdB⟩ :=
    compileProp hboolF boundDeg st₁ ρ env₁ he₁ hu₁ B
  obtain ⟨st₃, e₃, env₃, rC, hn₃, he₃, hp₃, hd₃, hu₃, hvC, hlC, hsC, hbdC⟩ :=
    compileProp hboolF boundDeg st₂ ρ env₂ he₂ hu₂ C
  let e13 : DAGExt st₁ st₃ := e₂.trans e₃
  obtain ⟨st₄, e₄, w, hn₄, hlW, hsW, hbdW⟩ :=
    compileAxiom_tern_combine st₃ ρ A B C isS (rA.lift e13) (rB.lift e₃) rC
      (by rw [VarWires.lift, e13.eval_lift, hvA]) (by rw [VarWires.lift, e₃.eval_lift, hvB]) hvC
      (by simpa only [VarWires.lift, e13.eval_lift] using hlA)
      (by simpa only [VarWires.lift, e₃.eval_lift] using hlB) hlC
      (by simpa only [VarWires.lift, e13.eval_lift] using hsA)
      (by simpa only [VarWires.lift, e₃.eval_lift] using hsB) hsC
      (fun hb => by simpa only [VarWires.lift, e13.eval_lift] using hbdA hb)
      (fun hb => by simpa only [VarWires.lift, e₃.eval_lift] using hbdB hb) hbdC
  refine ⟨st₄, ((e₁.trans e₂).trans e₃).trans e₄, liftEnv e₄ env₃, w, ?_, envOK_lift _ he₃,
    env_pres_tern hp₁ hp₂ hp₃,
    env_dom_tern hd₁ hd₂ hd₃
      (fun _ h => by cases isS <;> simp [Proposition.atoms, h])
      (fun _ h => by cases isS <;> simp [Proposition.atoms, h])
      (fun _ h => by cases isS <;> simp [Proposition.atoms, h]),
    fun u hu => hu₃ u (by simpa [liftEnv] using hu), hlW, hsW, hbdW⟩
  cases isS <;> simp only [↓reduceIte, Bool.false_eq_true, Proposition.size] <;> omega

private theorem compileAxiom_dne [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (henv : EnvOK boundDeg st ρ env)
    (hunbound : ∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0)
    (A : Frege.Formula V) :
    AxiomCompiled φ F boundDeg st ρ env
      (Frege.Formula.imp (Proposition.neg (Proposition.neg A)) A) := by
  obtain ⟨st₁, e₁, env₁, rA, hn₁, he₁, hp₁, hd₁, hu₁, _, hlA, hsA, hbdA⟩ :=
    compileProp hboolF boundDeg st ρ env henv hunbound A
  refine ⟨st₁, e₁, env₁, rA.bool, ?_, he₁, hp₁,
    fun u hu => (hd₁ u hu).imp id (fun hA => by simp [Proposition.atoms, hA]),
    hu₁, hlA, ?_, fun hb => ?_⟩
  · simp only [Proposition.size]
    omega
  · rw [hsA, Proposition.falsityPoly, Frege.Formula.imp, Proposition.truthPoly,
      Proposition.truthPoly_neg, Proposition.truthPoly_neg]
    simp only [map_sub, map_one, map_mul]
    ring
  · have hle := (hbdA hb).2
    simp only [Proposition.size]
    omega

private theorem compileAxiom [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (henv : EnvOK boundDeg st ρ env)
    (hunbound : ∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0)
    {ψ : Frege.Formula V} (hax : Frege.IsAxiom ψ) :
    AxiomCompiled φ F boundDeg st ρ env ψ := by
  cases hax with
  | k A B =>
    refine compileAxiom_binMul hboolF boundDeg st ρ env henv hunbound A B _ false
      (fun _ h => by simp [Proposition.atoms, h]) (fun _ h => by simp [Proposition.atoms, h]) ?_ ?_
    · simp only [Proposition.size]
      omega
    · simp only [Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul,
        Bool.false_eq_true, ↓reduceIte]
      ring
  | s A B C => exact compileAxiom_tern hboolF boundDeg st ρ env henv hunbound A B C true
  | dne A => exact compileAxiom_dne hboolF boundDeg st ρ env henv hunbound A
  | andElimL A B =>
    refine compileAxiom_binMul hboolF boundDeg st ρ env henv hunbound A B _ false
      (fun _ h => by simp [Proposition.atoms, h]) (fun _ h => by simp [Proposition.atoms, h]) ?_ ?_
    · simp only [Proposition.size]
      omega
    · simp only [Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul,
        Bool.false_eq_true, ↓reduceIte]
      ring
  | andElimR A B =>
    refine compileAxiom_binMul hboolF boundDeg st ρ env henv hunbound B A _ false
      (fun _ h => by simp [Proposition.atoms, h]) (fun _ h => by simp [Proposition.atoms, h]) ?_ ?_
    · simp only [Proposition.size]
      omega
    · simp only [Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul,
        Bool.false_eq_true, ↓reduceIte]
      ring
  | andIntro A B => exact compileAxiom_andIntro hboolF boundDeg st ρ env henv hunbound A B
  | orIntroL A B =>
    refine compileAxiom_binMul hboolF boundDeg st ρ env henv hunbound A B _ true
      (fun _ h => by simp [Proposition.atoms, h]) (fun _ h => by simp [Proposition.atoms, h]) ?_ ?_
    · simp only [Proposition.size]
      omega
    · simp only [Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul,
        ↓reduceIte]
      ring
  | orIntroR A B =>
    refine compileAxiom_binMul hboolF boundDeg st ρ env henv hunbound B A _ true
      (fun _ h => by simp [Proposition.atoms, h]) (fun _ h => by simp [Proposition.atoms, h]) ?_ ?_
    · simp only [Proposition.size]
      omega
    · simp only [Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul,
        ↓reduceIte]
      ring
  | orElim A B C => exact compileAxiom_tern hboolF boundDeg st ρ env henv hunbound A B C false

/-! ### 7. Shared-DAG compilation of `EF.IsProof` and `Frege.IsProof` -/

private def ClauseHandler (φ : CNF V) (F : List (MvPolynomial V R)) [DecidableEq V]
    (st₀ : DAGState V R F.length) (baseDeg : ℕ) : Prop :=
  ∀ (st : DAGState V R F.length) (_ : DAGExt st₀ st) (c : Clause V), c ∈ φ →
    ∃ (st' : DAGState V R F.length) (_ : DAGExt st st') (w : Wire st'.n st'.g),
      st'.nodes ≤ st.nodes + 1 ∧
      IPS.IsLinearInAxioms (st'.eval w) ∧
      IPS.substAxioms F (st'.eval w) = c.toFormula.falsityPoly R ∧
      (st'.eval w).totalDegree ≤ baseDeg

private def EFCompiled [DecidableEq V] (φ : CNF V) (F : List (MvPolynomial V R))
    (st₀ : DAGState V R F.length) (L : List (Frege.Formula V)) : Prop :=
  ∃ (st : DAGState V R F.length) (_ : DAGExt st₀ st) (ρ : V → MvPolynomial V R)
    (env : VarEnv V st.n st.g) (out : Fin L.length → Wire st.n st.g),
    st.nodes ≤ st₀.nodes + 23 * Frege.proofSize L ∧
    EnvOK false st ρ env ∧
    (∀ u ∈ φ.vars, ρ u = X u) ∧
    (∀ u, env u ≠ none → u ∈ φ.vars ∨ ∃ χ ∈ L, u ∈ χ.atoms) ∧
    (∀ u, env u = none → ρ u = if u ∈ φ.vars then X u else 0) ∧
    (∀ k : Fin L.length,
      IPS.IsLinearInAxioms (st.eval (out k)) ∧
      IPS.substAxioms F (st.eval (out k)) = aeval ρ ((L.get k).falsityPoly R))

private theorem compileEF_hyp [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} (hclause : ClauseHandler φ F st₀ baseDeg)
    {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    (hψ : ψ ∈ φ.map Clause.toFormula) (ih : EFCompiled φ F st₀ L) :
    EFCompiled φ F st₀ (ψ :: L) := by
  obtain ⟨st, e₀, ρ, env, out, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hψ
  obtain ⟨st', ext, wc, hnc, hlin_c, hsub_c, _⟩ := hclause st e₀ c hc
  have hρc : aeval ρ (c.toFormula.falsityPoly R) = c.toFormula.falsityPoly R := by
    have hcongr : ∀ u ∈ c.toFormula.atoms, ρ u = X u := fun u hu => by
      obtain ⟨b, hb⟩ := mem_atoms_toFormula_iff.1 hu
      exact hρφ u (CNF.mem_vars.2 ⟨c, hc, b, hb⟩)
    rw [Proposition.aeval_falsityPoly_congr hcongr, aeval_X_left_apply]
  refine ⟨st', e₀.trans ext, ρ, liftEnv ext env, Fin.cases wc (fun k => ext.lift (out k)),
    ?_, envOK_lift ext henv, hρφ, ?_, fun u hu => hub u (by simpa [liftEnv] using hu),
    fun k => Fin.cases ⟨hlin_c, hsub_c.trans hρc.symm⟩
      (fun k' => by
        simpa only [Fin.cases_succ, ext.eval_lift, List.get_eq_getElem, Fin.val_succ,
          List.getElem_cons_succ] using hinv k') k⟩
  · have hpos := prop_size_pos c.toFormula
    simp only [Frege.proofSize_cons]
    omega
  · intro u hu
    simp only [liftEnv, ne_eq, Option.map_eq_none_iff] at hu
    exact (hdom u hu).imp_right fun ⟨χ, hχ, huχ⟩ => ⟨χ, List.mem_cons_of_mem _ hχ, huχ⟩

private theorem compileEF_ax [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    (hax : Frege.IsAxiom ψ) (ih : EFCompiled φ F st₀ L) :
    EFCompiled φ F st₀ (ψ :: L) := by
  obtain ⟨st, e₀, ρ, env, out, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  obtain ⟨st', ext, env', w, hna, henv', _, hdom', hub', hlin_w, hsub_w, _⟩ :=
    compileAxiom hboolF false st ρ env henv hub hax
  refine ⟨st', e₀.trans ext, ρ, env', Fin.cases w (fun k => ext.lift (out k)),
    ?_, henv', hρφ, ?_, hub',
    fun k => Fin.cases ⟨hlin_w, hsub_w⟩
      (fun k' => by
        simpa only [Fin.cases_succ, ext.eval_lift, List.get_eq_getElem, Fin.val_succ,
          List.getElem_cons_succ] using hinv k') k⟩
  · simp only [Frege.proofSize_cons]
    omega
  · intro u hu
    rcases hdom' u hu with h0 | hψ
    · exact (hdom u h0).imp_right fun ⟨χ, hχ, huχ⟩ => ⟨χ, List.mem_cons_of_mem _ hχ, huχ⟩
    · exact Or.inr ⟨ψ, List.mem_cons_self, hψ⟩

private theorem compileEF_mp [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {L : List (Frege.Formula V)} {ψ χ : Frege.Formula V}
    (hψ : ψ ∈ L) (himp : Frege.Formula.imp ψ χ ∈ L) (ih : EFCompiled φ F st₀ L) :
    EFCompiled φ F st₀ (χ :: L) := by
  obtain ⟨st, e₀, ρ, env, out, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  obtain ⟨k₁, hk₁⟩ := List.mem_iff_get.1 hψ
  obtain ⟨k₂, hk₂⟩ := List.mem_iff_get.1 himp
  obtain ⟨st₁, e₁, env₁, rχ, hn₁, henv₁, _, hdom₁, hub₁, hvχ, _, _, _⟩ :=
    compileProp hboolF false st ρ env henv hub χ
  obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addOneSub rχ.val
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addMul w₂ (e₂.lift (e₁.lift (out k₁)))
  obtain ⟨st₄, e₄, w₄, hn₄, hw₄⟩ := st₃.addAdd w₃ (e₃.lift (e₂.lift (e₁.lift (out k₂))))
  let eTail : DAGExt st₁ st₄ := (e₂.trans e₃).trans e₄
  let ext : DAGExt st st₄ := e₁.trans eTail
  obtain ⟨hl₁, hs₁⟩ := hinv k₁
  obtain ⟨hl₂, hs₂⟩ := hinv k₂
  rw [hk₁] at hs₁
  rw [hk₂] at hs₂
  have hev : st₄.eval w₄ =
      rename Sum.inl (1 - aeval ρ (χ.truthPoly R)) * st.eval (out k₁) + st.eval (out k₂) := by
    rw [hw₄, hw₃, hw₂, hvχ, e₂.eval_lift, e₁.eval_lift,
      e₃.eval_lift, e₂.eval_lift, e₁.eval_lift, rename_one_sub]
  have hsub_new : IPS.substAxioms F (st₄.eval w₄) = aeval ρ (χ.falsityPoly R) := by
    rw [hev, substAxioms_add, substAxioms_mul, substAxioms_rename_inl, hs₁, hs₂,
      Proposition.falsityPoly, Proposition.falsityPoly, Proposition.falsityPoly,
      Frege.Formula.imp, Proposition.truthPoly]
    simp only [map_sub, map_one, map_mul]
    ring
  refine ⟨st₄, e₀.trans ext, ρ, liftEnv eTail env₁, Fin.cases w₄ (fun k => ext.lift (out k)),
    ?_, envOK_lift eTail henv₁, hρφ, ?_, fun u hu => hub₁ u (by simpa [liftEnv] using hu),
    fun k => Fin.cases ⟨hev ▸ (hl₁.rename_inl_mul _).add hl₂, hsub_new⟩
      (fun k' => by
        simpa only [Fin.cases_succ, ext.eval_lift, List.get_eq_getElem, Fin.val_succ,
          List.getElem_cons_succ] using hinv k') k⟩
  · have hpos := prop_size_pos χ
    simp only [Frege.proofSize_cons]
    omega
  · intro u hu
    simp only [liftEnv, ne_eq, Option.map_eq_none_iff] at hu
    rcases hdom₁ u hu with h0 | hχ
    · exact (hdom u h0).imp_right fun ⟨ξ, hξ, huξ⟩ => ⟨ξ, List.mem_cons_of_mem _ hξ, huξ⟩
    · exact Or.inr ⟨χ, List.mem_cons_self, hχ⟩

private theorem compileEF_ext_build {F : List (MvPolynomial V R)}
    (st₁ : DAGState V R F.length) (rψ : VarWires st₁.n st₁.g) {tψ : MvPolynomial V R}
    (hv_val : st₁.eval rψ.val = rename Sum.inl tψ) :
    ∃ (st₇ : DAGState V R F.length) (_ : DAGExt st₁ st₇) (w₇ : Wire st₇.n st₇.g),
      st₇.nodes = st₁.nodes + 11 ∧
      st₇.eval w₇ = rename Sum.inl (2 - tψ * (1 - tψ)) * st₁.eval rψ.bool := by
  obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addConst 1
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addAdd w₂ w₂
  obtain ⟨st₄, e₄, w₄, hn₄, hw₄⟩ := st₃.addOneSub (e₃.lift (e₂.lift rψ.val))
  obtain ⟨st₅, e₅, w₅, hn₅, hw₅⟩ := st₄.addMul (e₄.lift (e₃.lift (e₂.lift rψ.val))) w₄
  obtain ⟨st₆, e₆, w₆, hn₆, hw₆⟩ := st₅.addSub (e₅.lift (e₄.lift w₃)) w₅
  let e16 : DAGExt st₁ st₆ := (((e₂.trans e₃).trans e₄).trans e₅).trans e₆
  obtain ⟨st₇, e₇, w₇, hn₇, hw₇⟩ := st₆.addMul w₆ (e16.lift rψ.bool)
  refine ⟨st₇, e16.trans e₇, w₇, by omega, ?_⟩
  rw [hw₇, hw₆, e₅.eval_lift, e₄.eval_lift, hw₃, hw₂, hw₅, hw₄, e₃.eval_lift, e₂.eval_lift,
    e₄.eval_lift, e₃.eval_lift, e₂.eval_lift, hv_val, e16.eval_lift]
  simp only [map_sub, map_ofNat, map_mul, map_one, one_add_one_eq_two]

private theorem envOK_update_false [DecidableEq V] {F : List (MvPolynomial V R)}
    {st₁ st₇ : DAGState V R F.length} (eTail : DAGExt st₁ st₇)
    {ρ : V → MvPolynomial V R} {env₁ : VarEnv V st₁.n st₁.g} (henv₁ : EnvOK false st₁ ρ env₁)
    (v : V) (rψ : VarWires st₁.n st₁.g) (tψ : MvPolynomial V R)
    (hv_val : st₁.eval rψ.val = rename Sum.inl tψ)
    (hv_blin : IPS.IsLinearInAxioms (st₁.eval rψ.bool))
    (hv_bsub : IPS.substAxioms F (st₁.eval rψ.bool) = tψ * (1 - tψ)) :
    EnvOK false st₇ (Function.update ρ v tψ)
      (Function.update (liftEnv eTail env₁) v (some (rψ.lift eTail))) := by
  intro u vw hvw
  by_cases huv : u = v
  · subst huv
    simp only [Function.update_self, Option.some.injEq] at hvw
    subst hvw
    exact ⟨by simp [VarWires.lift, eTail.eval_lift, hv_val],
      by simp [VarWires.lift, eTail.eval_lift, hv_blin],
      by simp [VarWires.lift, eTail.eval_lift, hv_bsub], fun hb => by cases hb⟩
  · simp only [Function.update_of_ne huv] at hvw
    obtain ⟨h1, h2, h3, _⟩ := envOK_lift eTail henv₁ u vw hvw
    exact ⟨by simpa [Function.update_of_ne huv] using h1, h2,
      by simpa [Function.update_of_ne huv] using h3, fun hb => by cases hb⟩

private theorem compileEF_ext [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {L : List (Frege.Formula V)} {v : V} {ψ : Frege.Formula V}
    (hvψ : v ∉ ψ.atoms) (hvΓ : ∀ γ ∈ φ.map Clause.toFormula, v ∉ γ.atoms)
    (hvL : ∀ χ ∈ L, v ∉ χ.atoms) (ih : EFCompiled φ F st₀ L) :
    EFCompiled φ F st₀ (Frege.Formula.iff (Frege.Formula.var v) ψ :: L) := by
  obtain ⟨st, e₀, ρ, env, out, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  have hvφ : v ∉ φ.vars := notMem_cnf_vars_of_forall_toFormula hvΓ
  obtain ⟨st₁, e₁, env₁, rψ, hn₁, henv₁, _, hdom₁, hub₁, hv_val, hv_blin, hv_bsub, _⟩ :=
    compileProp hboolF false st ρ env henv hub ψ
  let tψ : MvPolynomial V R := aeval ρ (ψ.truthPoly R)
  obtain ⟨st₇, eTail, w₇, hnTail, hev_w7⟩ := compileEF_ext_build st₁ rψ hv_val
  let ext : DAGExt st st₇ := e₁.trans eTail
  let ρ' : V → MvPolynomial V R := Function.update ρ v tψ
  let env' : VarEnv V st₇.n st₇.g := Function.update (liftEnv eTail env₁) v (some (rψ.lift eTail))
  have htψ_congr : aeval ρ' (ψ.truthPoly R) = tψ :=
    Proposition.aeval_truthPoly_congr fun u hu => by
      have huv : u ≠ v := fun h => hvψ (h ▸ hu)
      simp only [ρ', Function.update_of_ne huv]
  have hsub_new : IPS.substAxioms F (st₇.eval w₇) =
      aeval ρ' ((Frege.Formula.iff (Frege.Formula.var v) ψ).falsityPoly R) := by
    rw [hev_w7, substAxioms_mul, substAxioms_rename_inl, hv_bsub, Proposition.falsityPoly,
      Frege.Formula.iff, Frege.Formula.var]
    simp only [Proposition.truthPoly, map_sub, map_one, map_mul, aeval_X, ρ', Function.update_self]
    rw [show aeval (Function.update ρ v tψ) (ψ.truthPoly R) = tψ from htψ_congr]
    ring
  refine ⟨st₇, e₀.trans ext, ρ', env', Fin.cases w₇ (fun k => ext.lift (out k)),
    ?_, envOK_update_false eTail henv₁ v rψ tψ hv_val hv_blin hv_bsub, ?_, ?_, ?_, ?_⟩
  · simp only [Frege.proofSize_cons, Frege.Formula.size_iff, Proposition.size]
    omega
  · intro u hu
    have huv : u ≠ v := fun h => hvφ (h ▸ hu)
    simp only [ρ', Function.update_of_ne huv]
    exact hρφ u hu
  · intro u hu
    by_cases huv : u = v
    · subst huv
      exact Or.inr ⟨Frege.Formula.iff (Frege.Formula.var u) ψ, List.mem_cons_self,
        by simp [Frege.Formula.iff, Frege.Formula.var, Proposition.atoms]⟩
    · simp only [env', Function.update_of_ne huv, liftEnv, ne_eq, Option.map_eq_none_iff] at hu
      rcases hdom₁ u hu with h0 | hψ
      · exact (hdom u h0).imp_right fun ⟨χ, hχ, huχ⟩ => ⟨χ, List.mem_cons_of_mem _ hχ, huχ⟩
      · exact Or.inr ⟨Frege.Formula.iff (Frege.Formula.var v) ψ, List.mem_cons_self,
          by simp [Frege.Formula.iff, Proposition.atoms, hψ]⟩
  · intro u hu
    have huv : u ≠ v := by
      rintro rfl
      simp [env'] at hu
    simp only [env', Function.update_of_ne huv, liftEnv, Option.map_eq_none_iff] at hu
    simp only [ρ', Function.update_of_ne huv]
    exact hub₁ u hu
  · intro k
    refine Fin.cases ⟨hev_w7 ▸ hv_blin.rename_inl_mul _, hsub_new⟩ (fun k' => ?_) k
    obtain ⟨hlk, hsk⟩ := hinv k'
    refine ⟨by simpa only [Fin.cases_succ, ext.eval_lift] using hlk, ?_⟩
    simp only [Fin.cases_succ, ext.eval_lift, hsk]
    exact Proposition.aeval_falsityPoly_congr fun u hu => by
      have huv : u ≠ v := fun h => hvL _ (List.get_mem L k') (h ▸ hu)
      simp only [ρ', Function.update_of_ne huv]

private theorem compileEF_program [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (st₀ : DAGState V R F.length) (baseDeg : ℕ) (hclause : ClauseHandler φ F st₀ baseDeg)
    {L : List (Frege.Formula V)} (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) :
    EFCompiled φ F st₀ L := by
  induction hL with
  | nil =>
    exact ⟨st₀, DAGExt.refl st₀, fun u => if u ∈ φ.vars then X u else 0, fun _ => none,
      fun k => k.elim0, by simp, (fun _ _ h => by cases h), (fun u hu => by simp [hu]),
      (fun _ h => absurd rfl h), (fun _ _ => rfl), fun k => k.elim0⟩
  | hyp _ hψ ih => exact compileEF_hyp hclause hψ ih
  | ax _ hax ih => exact compileEF_ax hboolF hax ih
  | mp _ hψ himp ih => exact compileEF_mp hboolF hψ himp ih
  | ext _ hvψ hvΓ _ hvL ih => exact compileEF_ext hboolF hvψ hvΓ hvL ih

private def FregeCompiled [DecidableEq V] (φ : CNF V) (F : List (MvPolynomial V R))
    (st₀ : DAGState V R F.length) (baseDeg : ℕ) (L : List (Frege.Formula V)) : Prop :=
  let ρ : V → MvPolynomial V R := fun u => if u ∈ φ.vars then X u else 0
  ∃ (st : DAGState V R F.length) (_ : DAGExt st₀ st) (env : VarEnv V st.n st.g)
    (out : Fin L.length → Wire st.n st.g),
    st.nodes ≤ st₀.nodes + 23 * Frege.proofSize L ∧
    EnvOK true st ρ env ∧
    (∀ k : Fin L.length,
      IPS.IsLinearInAxioms (st.eval (out k)) ∧
      IPS.substAxioms F (st.eval (out k)) = aeval ρ ((L.get k).falsityPoly R) ∧
      (st.eval (out k)).totalDegree ≤ Frege.proofSize L + baseDeg)

private theorem compileFrege_hyp [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} (hclause : ClauseHandler φ F st₀ baseDeg)
    {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    (hψ : ψ ∈ φ.map Clause.toFormula) (ih : FregeCompiled φ F st₀ baseDeg L) :
    FregeCompiled φ F st₀ baseDeg (ψ :: L) := by
  let ρ : V → MvPolynomial V R := fun u => if u ∈ φ.vars then X u else 0
  obtain ⟨st, e₀, env, out, hn, henv, hinv⟩ := ih
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hψ
  obtain ⟨st', ext, wc, hnc, hlin_c, hsub_c, hdeg_c⟩ := hclause st e₀ c hc
  have hρc : aeval ρ (c.toFormula.falsityPoly R) = c.toFormula.falsityPoly R := by
    have hcongr : ∀ u ∈ c.toFormula.atoms, ρ u = X u := fun u hu => by
      obtain ⟨b, hb⟩ := mem_atoms_toFormula_iff.1 hu
      simp [ρ, CNF.mem_vars.2 ⟨c, hc, b, hb⟩]
    rw [Proposition.aeval_falsityPoly_congr hcongr, aeval_X_left_apply]
  refine ⟨st', e₀.trans ext, liftEnv ext env, Fin.cases wc (fun k => ext.lift (out k)),
    ?_, envOK_lift ext henv, fun k => ?_⟩
  · have hpos := prop_size_pos c.toFormula
    simp only [Frege.proofSize_cons]
    omega
  · refine Fin.cases ⟨hlin_c, hsub_c.trans hρc.symm, hdeg_c.trans (by omega)⟩ (fun k' => ?_) k
    obtain ⟨h1, h2, h3⟩ := hinv k'
    refine ⟨by simpa only [Fin.cases_succ, ext.eval_lift] using h1,
      by
        simpa only [Fin.cases_succ, ext.eval_lift, List.get_eq_getElem, Fin.val_succ,
          List.getElem_cons_succ] using h2, ?_⟩
    simp only [Fin.cases_succ, ext.eval_lift, Frege.proofSize_cons]
    omega

private theorem compileFrege_ax [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    (hax : Frege.IsAxiom ψ) (ih : FregeCompiled φ F st₀ baseDeg L) :
    FregeCompiled φ F st₀ baseDeg (ψ :: L) := by
  let ρ : V → MvPolynomial V R := fun u => if u ∈ φ.vars then X u else 0
  obtain ⟨st, e₀, env, out, hn, henv, hinv⟩ := ih
  obtain ⟨st', ext, env', w, hna, henv', _, _, _, hlin_w, hsub_w, hdeg_w⟩ :=
    compileAxiom hboolF true st ρ env henv (fun _ _ => rfl) hax
  refine ⟨st', e₀.trans ext, env', Fin.cases w (fun k => ext.lift (out k)),
    ?_, henv', fun k => ?_⟩
  · simp only [Frege.proofSize_cons]
    omega
  · refine Fin.cases ⟨hlin_w, hsub_w, ?_⟩ (fun k' => ?_) k
    · have hle := hdeg_w rfl
      simp only [Fin.cases_zero, Frege.proofSize_cons]
      omega
    · obtain ⟨h1, h2, h3⟩ := hinv k'
      refine ⟨by simpa only [Fin.cases_succ, ext.eval_lift] using h1,
        by
        simpa only [Fin.cases_succ, ext.eval_lift, List.get_eq_getElem, Fin.val_succ,
          List.getElem_cons_succ] using h2, ?_⟩
      simp only [Fin.cases_succ, ext.eval_lift, Frege.proofSize_cons]
      omega

private theorem compileFrege_mp [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} {L : List (Frege.Formula V)}
    {ψ χ : Frege.Formula V} (hψ : ψ ∈ L) (himp : Frege.Formula.imp ψ χ ∈ L)
    (ih : FregeCompiled φ F st₀ baseDeg L) :
    FregeCompiled φ F st₀ baseDeg (χ :: L) := by
  let ρ : V → MvPolynomial V R := fun u => if u ∈ φ.vars then X u else 0
  obtain ⟨st, e₀, env, out, hn, henv, hinv⟩ := ih
  obtain ⟨k₁, hk₁⟩ := List.mem_iff_get.1 hψ
  obtain ⟨k₂, hk₂⟩ := List.mem_iff_get.1 himp
  obtain ⟨st₁, e₁, env₁, rχ, hn₁, henv₁, _, _, _, hvχ, _, _, hbdχ⟩ :=
    compileProp hboolF true st ρ env henv (fun _ _ => rfl) χ
  obtain ⟨st₂, e₂, w₂, hn₂, hw₂⟩ := st₁.addOneSub rχ.val
  obtain ⟨st₃, e₃, w₃, hn₃, hw₃⟩ := st₂.addMul w₂ (e₂.lift (e₁.lift (out k₁)))
  obtain ⟨st₄, e₄, w₄, hn₄, hw₄⟩ := st₃.addAdd w₃ (e₃.lift (e₂.lift (e₁.lift (out k₂))))
  let eTail : DAGExt st₁ st₄ := (e₂.trans e₃).trans e₄
  let ext : DAGExt st st₄ := e₁.trans eTail
  obtain ⟨hl₁, hs₁, hd₁⟩ := hinv k₁
  obtain ⟨hl₂, hs₂, hd₂⟩ := hinv k₂
  rw [hk₁] at hs₁
  rw [hk₂] at hs₂
  have hev : st₄.eval w₄ = (1 - st₁.eval rχ.val) * st.eval (out k₁) + st.eval (out k₂) := by
    rw [hw₄, hw₃, hw₂, e₂.eval_lift, e₁.eval_lift, e₃.eval_lift, e₂.eval_lift, e₁.eval_lift]
  have hlin_new : IPS.IsLinearInAxioms (st₄.eval w₄) := by
    rw [hev, hvχ, rename_one_sub]
    exact (hl₁.rename_inl_mul _).add hl₂
  have hsub_new : IPS.substAxioms F (st₄.eval w₄) = aeval ρ (χ.falsityPoly R) := by
    rw [hev, hvχ, rename_one_sub, substAxioms_add, substAxioms_mul,
      substAxioms_rename_inl, hs₁, hs₂, Proposition.falsityPoly, Proposition.falsityPoly,
      Proposition.falsityPoly, Frege.Formula.imp, Proposition.truthPoly]
    simp only [map_sub, map_one, map_mul]
    ring
  have hdeg_new : (st₄.eval w₄).totalDegree ≤ Frege.proofSize (χ :: L) + baseDeg := by
    rw [hev, Frege.proofSize_cons]
    exact totalDegree_add_le
      ((totalDegree_mul_le (totalDegree_one_sub_le (hbdχ rfl).1) hd₁).trans (by omega))
      (hd₂.trans (by omega))
  refine ⟨st₄, e₀.trans ext, liftEnv eTail env₁, Fin.cases w₄ (fun k => ext.lift (out k)),
    ?_, envOK_lift eTail henv₁, fun k => ?_⟩
  · have hpos := prop_size_pos χ
    simp only [Frege.proofSize_cons]
    omega
  · refine Fin.cases ⟨hlin_new, hsub_new, hdeg_new⟩ (fun k' => ?_) k
    obtain ⟨h1, h2, h3⟩ := hinv k'
    refine ⟨by simpa only [Fin.cases_succ, ext.eval_lift] using h1,
      by
        simpa only [Fin.cases_succ, ext.eval_lift, List.get_eq_getElem, Fin.val_succ,
          List.getElem_cons_succ] using h2, ?_⟩
    simp only [Fin.cases_succ, ext.eval_lift, Frege.proofSize_cons]
    omega

private theorem compileFrege_program [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (st₀ : DAGState V R F.length) (baseDeg : ℕ) (hclause : ClauseHandler φ F st₀ baseDeg)
    {L : List (Frege.Formula V)} (hL : Frege.IsProof (φ.map Clause.toFormula) L) :
    FregeCompiled φ F st₀ baseDeg L := by
  induction hL with
  | nil =>
    exact ⟨st₀, DAGExt.refl st₀, fun _ => none, fun k => k.elim0, by simp,
      (fun _ _ h => by cases h), fun k => k.elim0⟩
  | hyp _ hψ ih => exact compileFrege_hyp hclause hψ ih
  | ax _ hax ih => exact compileFrege_ax hboolF hax ih
  | mp _ hψ himp ih => exact compileFrege_mp hboolF hψ himp ih

private theorem dag_to_certificate {F : List (MvPolynomial V R)}
    (st : DAGState V R F.length) (w : Wire st.n st.g)
    (hlin : IPS.IsLinearInAxioms (st.eval w))
    (hsub : IPS.substAxioms F (st.eval w) = 1) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧
      C.size = st.nodes ∧
      C.degree = (st.eval w).totalDegree := by
  let cert : IPS.Certificate V R F.length :=
    ⟨st.n, st.wire, { program := st.prog, outputs := fun _ => w }⟩
  have hpoly : cert.poly = st.eval w := by
    simp only [IPS.Certificate.poly, Circuit.rename_polynomial, Circuit.eval, Function.comp_apply,
      DAGState.eval, cert]
  refine ⟨cert, ⟨⟨?_, ?_⟩, ?_⟩, rfl, ?_⟩
  · rw [hpoly]
    exact hlin.substZero_eq_zero
  · rw [hpoly]
    exact hsub
  · rw [hpoly]
    exact hlin
  · unfold IPS.Certificate.degree
    rw [hpoly]

private theorem clause_length_le_sum {φ : CNF V} {c : Clause V} (hc : c ∈ φ) :
    c.length ≤ (φ.map List.length).sum :=
  List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)

private theorem nodup_clause_handler [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hnodup : ∀ c ∈ φ, c.Nodup) (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F) :
    ClauseHandler φ F DAGState.empty 1 := by
  intro st _ c hc
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hφF c hc)
  obtain ⟨st', ext, w, hn, hw⟩ := st.addInput (Sum.inr idx)
  refine ⟨st', ext, w, by omega, ?_, ?_, ?_⟩
  · rw [hw]
    exact IPS.isLinearInAxioms_X_inr idx
  · rw [hw, IPS.substAxioms_X_inr, hidx,
      Clause.falsityPoly_toFormula_of_nodup (hnodup c hc)]
  · rw [hw]
    exact totalDegree_X_le _

private theorem precompiled_clause_handler [DecidableEq V] {φ : CNF V}
    {F : List (MvPolynomial V R)} {st₀ : DAGState V R F.length}
    {cw : Fin φ.length → Wire st₀.n st₀.g}
    (hcw : ∀ i : Fin φ.length,
      IPS.IsLinearInAxioms (st₀.eval (cw i)) ∧
      IPS.substAxioms F (st₀.eval (cw i)) = (φ.get i).toFormula.falsityPoly R ∧
      (st₀.eval (cw i)).totalDegree ≤ (φ.get i).length + 1) :
    ClauseHandler φ F st₀ ((φ.map List.length).sum + 1) := by
  intro st e₀ c hc
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
  obtain ⟨h1, h2, h3⟩ := hcw i
  refine ⟨st, DAGExt.refl st, e₀.lift (cw i), Nat.le_succ _, ?_, ?_, ?_⟩
  · rwa [e₀.eval_lift]
  · rwa [e₀.eval_lift]
  · rw [e₀.eval_lift]
    exact h3.trans (Nat.add_le_add_right (clause_length_le_sum (List.get_mem φ i)) 1)

end DAGBuilder

/-! ### 8. Public `EF ≤ IPS_LIN` and `Frege ≤ VP-IPS_LIN` simulation headlines -/

section PublicSimulations

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- **Tight linear-size `EF ≤ IPS_LIN` compilation for duplicate-free CNFs**
[GrochowPitassi2018]: over any `[DecidableEq V]` (including infinite `V`) and any commutative ring
`R`, every `EF` refutation `L` of a duplicate-free CNF `φ` compiles into a linear-in-axioms `IPS`
refutation of any input list `F` containing `φ.toBoolPolys R` and `boolAxiom u` for `u ∈ φ.vars`,
of node size at most `23 * Frege.proofSize L` (no dependence on `|φ|` or `|V|`). -/
theorem IPS.exists_isLinearRefutation_of_ef_of_nodup {φ : CNF V}
    {F : List (MvPolynomial V R)} {L : List (Frege.Formula V)}
    (hnodup : ∀ c ∈ φ, c.Nodup)
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧ C.size ≤ 23 * Frege.proofSize L := by
  obtain ⟨st, _, ρ, _, out, hn, _, _, _, _, hinv⟩ :=
    compileEF_program hboolF DAGState.empty 1 (nodup_clause_handler hnodup hφF) hL
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hbot
  obtain ⟨hl, hs⟩ := hinv k
  rw [hk, Proposition.falsityPoly_bot, map_one] at hs
  obtain ⟨C, hC, hCs, _⟩ := dag_to_certificate st (out k) hl hs
  exact ⟨C, hC, hCs.trans_le (by simpa [DAGState.empty, DAGState.nodes] using hn)⟩

/-- **General `EF ≤ IPS_LIN` compilation** [GrochowPitassi2018]: over any `[DecidableEq V]` and any
commutative ring `R`, every `EF` refutation `L` of an arbitrary CNF `φ` (allowing duplicate
literals) compiles into an `IPS_LIN` refutation of node size at most
`23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length`. -/
theorem IPS.exists_isLinearRefutation_of_ef {φ : CNF V}
    {F : List (MvPolynomial V R)} {L : List (Frege.Formula V)}
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧
      C.size ≤ 23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length := by
  obtain ⟨st₀, cw, hn₀, hcw⟩ := compileAllClauses φ hφF hboolF
  obtain ⟨st, _, ρ, _, out, hn, _, _, _, _, hinv⟩ :=
    compileEF_program hboolF st₀ ((φ.map List.length).sum + 1) (precompiled_clause_handler hcw) hL
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hbot
  obtain ⟨hl, hs⟩ := hinv k
  rw [hk, Proposition.falsityPoly_bot, map_one] at hs
  obtain ⟨C, hC, hCs, _⟩ := dag_to_certificate st (out k) hl hs
  exact ⟨C, hC, by omega⟩

variable [Fintype V]

/-- **Tight linear-size `EF ≤ IPS_LIN` simulation for duplicate-free CNFs** [GrochowPitassi2018]:
node size `≤ 23 * s` over every commutative ring `R` (no dependence on `|φ|` or `|V|`). -/
theorem CNF.ips_refutableInLinearSize_of_ef_of_nodup {φ : CNF V} {s : ℕ}
    (hnodup : ∀ c ∈ φ, c.Nodup) (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    IPS.RefutableInLinearSize (φ.toBoolPolys R ++ boolAxioms V R) (23 * s) := by
  obtain ⟨L, hL, hbot, hs⟩ := h
  obtain ⟨C, hC, hCs⟩ := IPS.exists_isLinearRefutation_of_ef_of_nodup hnodup
    (fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    (fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms (R := R) u)) hL hbot
  exact ⟨C, hC, hCs.trans (Nat.mul_le_mul_left 23 hs)⟩

/-- **`EF ≤ IPS_LIN` CNF refutation simulation** [GrochowPitassi2018] (arbitrary CNF, arbitrary
commutative ring `R`). -/
theorem CNF.ips_refutableInLinearSize_of_ef {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    IPS.RefutableInLinearSize (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * s + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length) := by
  obtain ⟨L, hL, hbot, hs⟩ := h
  obtain ⟨C, hC, hCs⟩ := IPS.exists_isLinearRefutation_of_ef
    (fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    (fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms (R := R) u)) hL hbot
  exact ⟨C, hC, hCs.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 23 hs) _) _)⟩

/-- **`Frege ≤ VP-IPS_LIN` for duplicate-free CNFs** [GrochowPitassi2018]: simultaneous linear
circuit size (`≤ 23 * Frege.proofSize L`) and linear formal certificate degree
(`≤ Frege.proofSize L + 1`) over every commutative ring `R`. -/
theorem CNF.ips_refutableInLinearSizeAndDegree_of_frege_of_nodup {φ : CNF V}
    {L : List (Frege.Formula V)} (hnodup : ∀ c ∈ φ, c.Nodup)
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    IPS.RefutableInLinearSizeAndDegree (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * Frege.proofSize L) (Frege.proofSize L + 1) := by
  have hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  have hboolF : ∀ u ∈ φ.vars,
      (boolAxiom u : MvPolynomial V R) ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms u)
  obtain ⟨st, _, _, out, hn, _, hinv⟩ :=
    compileFrege_program hboolF DAGState.empty 1 (nodup_clause_handler hnodup hφF) hL
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hbot
  obtain ⟨hl, hs, hd⟩ := hinv k
  rw [hk, Proposition.falsityPoly_bot, map_one] at hs
  obtain ⟨C, hC, hCs, hCd⟩ := dag_to_certificate st (out k) hl hs
  exact ⟨C, hC, hCs.trans_le (by simpa [DAGState.empty, DAGState.nodes] using hn),
    hCd.trans_le hd⟩

/-- **`Frege ≤ VP-IPS_LIN` (general CNF)** [GrochowPitassi2018]: simultaneous polynomial size and
polynomial formal certificate degree over every commutative ring `R`. -/
theorem CNF.ips_refutableInLinearSizeAndDegree_of_frege {φ : CNF V}
    {L : List (Frege.Formula V)}
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    IPS.RefutableInLinearSizeAndDegree (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length)
      (Frege.proofSize L + (φ.map List.length).sum + 1) := by
  have hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  have hboolF : ∀ u ∈ φ.vars,
      (boolAxiom u : MvPolynomial V R) ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms u)
  obtain ⟨st₀, cw, hn₀, hcw⟩ := compileAllClauses φ hφF hboolF
  obtain ⟨st, _, _, out, hn, _, hinv⟩ :=
    compileFrege_program hboolF st₀ ((φ.map List.length).sum + 1)
      (precompiled_clause_handler hcw) hL
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hbot
  obtain ⟨hl, hs, hd⟩ := hinv k
  rw [hk, Proposition.falsityPoly_bot, map_one] at hs
  obtain ⟨C, hC, hCs, hCd⟩ := dag_to_certificate st (out k) hl hs
  exact ⟨C, hC, by omega, hCd.trans_le hd⟩

end PublicSimulations

end Cslib.Logic.PL
