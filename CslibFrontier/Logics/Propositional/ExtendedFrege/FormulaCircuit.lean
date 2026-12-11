/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Frege.ListConnectives
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Logics.Propositional.ExtendedFrege.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formula-to-De-Morgan-Circuit Compiler and `Frege` Wire-Extension Equivalence

Compiles arbitrary propositional formulas `ψ : Formula (Fin N)` into linear-size De Morgan
circuits (`size ≤ 2 * ψ.size`) and constructs cubic-size `Frege` proofs establishing the
equivalence between the compiled circuit's output wire (under its wire-extension equations
`EF.circuitExtLines`) and the original formula `ψ`.

## Main definitions

* `Cslib.Logic.PL.EF.wireCastLE`: embeds wires from a `g₁`-gate namespace into `g₂ ≥ g₁`.
* `Cslib.Logic.PL.EF.ProgramExtends`: inductive witness that one straight-line program extends
  another solely by appending gates.
* `Cslib.Logic.PL.EF.CompiledProgram`, `Cslib.Logic.PL.EF.compileFormulaStep`,
  `Cslib.Logic.PL.EF.compileFormula`: linear-size formula-to-De-Morgan-circuit compiler.
* `Cslib.Logic.PL.EF.constFalseCircuit`, `Cslib.Logic.PL.EF.constTrueCircuit`: 1-gate constant
  De Morgan circuits.

## Main results

* `Cslib.Logic.PL.EF.size_compileFormula_le`: `(compileFormula ψ).size ≤ 2 * ψ.size`.
* `Cslib.Logic.PL.EF.eval_compileFormula`: semantic correctness of `compileFormula`.
* `Cslib.Logic.PL.EF.exists_frege_circuitExt_iff_compileFormulaStep`: inductive `Frege`
  equivalence `andList (circuitExtLines w q) → (var (w out) ↔ ψ.subst ...)`.
* `Cslib.Logic.PL.EF.exists_frege_circuitExt_imp_compileFormula`: root specialization giving an
  `O((ψ.size + 1) ^ 3)`-symbol `Frege` proof from wire extensions and the output wire to `ψ`.
-/

public section

namespace Cslib.Logic.PL.EF

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Frege Formula

/-! ### Wire embeddings, program extensions, and the formula compiler -/

/-- Cast a wire from a `g₁`-gate namespace into a `g₂`-gate namespace (`g₁ ≤ g₂`). -/
@[expose] def wireCastLE {N g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : Wire N g₁ → Wire N g₂
  | .input i => .input i
  | .gate j => .gate ⟨j.val, j.isLt.trans_le h⟩

/-- Casting wires along `g ≤ g` is the identity. -/
theorem wireCastLE_eq_id {N g : ℕ} (h : g ≤ g) (u : Wire N g) : wireCastLE h u = u := by
  cases u <;> rfl

/-- Casting wires along `le_rfl` is the identity. -/
theorem wireCastLE_refl {N g : ℕ} (u : Wire N g) : wireCastLE le_rfl u = u :=
  wireCastLE_eq_id le_rfl u

/-- Casting wires is transitive in the gate-count bound. -/
theorem wireCastLE_trans {N g₁ g₂ g₃ : ℕ} (h₁ : g₁ ≤ g₂) (h₂ : g₂ ≤ g₃) (u : Wire N g₁) :
    wireCastLE h₂ (wireCastLE h₁ u) = wireCastLE (h₁.trans h₂) u := by
  cases u <;> rfl

/-- Post-composing `wireCastLE` with `Wire.castSucc` equals `wireCastLE` at `g₂ + 1`. -/
theorem wireCastSucc_comp_castLE {N g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (u : Wire N g₁) :
    (wireCastLE h u).castSucc = wireCastLE (Nat.le_succ_of_le h) u := by
  cases u <;> rfl

/-- Pre-composing `wireCastLE` with `Wire.castSucc` drops the extra gate bound. -/
theorem wireCastLE_castSucc {N g₁ g₂ : ℕ} (h : g₁ + 1 ≤ g₂) (u : Wire N g₁) :
    wireCastLE h u.castSucc = wireCastLE (Nat.le_of_succ_le h) u := by
  cases u <;> rfl

/-- `ProgramExtends p q h` asserts that `q` is obtained from `p` strictly by appending gates. -/
inductive ProgramExtends {N : ℕ} :
    ∀ {g g' : ℕ}, Program Boolean.signature N g → Program Boolean.signature N g' → g ≤ g' → Prop
  | refl {g} (p : Program Boolean.signature N g) : ProgramExtends p p le_rfl
  | step {g g'} {p : Program Boolean.signature N g} {q : Program Boolean.signature N g'}
      {h : g ≤ g'} (hex : ProgramExtends p q h) (line : Line Boolean.signature N g') :
      ProgramExtends p (q.gate line) (Nat.le_succ_of_le h)

/-- Transitivity of `ProgramExtends`. -/
theorem ProgramExtends.trans {N g₁ g₂ g₃ : ℕ} {p : Program Boolean.signature N g₁}
    {q : Program Boolean.signature N g₂} {r : Program Boolean.signature N g₃}
    {h₁ : g₁ ≤ g₂} {h₂ : g₂ ≤ g₃} (e₁ : ProgramExtends p q h₁) (e₂ : ProgramExtends q r h₂) :
    ProgramExtends p r (h₁.trans h₂) := by
  revert e₁
  induction e₂ with
  | refl _ => exact fun e₁ => e₁
  | step _ line ih => exact fun e₁ => .step (ih e₁) line

/-- Appending gates preserves trace values on all earlier wires. -/
theorem ProgramExtends.trace_eq {N g₁ g₂ : ℕ} {p : Program Boolean.signature N g₁}
    {q : Program Boolean.signature N g₂} {h : g₁ ≤ g₂} (hex : ProgramExtends p q h)
    (x : BitString N) (u : Wire N g₁) :
    q.trace Boolean.interpretation x (wireCastLE h u) = p.trace Boolean.interpretation x u := by
  induction hex with
  | refl _ => rw [wireCastLE_refl]
  | step hex' line ih =>
    rename_i h'
    rw [← wireCastSucc_comp_castLE h' u, Program.trace_gate_castSucc, ih]

/-- Every wire-extension equation of `p` also belongs to `circuitExtLines w q` when `q` extends
`p`. -/
theorem ProgramExtends.mem_circuitExtLines {V : Type*} {N g₁ g₂ : ℕ}
    {p : Program Boolean.signature N g₁} {q : Program Boolean.signature N g₂} {h : g₁ ≤ g₂}
    (hex : ProgramExtends p q h) (w : Wire N g₂ → V) {χ : Formula V}
    (hχ : χ ∈ circuitExtLines (w ∘ wireCastLE h) p) :
    χ ∈ circuitExtLines w q := by
  induction hex with
  | refl _ =>
    have hw : w ∘ wireCastLE le_rfl = w := funext fun u => congrArg w (wireCastLE_refl u)
    rwa [hw] at hχ
  | step hex' line ih =>
    rename_i h'
    rw [circuitExtLines_gate]
    refine List.mem_cons_of_mem _ (ih (w ∘ Wire.castSucc) ?_)
    have hw : (w ∘ Wire.castSucc) ∘ wireCastLE h' =
        w ∘ wireCastLE (Nat.le_succ_of_le h') := by
      funext u
      change w (wireCastLE h' u).castSucc = _
      rw [wireCastSucc_comp_castLE]
      rfl
    rwa [hw]

/-- Output of compiling a formula onto an existing `g`-gate De Morgan straight-line program. -/
structure CompiledProgram (N g : ℕ) : Type where
  /-- New gate count `size ≥ g`. -/
  size : ℕ
  /-- Monotonicity of gate count. -/
  le_size : g ≤ size
  /-- Extended De Morgan straight-line program. -/
  program : Program Boolean.signature N size
  /-- Output wire computing the compiled formula. -/
  out : Wire N size

/-- Compile `ψ : Formula (Fin N)` onto an existing `g`-gate De Morgan program `p` by appending at
most `2 * ψ.size` gates. -/
@[expose] def compileFormulaStep {N : ℕ} :
    {g : ℕ} → Program Boolean.signature N g → Formula (Fin N) → CompiledProgram N g
  | g, p, .atom i => ⟨g, le_rfl, p, .input i⟩
  | g, p, .falsum =>
    ⟨g + 1, Nat.le_succ g, p.gate ⟨.const false, Fin.elim0⟩, .gate (Fin.last g)⟩
  | _, p, .and A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := wireCastLE rB.le_size rA.out
    ⟨rB.size + 1, Nat.le_succ_of_le (rA.le_size.trans rB.le_size),
      rB.program.gate ⟨.and, ![outA, rB.out]⟩, .gate (Fin.last rB.size)⟩
  | _, p, .or A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := wireCastLE rB.le_size rA.out
    ⟨rB.size + 1, Nat.le_succ_of_le (rA.le_size.trans rB.le_size),
      rB.program.gate ⟨.or, ![outA, rB.out]⟩, .gate (Fin.last rB.size)⟩
  | _, p, .imp A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := wireCastLE rB.le_size rA.out
    let p1 := rB.program.gate ⟨.not, ![outA]⟩
    let p2 := p1.gate ⟨.or, ![.gate (Fin.last rB.size), rB.out.castSucc]⟩
    ⟨rB.size + 2, Nat.le_succ_of_le (Nat.le_succ_of_le (rA.le_size.trans rB.le_size)),
      p2, .gate (Fin.last (rB.size + 1))⟩

/-- Compile a propositional formula `ψ : Formula (Fin N)` into a De Morgan circuit. -/
@[expose] def compileFormula {N : ℕ} (ψ : Formula (Fin N)) : Circuit Boolean.signature N 1 :=
  let r := compileFormulaStep (.empty : Program Boolean.signature N 0) ψ
  ⟨r.program, ![r.out]⟩

/-- Constant-`false` 1-gate De Morgan circuit. -/
@[expose] def constFalseCircuit (N : ℕ) : Circuit Boolean.signature N 1 :=
  ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, ![.gate ⟨0, Nat.zero_lt_one⟩]⟩

/-- Constant-`true` 1-gate De Morgan circuit. -/
@[expose] def constTrueCircuit (N : ℕ) : Circuit Boolean.signature N 1 :=
  ⟨Program.empty.gate ⟨.const true, Fin.elim0⟩, ![.gate ⟨0, Nat.zero_lt_one⟩]⟩

/-- Combined specification for `compileFormulaStep`: program extension, linear gate bound
`size ≤ g + 2 * ψ.size`, and exact trace semantics. -/
theorem compileFormulaStep_spec {N : ℕ} (ψ : Formula (Fin N)) :
    ∀ {g : ℕ} (p : Program Boolean.signature N g),
      ProgramExtends p (compileFormulaStep p ψ).program (compileFormulaStep p ψ).le_size ∧
      (compileFormulaStep p ψ).size ≤ g + 2 * ψ.size ∧
      ∀ x : BitString N,
        (compileFormulaStep p ψ).program.trace Boolean.interpretation x
          (compileFormulaStep p ψ).out = ψ.eval x := by
  have hbin : ∀ (isOr : Bool) {g : ℕ} (p : Program Boolean.signature N g) (A B : Formula (Fin N)),
      (∀ x, (compileFormulaStep p A).program.trace Boolean.interpretation x
        (compileFormulaStep p A).out = A.eval x) →
      ProgramExtends (compileFormulaStep p A).program
        (compileFormulaStep (compileFormulaStep p A).program B).program
        (compileFormulaStep (compileFormulaStep p A).program B).le_size →
      (∀ x, (compileFormulaStep (compileFormulaStep p A).program B).program.trace
        Boolean.interpretation x
        (compileFormulaStep (compileFormulaStep p A).program B).out = B.eval x) →
      ∀ x,
        let F := match isOr with | true => Proposition.or A B | false => Proposition.and A B
        (compileFormulaStep p F).program.trace Boolean.interpretation x
          (compileFormulaStep p F).out = F.eval x := by
    intro isOr g p A B hevA hexB hevB x
    have h0 : (compileFormulaStep (compileFormulaStep p A).program B).program.trace
        Boolean.interpretation x
        (wireCastLE (compileFormulaStep (compileFormulaStep p A).program B).le_size
          (compileFormulaStep p A).out) = A.eval x := by rw [hexB.trace_eq, hevA]
    cases isOr <;>
      simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
        Proposition.eval_and_bool, Proposition.eval_or_bool, Matrix.cons_val_zero,
        Matrix.cons_val_one, h0, hevB x]
  induction ψ with
  | atom i =>
    intro g p
    exact ⟨.refl p, by simp [compileFormulaStep, Proposition.size], fun _ => rfl⟩
  | falsum =>
    intro g p
    refine ⟨.step (.refl p) _, by simp [compileFormulaStep, Proposition.size], fun x => ?_⟩
    simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
      Proposition.eval_falsum_bool]
  | and A B ihA ihB =>
    intro g p
    obtain ⟨hexA, hszA, hevA⟩ := ihA p
    obtain ⟨hexB, hszB, hevB⟩ := ihB (compileFormulaStep p A).program
    exact ⟨.step (hexA.trans hexB) _, by simp only [compileFormulaStep, Proposition.size]; omega,
      hbin false p A B hevA hexB hevB⟩
  | or A B ihA ihB =>
    intro g p
    obtain ⟨hexA, hszA, hevA⟩ := ihA p
    obtain ⟨hexB, hszB, hevB⟩ := ihB (compileFormulaStep p A).program
    exact ⟨.step (hexA.trans hexB) _, by simp only [compileFormulaStep, Proposition.size]; omega,
      hbin true p A B hevA hexB hevB⟩
  | imp A B ihA ihB =>
    intro g p
    obtain ⟨hexA, hszA, hevA⟩ := ihA p
    obtain ⟨hexB, hszB, hevB⟩ := ihB (compileFormulaStep p A).program
    refine ⟨.step (.step (hexA.trans hexB) _) _,
      by simp only [compileFormulaStep, Proposition.size]; omega, fun x => ?_⟩
    have h0 : (compileFormulaStep (compileFormulaStep p A).program B).program.trace
        Boolean.interpretation x
        (wireCastLE (compileFormulaStep (compileFormulaStep p A).program B).le_size
          (compileFormulaStep p A).out) = A.eval x := by rw [hexB.trace_eq, hevA]
    have h1 : ((compileFormulaStep (compileFormulaStep p A).program B).program.gate
        ⟨.not, ![wireCastLE (compileFormulaStep (compileFormulaStep p A).program B).le_size
          (compileFormulaStep p A).out]⟩).trace
        Boolean.interpretation x
        (compileFormulaStep (compileFormulaStep p A).program B).out.castSucc = B.eval x := by
      rw [Program.trace_gate_castSucc, hevB]
    have hnot : ((compileFormulaStep (compileFormulaStep p A).program B).program.gate
        ⟨.not, ![wireCastLE (compileFormulaStep (compileFormulaStep p A).program B).le_size
          (compileFormulaStep p A).out]⟩).trace
        Boolean.interpretation x (.gate (Fin.last _)) = !(A.eval x) := by
      simp only [Program.trace_gate_last, Boolean.interpretation, Matrix.cons_val_zero, h0]
    simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
      Proposition.eval_imp_bool, Matrix.cons_val_zero, Matrix.cons_val_one, hnot, h1]

/-- Linear gate-count bound for `compileFormula`: at most `2 * ψ.size` gates. -/
theorem size_compileFormula_le {N : ℕ} (ψ : Formula (Fin N)) :
    (compileFormula ψ).size ≤ 2 * ψ.size := by
  obtain ⟨-, hsz, -⟩ := compileFormulaStep_spec ψ (.empty : Program Boolean.signature N 0)
  simpa [compileFormula] using hsz

/-- Semantic correctness of `compileFormula`: evaluating the compiled De Morgan circuit on any
input `x : BitString N` equals `ψ.eval x`. -/
theorem eval_compileFormula {N : ℕ} (ψ : Formula (Fin N)) (x : BitString N) :
    (compileFormula ψ).eval Boolean.interpretation x 0 = ψ.eval x := by
  obtain ⟨-, -, hev⟩ := compileFormulaStep_spec ψ (.empty : Program Boolean.signature N 0)
  simpa [compileFormula, Circuit.eval, Circuit.trace] using hev x

/-! ### `Frege` equivalence between compiled circuit wires and formulas -/

/-- Binary De Morgan gate line (`false ↦ .and`, `true ↦ .or`). -/
private def binLine {N g : ℕ} (isOr : Bool) (u v : Wire N g) : Line Boolean.signature N g :=
  match isOr with
  | true => ⟨.or, ![u, v]⟩
  | false => ⟨.and, ![u, v]⟩

/-- Every tautology `ψ` of symbol size `≤ 15` over at most two atoms `v₀, v₁` has a closed `Frege`
proof of fixed constant symbol size `≤ C`, proved via `Frege.derivableInSizeAndWidth_of_valid`. -/
private theorem exists_frege_taut_two_vars :
    ∃ C : ℕ, ∀ {V : Type*} (ψ : Formula V) (v₀ v₁ : V),
      (∀ σ, ψ.eval σ = true) →
      (∀ u ∈ ψ.atoms, u = v₀ ∨ u = v₁) →
      ψ.size ≤ 15 →
      ∃ L, Frege.IsProof [] L ∧ ψ ∈ L ∧ proofSize L ≤ C := by
  refine ⟨4 * (2020 * 3 * 15 + 6702) * (3000 * (2 + 6 + 15) + 8000),
    fun {V} ψ v₀ v₁ htaut hvars hsz => ?_⟩
  classical
  let A : List V := [v₀, v₁].dedup
  have hlen : A.length ≤ 2 := (List.Sublist.length_le (List.dedup_sublist [v₀, v₁])).trans le_rfl
  have hA : ∀ a ∈ ψ.atoms, a ∈ A := fun a ha => by
    simp only [A, List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false]
    exact hvars a ha
  have hd := Frege.derivableInSizeAndWidth_of_valid (Γ := []) A (List.nodup_dedup _) var ψ hA htaut
  rw [Frege.subst_var] at hd
  obtain ⟨L, hL, hm, -, hszL⟩ := hd.exists_proofSize_le
  have hps : proofSize (A.map var) ≤ 2 := by
    have h1 := Frege.proofSize_le_mul (L := A.map var) (w := 1) (fun φ hφ => by
      rcases List.mem_map.1 hφ with ⟨a, _, rfl⟩
      rfl)
    simp only [List.length_map, mul_one] at h1
    omega
  have hpow : 2 ^ A.length ≤ 4 :=
    (Nat.pow_le_pow_right (by omega) hlen).trans (by decide)
  refine ⟨L, hL, hm, hszL.trans ?_⟩
  have hf1 : 2 ^ A.length * (2020 * (A.length + 1) * ψ.size + 6702) ≤
      4 * (2020 * 3 * 15 + 6702) :=
    Nat.mul_le_mul hpow (Nat.add_le_add_right (Nat.mul_le_mul (by omega) hsz) _)
  exact Nat.mul_le_mul hf1 (by omega)

/-- Constant-size `Frege` equivalence between `gateFormula w line` and its explicit formula for any
De Morgan gate `line` (without unfolding opaque `gateFormula`). -/
theorem exists_frege_gateFormula_iff :
    ∃ C : ℕ, ∀ {V : Type*} {N g : ℕ} (w : Wire N g → V) (line : Line Boolean.signature N g)
      (expected : Formula V),
      (∀ σ : V → Bool, (gateFormula w line).eval σ = expected.eval σ) →
      (∀ u ∈ expected.atoms, ∃ a, u = w (line.wires a)) →
      expected.size ≤ 3 →
      ∃ L, Frege.IsProof [] L ∧ Formula.iff (gateFormula w line) expected ∈ L ∧
        proofSize L ≤ C := by
  obtain ⟨Ct, hCt⟩ := exists_frege_taut_two_vars
  obtain ⟨Cev, hCev⟩ := Frege.exists_proof_eval_closed
  refine ⟨Ct + Cev * 16 ^ 2, fun {V N g} w line expected hev hvars hexp_sz => ?_⟩
  obtain ⟨op, ws⟩ := line
  have htaut : ∀ σ : V → Bool, (Formula.iff (gateFormula w ⟨op, ws⟩) expected).eval σ = true := by
    intro σ
    simp only [Formula.eval_iff, hev σ, decide_true]
  have hsz : (Formula.iff (gateFormula w ⟨op, ws⟩) expected).size ≤ 15 := by
    have hg := size_gateFormula_le w ⟨op, ws⟩
    simp only [Formula.size_iff]; omega
  cases op with
  | const b =>
    have hv_nil : (Formula.iff (gateFormula w ⟨.const b, ws⟩) expected).atoms = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro u hu
      rcases Formula.mem_atoms_iff.1 hu with h1 | h2
      · obtain ⟨a, -⟩ := mem_atoms_gateFormula h1; exact a.elim0
      · obtain ⟨a, -⟩ := hvars u h2; exact a.elim0
    obtain ⟨L, hL, hm, hszL⟩ := hCev [] (Formula.iff (gateFormula w ⟨.const b, ws⟩) expected) hv_nil
    rw [htaut (fun _ => false)] at hm
    have h1 := Nat.mul_le_mul_left Cev (Nat.pow_le_pow_left (by omega :
      (Formula.iff (gateFormula w ⟨.const b, ws⟩) expected).size + 1 ≤ 16) 2)
    exact ⟨L, hL, hm, by omega⟩
  | not =>
    obtain ⟨L, hL, hm, hszL⟩ := hCt _ (w (ws 0)) (w (ws 0)) htaut (fun u hu => by
      rcases Formula.mem_atoms_iff.1 hu with h1 | h2
      · obtain ⟨a, ha⟩ := mem_atoms_gateFormula h1
        rw [Fin.eq_zero a] at ha; exact Or.inl ha
      · obtain ⟨a, ha⟩ := hvars u h2
        rw [Fin.eq_zero a] at ha; exact Or.inl ha) hsz
    exact ⟨L, hL, hm, by omega⟩
  | and | or =>
    obtain ⟨L, hL, hm, hszL⟩ := hCt _ (w (ws 0)) (w (ws 1)) htaut (fun u hu => by
      rcases Formula.mem_atoms_iff.1 hu with h1 | h2
      · obtain ⟨a, ha⟩ := mem_atoms_gateFormula h1
        fin_cases a <;> [exact Or.inl ha; exact Or.inr ha]
      · obtain ⟨a, ha⟩ := hvars u h2
        fin_cases a <;> [exact Or.inl ha; exact Or.inr ha]) hsz
    exact ⟨L, hL, hm, by omega⟩

private theorem frege_schema_compile_atom :
    ∃ C : ℕ, ∀ {V : Type*} (H a : Formula V) (M : ℕ), H.size ≤ M → a.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧ imp H (Formula.iff a a) ∈ L ∧ proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := Frege.schema_proofSize_le (k := 2)
    (imp (var 0) (Formula.iff (var 1) (var 1)))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  refine ⟨C, fun H a M hH ha => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a] M (fun i => by fin_cases i <;> assumption)
  exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

private theorem frege_schema_iff_trans_under :
    ∃ C : ℕ, ∀ {V : Type*} (H a b c : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → b.size ≤ M → c.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (imp H (Formula.iff a b))
          (imp (Formula.iff b c) (imp H (Formula.iff a c))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := Frege.schema_proofSize_le (k := 4)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (Formula.iff (var 2) (var 3)) (imp (var 0) (Formula.iff (var 1) (var 3)))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl)
  refine ⟨C, fun H a b c M hH ha hb hc => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a, b, c] M (fun i => by fin_cases i <;> assumption)
  exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

private theorem frege_schema_compile_bin (isOr : Bool) :
    ∃ C : ℕ, ∀ {V : Type*} (H a A b B r : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → A.size ≤ M → b.size ≤ M → B.size ≤ M → r.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (imp H (Formula.iff a A))
          (imp (imp H (Formula.iff b B))
            (imp (imp H (Formula.iff r (if isOr then .or a b else .and a b)))
              (imp H (Formula.iff r (if isOr then .or A B else .and A B))))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := Frege.schema_proofSize_le (k := 6)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (imp (var 0) (Formula.iff (var 5)
            (if isOr then .or (var 1) (var 3) else .and (var 1) (var 3))))
          (imp (var 0) (Formula.iff (var 5)
            (if isOr then .or (var 2) (var 4) else .and (var 2) (var 4)))))))
    (fun σ => by
      cases isOr <;> (
        simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
          Proposition.eval_or_bool, Proposition.eval_atom_bool, ↓reduceIte, Bool.false_eq_true]
        cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;> rfl))
  refine ⟨C, fun H a A b B r M hH ha hA hb hB hr => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a, A, b, B, r] M (fun i => by fin_cases i <;> assumption)
  have hm' : imp (imp H (Formula.iff a A))
      (imp (imp H (Formula.iff b B))
        (imp (imp H (Formula.iff r (if isOr then .or a b else .and a b)))
          (imp H (Formula.iff r (if isOr then .or A B else .and A B))))) ∈ L := by
    cases isOr <;> exact hm
  exact ⟨L, hL, hm', hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

private theorem frege_schema_compile_imp :
    ∃ C : ℕ, ∀ {V : Type*} (H a A b B na r : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → A.size ≤ M → b.size ≤ M → B.size ≤ M →
      na.size ≤ M → r.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (imp H (Formula.iff a A))
          (imp (imp H (Formula.iff b B))
            (imp (imp H (Formula.iff na (Proposition.neg a)))
              (imp (imp H (Formula.iff r (.or na b)))
                (imp H (Formula.iff r (imp A B)))))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := Frege.schema_proofSize_le (k := 7)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (imp (var 0) (Formula.iff (var 5) (Proposition.neg (var 1))))
          (imp (imp (var 0) (Formula.iff (var 6) (.or (var 5) (var 3))))
            (imp (var 0) (Formula.iff (var 6) (imp (var 2) (var 4))))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_or_bool, Proposition.eval_bot_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;>
        cases σ 6 <;> rfl)
  refine ⟨C, fun H a A b B na r M hH ha hA hb hB hna hr => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a, A, b, B, na, r] M
    (fun i => by fin_cases i <;> assumption)
  exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

/-- Extract `andList (circuitExtLines w q) → (var (w out) ↔ expected)` whenever `q` extends
`p.gate line`. -/
theorem exists_frege_ext_gate_expected :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (line : Line Boolean.signature N g)
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (hle : g + 1 ≤ gq),
      ProgramExtends (p.gate line) q hle →
      ∀ (expected : Formula V),
      (∀ σ : V → Bool, (gateFormula ((w ∘ wireCastLE hle) ∘ Wire.castSucc) line).eval σ =
        expected.eval σ) →
      (∀ u ∈ expected.atoms,
        ∃ a, u = ((w ∘ wireCastLE hle) ∘ Wire.castSucc) (line.wires a)) →
      expected.size ≤ 3 →
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (wireCastLE hle (.gate (Fin.last g))))) expected) ∈ L ∧
        proofSize L ≤ C * (gq + 1) * ((andList (circuitExtLines w q)).size + 1) := by
  obtain ⟨Cel, hCel⟩ := Frege.exists_proof_andList_elim
  obtain ⟨Cgf, hCgf⟩ := exists_frege_gateFormula_iff
  obtain ⟨Ctr, hCtr⟩ := frege_schema_iff_trans_under
  refine ⟨Cel + Cgf + 4 * Ctr + 200,
    fun {V N g gq} p line q w hle hex expected hev hvars hexp => ?_⟩
  let H := andList (circuitExtLines w q)
  let rAtom : Formula V := var (w (wireCastLE hle (.gate (Fin.last g))))
  let gF : Formula V := gateFormula ((w ∘ wireCastLE hle) ∘ Wire.castSucc) line
  have hmem : Formula.iff rAtom gF ∈ circuitExtLines w q := by
    refine hex.mem_circuitExtLines w ?_
    rw [circuitExtLines_gate]
    exact List.mem_cons_self
  obtain ⟨Lel, hLel, hmel, hszel⟩ := hCel [] (circuitExtLines w q) hmem
  rw [length_circuitExtLines] at hszel
  obtain ⟨Lgf, hLgf, hmgf, hszgf⟩ := hCgf ((w ∘ wireCastLE hle) ∘ Wire.castSucc) line
    expected hev hvars hexp
  have hgF_sz : gF.size ≤ 3 := size_gateFormula_le _ _
  obtain ⟨Ltr, hLtr, hmtr, hsztr⟩ := hCtr H rAtom gF expected (H.size + 3)
    (by omega) (by simp [rAtom, Proposition.size]) (by omega) (by omega)
  obtain ⟨L, hL, hm, hsz⟩ := Frege.mp2_proofSize_le hLel hmel hLgf hmgf hLtr hmtr
  refine ⟨L, hL, hm, ?_⟩
  let K := (gq + 1) * (H.size + 1)
  have hK : H.size + 1 ≤ K := Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
  have hszel' : proofSize Lel ≤ Cel * K := by simpa only [K, mul_assoc] using hszel
  have h1 : proofSize Ltr ≤ 4 * Ctr * K :=
    hsztr.trans ((Nat.mul_le_mul_left Ctr ((by omega : H.size + 3 + 1 ≤ 4 * (H.size + 1)).trans
      (Nat.mul_le_mul_left 4 hK))).trans (by ring_nf; exact le_rfl))
  have h2 : proofSize Lgf ≤ Cgf * K :=
    hszgf.trans (Nat.le_mul_of_pos_right Cgf (Nat.mul_pos (Nat.succ_pos gq) (Nat.succ_pos _)))
  have hrA : rAtom.size = 1 := rfl
  have h3 : (Formula.iff gF expected).size + 2 * (imp H (Formula.iff rAtom expected)).size + 1 ≤
      200 * K :=
    (by simp only [Proposition.size, Formula.size_iff, hrA]; omega : _ ≤ 200 * (H.size + 1)).trans
      (Nat.mul_le_mul_left 200 hK)
  have hsum : Cel * K + Cgf * K + 4 * Ctr * K + 200 * K =
      (Cel + Cgf + 4 * Ctr + 200) * (gq + 1) * (H.size + 1) := by dsimp only [K]; ring
  change proofSize L ≤ (Cel + Cgf + 4 * Ctr + 200) * (gq + 1) * (H.size + 1)
  rw [← hsum]
  simp only [Proposition.size, Formula.size_iff] at hsz h3
  dsimp only [H, rAtom, gF] at hsz hszel' h1 h2 h3
  clear * - hsz hszel' h1 h2 h3
  omega

/-- Extract `H → (var (w r) ↔ (var a ∨/∧ var b))` from an appended `.or` or `.and` gate.
Shared between the binary-connective and implication compilation steps. -/
private theorem exists_frege_ext_binGate :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ} (isOr : Bool)
      (p : Program Boolean.signature N g) (u v : Wire N g)
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (hle : g + 1 ≤ gq),
      ProgramExtends (p.gate (binLine isOr u v)) q hle →
      ∀ (a b : V),
      ((w ∘ wireCastLE hle) ∘ Wire.castSucc) u = a →
      ((w ∘ wireCastLE hle) ∘ Wire.castSucc) v = b →
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (wireCastLE hle (.gate (Fin.last g)))))
            (if isOr then .or (var a) (var b) else .and (var a) (var b))) ∈ L ∧
        proofSize L ≤ C * (gq + 1) * ((andList (circuitExtLines w q)).size + 1) := by
  obtain ⟨Cext, hCext⟩ := exists_frege_ext_gate_expected
  refine ⟨Cext, fun {V N g gq} isOr p u v q w hle hex a b hu hv => ?_⟩
  cases isOr
  · exact hCext p ⟨.and, ![u, v]⟩ q w hle hex (.and (var a) (var b))
      (fun σ => by
        rw [eval_gateFormula]
        simp only [Boolean.interpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
          Proposition.eval_and_bool, Proposition.eval_atom_bool, hu, hv])
      (fun z hz => by
        simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact ⟨0, hu.symm⟩; exact ⟨1, hv.symm⟩])
      (by simp [Proposition.size])
  · exact hCext p ⟨.or, ![u, v]⟩ q w hle hex (.or (var a) (var b))
      (fun σ => by
        rw [eval_gateFormula]
        simp only [Boolean.interpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
          Proposition.eval_or_bool, Proposition.eval_atom_bool, hu, hv])
      (fun z hz => by
        simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact ⟨0, hu.symm⟩; exact ⟨1, hv.symm⟩])
      (by simp [Proposition.size])

/-- Inductive binary-connective (`∧` / `∨`) step for
`exists_frege_circuitExt_iff_compileFormulaStep`: combines `Frege` equivalences for subformulas `A`
and `B` with the appended gate extension equation in additive symbol overhead
`O((gq + 1) * (H.size + M + 1))`. -/
theorem exists_frege_circuitExt_iff_bin_step (isOr : Bool) :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (A B : Formula (Fin N))
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (M : ℕ)
      (hle : (compileFormulaStep p (if isOr then .or A B else .and A B)).size ≤ gq),
      ProgramExtends (compileFormulaStep p (if isOr then .or A B else .and A B)).program q hle →
      (if isOr then Proposition.or A B else Proposition.and A B).size ≤ M →
      ∀ {LA LB : List (Formula V)},
      let rA := compileFormulaStep p A
      let rB := compileFormulaStep rA.program B
      have hle' : rB.size + 1 ≤ gq := by cases isOr <;> exact hle
      Frege.IsProof [] LA →
      imp (andList (circuitExtLines w q))
        (Formula.iff (var (w (wireCastLE (rB.le_size.trans (Nat.le_of_succ_le hle')) rA.out)))
          (A.subst (var ∘ fun i => w (.input i)))) ∈ LA →
      Frege.IsProof [] LB →
      imp (andList (circuitExtLines w q))
        (Formula.iff (var (w (wireCastLE (Nat.le_of_succ_le hle') rB.out)))
          (B.subst (var ∘ fun i => w (.input i)))) ∈ LB →
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w q))
          (Formula.iff
            (var (w (wireCastLE hle (compileFormulaStep p
              (if isOr then .or A B else .and A B)).out)))
            ((if isOr then Proposition.or A B else Proposition.and A B).subst
              (var ∘ fun i => w (.input i)))) ∈ L ∧
        proofSize L ≤ proofSize LA + proofSize LB +
          C * ((gq + 1) * ((andList (circuitExtLines w q)).size + M + 1)) := by
  obtain ⟨Cbg, hCbg⟩ := exists_frege_ext_binGate
  obtain ⟨Cbin, hCbin⟩ := frege_schema_compile_bin isOr
  refine ⟨Cbg + Cbin + 200, fun {V N g gq} p A B q w M hle hex hM LA LB hLA hmA hLB hmB => ?_⟩
  let H := andList (circuitExtLines w q)
  let Mbig := H.size + M
  let K := (gq + 1) * (Mbig + 1)
  have hK_ge : Mbig + 1 ≤ K := Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
  have hsz_AB : (if isOr then Proposition.or A B else Proposition.and A B).size =
      A.size + B.size + 1 := by cases isOr <;> rfl
  have hM1 : 1 ≤ M := by omega
  have hA_sub := Frege.size_subst_var_eq (fun i => w (.input i)) A
  have hB_sub := Frege.size_subst_var_eq (fun i => w (.input i)) B
  let rA := compileFormulaStep p A
  let rB := compileFormulaStep rA.program B
  have hle' : rB.size + 1 ≤ gq := by cases isOr <;> exact hle
  let aV := w (wireCastLE (rB.le_size.trans (Nat.le_of_succ_le hle')) rA.out)
  let bV := w (wireCastLE (Nat.le_of_succ_le hle') rB.out)
  let rAtom : Formula V := var (w (wireCastLE hle' (.gate (Fin.last rB.size))))
  have hw0 : ((w ∘ wireCastLE hle') ∘ Wire.castSucc) (wireCastLE rB.le_size rA.out) = aV := by
    change w (wireCastLE hle' (wireCastLE rB.le_size rA.out).castSucc) = _
    rw [wireCastLE_castSucc, wireCastLE_trans]
  have hw1 : ((w ∘ wireCastLE hle') ∘ Wire.castSucc) rB.out = bV :=
    congrArg w (wireCastLE_castSucc hle' rB.out)
  have hex' : ProgramExtends (rB.program.gate
      (binLine isOr (wireCastLE rB.le_size rA.out) rB.out)) q hle' := by
    cases isOr <;> exact hex
  obtain ⟨LG, hLG, hmG, hszG⟩ := hCbg isOr rB.program _ _ q w hle' hex' aV bV hw0 hw1
  obtain ⟨LS, hLS, hmS, hszS⟩ := hCbin H (var aV) (A.subst (var ∘ fun i => w (.input i)))
    (var bV) (B.subst (var ∘ fun i => w (.input i))) rAtom Mbig
    (by omega) (by simp only [Proposition.size, Mbig]; omega) (by dsimp only [Mbig]; omega)
    (by simp only [Proposition.size, Mbig]; omega) (by dsimp only [Mbig]; omega)
    (by simp only [rAtom, Proposition.size, Mbig]; omega)
  obtain ⟨L, hL, hm, hszL⟩ := Frege.mp3_proofSize_le hLA hmA hLB hmB hLG hmG hLS hmS
  have hm_out : imp H (Formula.iff (var (w (wireCastLE hle
      (compileFormulaStep p (if isOr then .or A B else .and A B)).out)))
      ((if isOr then Proposition.or A B else Proposition.and A B).subst
        (var ∘ fun i => w (.input i)))) ∈ L := by cases isOr <;> exact hm
  refine ⟨L, hL, hm_out, ?_⟩
  have hG_le : proofSize LG ≤ Cbg * K :=
    hszG.trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [Mbig, H]; omega)))
  have hS_le : proofSize LS ≤ Cbin * K := hszS.trans (Nat.mul_le_mul_left _ hK_ge)
  have hsz_g : (if isOr then Proposition.or (var aV) (var bV)
      else Proposition.and (var aV) (var bV)).size = 3 := by cases isOr <;> rfl
  have hsz_f : (if isOr then Proposition.or (A.subst (var ∘ fun i => w (.input i)))
        (B.subst (var ∘ fun i => w (.input i)))
      else Proposition.and (A.subst (var ∘ fun i => w (.input i)))
        (B.subst (var ∘ fun i => w (.input i)))).size = A.size + B.size + 1 := by
    cases isOr <;> simp [Proposition.size, hA_sub, hB_sub]
  have hrem : (imp H (Formula.iff (var bV) (B.subst (var ∘ fun i => w (.input i))))).size +
      2 * (imp H (Formula.iff rAtom
        (if isOr then .or (var aV) (var bV) else .and (var aV) (var bV)))).size +
      3 * (imp H (Formula.iff rAtom
        (if isOr then .or (A.subst (var ∘ fun i => w (.input i)))
            (B.subst (var ∘ fun i => w (.input i)))
          else .and (A.subst (var ∘ fun i => w (.input i)))
            (B.subst (var ∘ fun i => w (.input i)))))).size + 3 ≤ 200 * K :=
    (by simp only [Proposition.size, Formula.size_iff, rAtom, hB_sub, hsz_g, hsz_f, Mbig]
        omega : _ ≤ 200 * (Mbig + 1)).trans (Nat.mul_le_mul_left 200 hK_ge)
  have hring : Cbg * K + Cbin * K + 200 * K = (Cbg + Cbin + 200) * K := by ring
  change proofSize L ≤ proofSize LA + proofSize LB + (Cbg + Cbin + 200) * K
  dsimp only [H, aV, bV, rAtom, rA, rB] at hszL hrem
  clear * - hszL hG_le hS_le hrem hring
  omega

/-- Inductive implication (`→`) step for `exists_frege_circuitExt_iff_compileFormulaStep`:
combines `Frege` equivalences for `A` and `B` with the appended `.not` and `.or` gate extensions
in additive symbol overhead `O((gq + 1) * (H.size + M + 1))`. -/
theorem exists_frege_circuitExt_iff_imp_step :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (A B : Formula (Fin N))
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (M : ℕ)
      (hle : (compileFormulaStep p (.imp A B)).size ≤ gq),
      ProgramExtends (compileFormulaStep p (.imp A B)).program q hle →
      (Proposition.imp A B).size ≤ M →
      ∀ {LA LB : List (Formula V)},
      let rA := compileFormulaStep p A
      let rB := compileFormulaStep rA.program B
      Frege.IsProof [] LA →
      imp (andList (circuitExtLines w q))
        (Formula.iff (var (w (wireCastLE
            (rB.le_size.trans (Nat.le_of_succ_le (Nat.le_of_succ_le hle))) rA.out)))
          (A.subst (var ∘ fun i => w (.input i)))) ∈ LA →
      Frege.IsProof [] LB →
      imp (andList (circuitExtLines w q))
        (Formula.iff (var (w (wireCastLE (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) rB.out)))
          (B.subst (var ∘ fun i => w (.input i)))) ∈ LB →
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (wireCastLE hle (compileFormulaStep p (.imp A B)).out)))
            ((Proposition.imp A B).subst (var ∘ fun i => w (.input i)))) ∈ L ∧
        proofSize L ≤ proofSize LA + proofSize LB +
          C * ((gq + 1) * ((andList (circuitExtLines w q)).size + M + 1)) := by
  obtain ⟨Cext, hCext⟩ := exists_frege_ext_gate_expected
  obtain ⟨Cbg, hCbg⟩ := exists_frege_ext_binGate
  obtain ⟨Cimp, hCimp⟩ := frege_schema_compile_imp
  refine ⟨Cext + Cbg + Cimp + 300,
    fun {V N g gq} p A B q w M hle hex hM LA LB hLA hmA hLB hmB => ?_⟩
  let H := andList (circuitExtLines w q)
  let Mbig := H.size + M
  let K := (gq + 1) * (Mbig + 1)
  have hK_ge : Mbig + 1 ≤ K := Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
  let rA := compileFormulaStep p A
  let rB := compileFormulaStep rA.program B
  let outA_rB : Wire N rB.size := wireCastLE rB.le_size rA.out
  let p1 := rB.program.gate ⟨.not, ![outA_rB]⟩
  have hex1_q : ProgramExtends p1 q (Nat.le_of_succ_le hle) :=
    ProgramExtends.trans (.step (.refl p1) _) hex
  have hA_sub := Frege.size_subst_var_eq (fun i => w (.input i)) A
  have hB_sub := Frege.size_subst_var_eq (fun i => w (.input i)) B
  let aV := w (wireCastLE (rB.le_size.trans (Nat.le_of_succ_le (Nat.le_of_succ_le hle))) rA.out)
  let bV := w (wireCastLE (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) rB.out)
  let naV := w (wireCastLE (Nat.le_of_succ_le hle) (.gate (Fin.last rB.size)))
  let rAtom : Formula V := var (w (wireCastLE hle (.gate (Fin.last (rB.size + 1)))))
  have hna0 : ((w ∘ wireCastLE (Nat.le_of_succ_le hle)) ∘ Wire.castSucc) outA_rB = aV := by
    change w (wireCastLE (Nat.le_of_succ_le hle) (wireCastLE rB.le_size rA.out).castSucc) = _
    rw [wireCastLE_castSucc, wireCastLE_trans]
  have hor0 : ((w ∘ wireCastLE hle) ∘ Wire.castSucc)
      (.gate (Fin.last rB.size) : Wire N (rB.size + 1)) = naV :=
    congrArg w (wireCastLE_castSucc (g₁ := rB.size + 1) hle _)
  have hor1 : ((w ∘ wireCastLE hle) ∘ Wire.castSucc) rB.out.castSucc = bV := by
    change w (wireCastLE (g₁ := rB.size + 1 + 1) hle rB.out.castSucc.castSucc) = _
    rw [wireCastLE_castSucc (g₁ := rB.size + 1) hle, wireCastLE_castSucc (g₁ := rB.size)]
  obtain ⟨L1, hL1, hm1, hsz1⟩ := hCext rB.program ⟨.not, ![outA_rB]⟩ q w
    (Nat.le_of_succ_le hle) hex1_q (Proposition.neg (var aV))
    (fun σ => by
      rw [eval_gateFormula]
      simp only [Boolean.interpretation, Matrix.cons_val_zero, hna0, Proposition.neg,
        Proposition.eval_imp_bool, Proposition.eval_bot_bool, Proposition.eval_atom_bool,
        Bool.or_false])
    (fun u hu => by
      simp only [Proposition.atoms, List.append_nil, List.mem_singleton] at hu
      exact ⟨0, hu.trans hna0.symm⟩)
    (by simp [Proposition.size])
  obtain ⟨L2, hL2, hm2, hsz2⟩ := hCbg true p1 (.gate (Fin.last rB.size)) rB.out.castSucc
    q w hle hex naV bV hor0 hor1
  have hM1 : 1 ≤ M := by simp only [Proposition.size] at hM; omega
  obtain ⟨LS, hLS, hmS, hszS⟩ := hCimp H (var aV) (A.subst (var ∘ fun i => w (.input i)))
    (var bV) (B.subst (var ∘ fun i => w (.input i))) (var naV) rAtom Mbig
    (by omega) (by simp only [Proposition.size, Mbig]; omega)
    (by simp only [Proposition.size] at hM; dsimp only [Mbig]; omega)
    (by simp only [Proposition.size, Mbig]; omega)
    (by simp only [Proposition.size] at hM; dsimp only [Mbig]; omega)
    (by simp only [Proposition.size, Mbig]; omega)
    (by simp only [rAtom, Proposition.size, Mbig]; omega)
  obtain ⟨L, hL, hm, hszL⟩ := Frege.mp4_proofSize_le hLA hmA hLB hmB hL1 hm1 hL2 hm2 hLS hmS
  refine ⟨L, hL, hm, ?_⟩
  have h1_le : proofSize L1 ≤ Cext * K :=
    hsz1.trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [Mbig, H]; omega)))
  have h2_le : proofSize L2 ≤ Cbg * K :=
    hsz2.trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [Mbig, H]; omega)))
  have hS_le : proofSize LS ≤ Cimp * K := hszS.trans (Nat.mul_le_mul_left _ hK_ge)
  have hrem : (imp H (Formula.iff (var bV) (B.subst (var ∘ fun i => w (.input i))))).size +
      2 * (imp H (Formula.iff (var naV) (Proposition.neg (var aV)))).size +
      3 * (imp H (Formula.iff rAtom (.or (var naV) (var bV)))).size +
      4 * (imp H (Formula.iff rAtom (imp (A.subst (var ∘ fun i => w (.input i)))
        (B.subst (var ∘ fun i => w (.input i)))))).size + 6 ≤ 300 * K :=
    (by simp only [Proposition.size, Formula.size_iff, Proposition.neg, Bot.bot, rAtom, hA_sub,
          hB_sub, Mbig] at hM ⊢
        omega : _ ≤ 300 * (Mbig + 1)).trans (Nat.mul_le_mul_left 300 hK_ge)
  have hring : Cext * K + Cbg * K + Cimp * K + 300 * K = (Cext + Cbg + Cimp + 300) * K := by ring
  change proofSize L ≤ proofSize LA + proofSize LB + (Cext + Cbg + Cimp + 300) * K
  simp only [↓reduceIte, Proposition.size, Formula.size_iff, Proposition.neg, Bot.bot, rAtom,
    hA_sub, hB_sub] at hszL hrem
  dsimp only [H] at hszL hrem
  clear * - hszL h1_le h2_le hS_le hrem hring
  omega

private theorem compileStep_sum_bound {C0 c a b K : ℕ} (hC : c ≤ C0) :
    C0 * a * K + C0 * b * K + c * K ≤ C0 * (a + b + 1) * K := by
  have h1 : C0 * a * K + C0 * b * K + C0 * K = C0 * (a + b + 1) * K := by ring
  have h2 : c * K ≤ C0 * K := Nat.mul_le_mul_right K hC
  omega

/-- **Polynomial-size `Frege` equivalence between a compiled circuit's output and the formula**:
from `andList (circuitExtLines w q)`, `Frege` proves
`var (w out) ↔ ψ.subst (var ∘ fun i => w (.input i))` in symbol size linear in `ψ.size` times
`(gq + 1) * (H.size + M + 1)`. -/
theorem exists_frege_circuitExt_iff_compileFormulaStep :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (ψ : Formula (Fin N))
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (M : ℕ)
      (hle : (compileFormulaStep p ψ).size ≤ gq),
      ProgramExtends (compileFormulaStep p ψ).program q hle →
      ψ.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (wireCastLE hle (compileFormulaStep p ψ).out)))
            (ψ.subst (var ∘ fun i => w (.input i)))) ∈ L ∧
        proofSize L ≤
          C * ψ.size * (gq + 1) * ((andList (circuitExtLines w q)).size + M + 1) := by
  obtain ⟨Cext, hCext⟩ := exists_frege_ext_gate_expected
  obtain ⟨Cat, hCat⟩ := frege_schema_compile_atom
  obtain ⟨Cand, hCand⟩ := exists_frege_circuitExt_iff_bin_step false
  obtain ⟨Cor, hCor⟩ := exists_frege_circuitExt_iff_bin_step true
  obtain ⟨Cimp, hCimp⟩ := exists_frege_circuitExt_iff_imp_step
  let C0 := Cext + Cat + Cand + Cor + Cimp
  refine ⟨C0, fun {V N g gq} p ψ => ?_⟩
  have hcombine : ∀ {L LA LB : List (Formula V)} {a b c gq' Hsz M : ℕ}, c ≤ C0 →
      proofSize LA ≤ C0 * a * (gq' + 1) * (Hsz + M + 1) →
      proofSize LB ≤ C0 * b * (gq' + 1) * (Hsz + M + 1) →
      proofSize L ≤ proofSize LA + proofSize LB + c * ((gq' + 1) * (Hsz + M + 1)) →
      proofSize L ≤ C0 * (a + b + 1) * (gq' + 1) * (Hsz + M + 1) := by
    intro L LA LB a b c gq' Hsz M hc hA hB hL
    let K := (gq' + 1) * (Hsz + M + 1)
    have hA' : proofSize LA ≤ C0 * a * K := by simpa only [K, mul_assoc] using hA
    have hB' : proofSize LB ≤ C0 * b * K := by simpa only [K, mul_assoc] using hB
    have hL' : proofSize L ≤ proofSize LA + proofSize LB + c * K := hL
    have hsum := compileStep_sum_bound (C0 := C0) (c := c) (a := a) (b := b) (K := K) hc
    rw [mul_assoc (C0 * (a + b + 1))]
    change proofSize L ≤ C0 * (a + b + 1) * K
    omega
  induction ψ generalizing g with
  | atom i =>
    intro q w M hle _ hM
    let H := andList (circuitExtLines w q)
    have hM1 : 1 ≤ M := by simp only [Proposition.size] at hM; exact hM
    obtain ⟨L, hL, hm, hsz⟩ := hCat H (var (w (.input i))) (H.size + M) (by omega)
      (by simp only [Proposition.size]; omega)
    refine ⟨L, hL, hm, ?_⟩
    simp only [Proposition.size, mul_one]
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cat ≤ C0)
      (Nat.le_mul_of_pos_left (H.size + M + 1) (Nat.succ_pos gq))
    rw [← mul_assoc] at h1
    exact hsz.trans h1
  | falsum =>
    intro q w M hle hex _
    obtain ⟨L, hL, hm, hsz⟩ := hCext p ⟨.const false, Fin.elim0⟩ q w hle hex ⊥
      (fun _ => by simp [eval_gateFormula, Boolean.interpretation])
      (fun u hu => by simp [Proposition.atoms] at hu) (by simp [Proposition.size])
    refine ⟨L, hL, hm, ?_⟩
    simp only [Proposition.size, mul_one]
    exact hsz.trans (Nat.mul_le_mul (Nat.mul_le_mul_right (gq + 1) (by dsimp only [C0]; omega))
      (by omega))
  | and A B ihA ihB =>
    intro q w M hle hex hM
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    obtain ⟨hexB, -, -⟩ := compileFormulaStep_spec B rA.program
    have hexB_q : ProgramExtends rB.program q (Nat.le_of_succ_le hle) :=
      ProgramExtends.trans (.step (.refl rB.program) _) hex
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA p q w M _ (hexB.trans hexB_q)
      (by simp only [Proposition.size] at hM; omega)
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB rA.program q w M _ hexB_q
      (by simp only [Proposition.size] at hM; omega)
    obtain ⟨L, hL, hm, hsz⟩ := hCand p A B q w M hle hex hM hLA hmA hLB hmB
    exact ⟨L, hL, hm, hcombine (by dsimp only [C0]; omega) hszA hszB hsz⟩
  | or A B ihA ihB =>
    intro q w M hle hex hM
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    obtain ⟨hexB, -, -⟩ := compileFormulaStep_spec B rA.program
    have hexB_q : ProgramExtends rB.program q (Nat.le_of_succ_le hle) :=
      ProgramExtends.trans (.step (.refl rB.program) _) hex
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA p q w M _ (hexB.trans hexB_q)
      (by simp only [Proposition.size] at hM; omega)
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB rA.program q w M _ hexB_q
      (by simp only [Proposition.size] at hM; omega)
    obtain ⟨L, hL, hm, hsz⟩ := hCor p A B q w M hle hex hM hLA hmA hLB hmB
    exact ⟨L, hL, hm, hcombine (by dsimp only [C0]; omega) hszA hszB hsz⟩
  | imp A B ihA ihB =>
    intro q w M hle hex hM
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let p1 := rB.program.gate ⟨.not, ![wireCastLE rB.le_size rA.out]⟩
    obtain ⟨hexB, -, -⟩ := compileFormulaStep_spec B rA.program
    have hex1_q : ProgramExtends p1 q (Nat.le_of_succ_le hle) :=
      ProgramExtends.trans (.step (.refl p1) _) hex
    have hexB_q : ProgramExtends rB.program q (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) :=
      ProgramExtends.trans (.step (.refl rB.program) _) hex1_q
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA p q w M _ (hexB.trans hexB_q)
      (by simp only [Proposition.size] at hM; omega)
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB rA.program q w M _ hexB_q
      (by simp only [Proposition.size] at hM; omega)
    obtain ⟨L, hL, hm, hsz⟩ := hCimp p A B q w M hle hex hM hLA hmA hLB hmB
    exact ⟨L, hL, hm, hcombine (by dsimp only [C0]; omega) hszA hszB hsz⟩

/-- Specialization at the root of `compileFormula`: from
`andList (circuitExtLines w (compileFormula ψ).program)`, `Frege` derives
`var (w ((compileFormula ψ).outputs 0)) → ψ.subst (var ∘ fun i => w (.input i))` in symbol size
`≤ C * (ψ.size + 1) ^ 3`. -/
theorem exists_frege_circuitExt_imp_compileFormula :
    ∃ C : ℕ, ∀ {V : Type*} {N : ℕ} (ψ : Formula (Fin N))
      (w : Wire N (compileFormula ψ).size → V),
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w (compileFormula ψ).program))
          (imp (var (w ((compileFormula ψ).outputs 0)))
            (ψ.subst (var ∘ fun i => w (.input i)))) ∈ L ∧
        proofSize L ≤ C * (ψ.size + 1) ^ 3 := by
  obtain ⟨Cstep, hCstep⟩ := exists_frege_circuitExt_iff_compileFormulaStep
  obtain ⟨Cproj, hCproj⟩ := Frege.schema_proofSize_le (k := 3)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2))) (imp (var 0) (imp (var 1) (var 2))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  refine ⟨100 * Cstep + 50 * Cproj + 500, fun {V N} ψ w => ?_⟩
  let r := compileFormulaStep (.empty : Program Boolean.signature N 0) ψ
  let H := andList (circuitExtLines w r.program)
  let outA : Formula V := var (w r.out)
  let ψ' : Formula V := ψ.subst (var ∘ fun i => w (.input i))
  obtain ⟨L1, hL1, hm1, hsz1⟩ := hCstep (.empty : Program Boolean.signature N 0) ψ r.program w
    ψ.size le_rfl (.refl _) le_rfl
  rw [wireCastLE_refl] at hm1
  have hr_sz : r.size ≤ 2 * ψ.size := size_compileFormula_le ψ
  have hH_sz : H.size ≤ 24 * ψ.size + 3 :=
    (size_andList_circuitExtLines_le w r.program).trans (by change 12 * r.size + 3 ≤ _; omega)
  have hψ'_sz : ψ'.size = ψ.size := Frege.size_subst_var_eq (fun i => w (.input i)) ψ
  let M := 25 * (ψ.size + 1)
  obtain ⟨Lp, hLp, hmp, hszp⟩ := hCproj [] ![H, outA, ψ'] M (fun i => by
    fin_cases i
    · change H.size ≤ M; dsimp only [M]; omega
    · change outA.size ≤ M; have : outA.size = 1 := rfl; dsimp only [M]; omega
    · change ψ'.size ≤ M; dsimp only [M]; omega)
  have hmp' : imp (imp H (Formula.iff outA ψ')) (imp H (imp outA ψ')) ∈ Lp := hmp
  obtain ⟨L, hL, hm, hsz⟩ := Frege.mp_proofSize_le hL1 hm1 hLp hmp'
  refine ⟨L, hL, hm, ?_⟩
  have hP1 : (r.size + 1) * (H.size + ψ.size + 1) ≤ 100 * (ψ.size + 1) ^ 2 := by
    calc (r.size + 1) * (H.size + ψ.size + 1)
        ≤ (2 * (ψ.size + 1)) * (26 * (ψ.size + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 52 * (ψ.size + 1) ^ 2 := by ring
      _ ≤ 100 * (ψ.size + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hL1_le : proofSize L1 ≤ 100 * Cstep * (ψ.size + 1) ^ 3 := by
    have h1 : Cstep * ψ.size * (r.size + 1) * (H.size + ψ.size + 1) ≤
        Cstep * (ψ.size + 1) * (100 * (ψ.size + 1) ^ 2) := by
      rw [mul_assoc (Cstep * ψ.size)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left Cstep (Nat.le_succ _)) hP1
    exact hsz1.trans (h1.trans (by ring_nf; exact le_rfl))
  have hcube : ψ.size + 1 ≤ (ψ.size + 1) ^ 3 := Nat.le_self_pow (by decide) (ψ.size + 1)
  have hLp_le : proofSize Lp ≤ 50 * Cproj * (ψ.size + 1) ^ 3 := by
    have hM1 : max 1 M ≤ 50 * (ψ.size + 1) ^ 3 :=
      Nat.max_le.2 ⟨by omega, by dsimp only [M]; omega⟩
    exact hszp.trans ((Nat.mul_le_mul_left Cproj hM1).trans (by ring_nf; exact le_rfl))
  have hhead : (imp H (imp outA ψ')).size ≤ 500 * (ψ.size + 1) ^ 3 := by
    simp only [Proposition.size, outA, hψ'_sz]; omega
  have htot : 100 * Cstep * (ψ.size + 1) ^ 3 + 50 * Cproj * (ψ.size + 1) ^ 3 +
      500 * (ψ.size + 1) ^ 3 = (100 * Cstep + 50 * Cproj + 500) * (ψ.size + 1) ^ 3 := by ring
  omega

end Cslib.Logic.PL.EF
