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
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Logics.Propositional.ExtendedFrege.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formula-to-De-Morgan-Circuit Compiler and `Frege` Wire-Extension Equivalence

Compiles arbitrary propositional formulas `ψ : Formula (Fin N)` into linear-size De Morgan
circuits (`size ≤ 2 * ψ.size`) and constructs cubic-size `Frege` proofs deriving the formula `ψ`
from the compiled circuit's wire-extension equations `EF.circuitExtLines` and its output wire.

## Main definitions

* `Cslib.Logic.PL.EF.compileFormula`: linear-size formula-to-De-Morgan-circuit compiler.

## Main results

* `Cslib.Logic.PL.EF.size_compileFormula_le`: `(compileFormula ψ).size ≤ 2 * ψ.size`.
* `Cslib.Logic.PL.EF.eval_compileFormula`: semantic correctness of `compileFormula`.
* `Cslib.Logic.PL.EF.exists_frege_circuitExt_imp_compileFormula`: cubic-symbol-size `Frege`
  derivation from `andList (circuitExtLines w (compileFormula ψ).program)` and the output wire to
  `ψ.subst (var ∘ fun i => w (.input i))`.
-/

public section

namespace Cslib.Logic.PL.EF

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Frege Formula

/-! ### Program extensions and the formula compiler -/

/-- `ProgramExtends p q h` asserts that `q` is obtained from `p` strictly by appending gates. -/
private inductive ProgramExtends {N : ℕ} :
    ∀ {g g' : ℕ}, Program Boolean.signature N g → Program Boolean.signature N g' → g ≤ g' → Prop
  | refl {g} (p : Program Boolean.signature N g) : ProgramExtends p p le_rfl
  | step {g g'} {p : Program Boolean.signature N g} {q : Program Boolean.signature N g'}
      {h : g ≤ g'} (hex : ProgramExtends p q h) (line : Line Boolean.signature N g') :
      ProgramExtends p (q.gate line) (Nat.le_succ_of_le h)

private theorem ProgramExtends.trans {N g₁ g₂ g₃ : ℕ} {p : Program Boolean.signature N g₁}
    {q : Program Boolean.signature N g₂} {r : Program Boolean.signature N g₃}
    {h₁ : g₁ ≤ g₂} {h₂ : g₂ ≤ g₃} (e₁ : ProgramExtends p q h₁) (e₂ : ProgramExtends q r h₂) :
    ProgramExtends p r (h₁.trans h₂) := by
  revert e₁
  induction e₂ with
  | refl _ => exact fun e₁ => e₁
  | step _ line ih => exact fun e₁ => .step (ih e₁) line

private theorem ProgramExtends.trace_eq {N g₁ g₂ : ℕ} {p : Program Boolean.signature N g₁}
    {q : Program Boolean.signature N g₂} {h : g₁ ≤ g₂} (hex : ProgramExtends p q h)
    (x : BitString N) (u : Wire N g₁) :
    q.trace Boolean.interpretation x (Wire.castLE h u) = p.trace Boolean.interpretation x u := by
  induction hex with
  | refl _ => simp
  | step hex' line ih =>
    rename_i h'
    rw [← Wire.castSucc_castLE h' u, Program.trace_gate_castSucc, ih]

private theorem ProgramExtends.mem_circuitExtLines {V : Type*} {N g₁ g₂ : ℕ}
    {p : Program Boolean.signature N g₁} {q : Program Boolean.signature N g₂} {h : g₁ ≤ g₂}
    (hex : ProgramExtends p q h) (w : Wire N g₂ → V) {χ : Formula V}
    (hχ : χ ∈ circuitExtLines (w ∘ Wire.castLE h) p) :
    χ ∈ circuitExtLines w q := by
  induction hex with
  | refl _ =>
    have hw : w ∘ Wire.castLE le_rfl = w := funext fun u => congrArg w (Wire.castLE_self le_rfl u)
    rwa [hw] at hχ
  | step hex' line ih =>
    rename_i h'
    rw [circuitExtLines_gate]
    refine List.mem_cons_of_mem _ (ih (w ∘ Wire.castSucc) ?_)
    have hw : (w ∘ Wire.castSucc) ∘ Wire.castLE h' = w ∘ Wire.castLE (Nat.le_succ_of_le h') :=
      funext fun u => congrArg w (Wire.castSucc_castLE h' u)
    rwa [hw]

/-- Output of compiling a formula onto an existing `g`-gate De Morgan straight-line program. -/
private structure CompiledProgram (N g : ℕ) : Type where
  size : ℕ
  le_size : g ≤ size
  program : Program Boolean.signature N size
  out : Wire N size

/-- Compile `ψ : Formula (Fin N)` onto an existing `g`-gate De Morgan program `p` by appending at
most `2 * ψ.size` gates. -/
private def compileFormulaStep {N : ℕ} :
    {g : ℕ} → Program Boolean.signature N g → Formula (Fin N) → CompiledProgram N g
  | g, p, .atom i => ⟨g, le_rfl, p, .input i⟩
  | g, p, .falsum =>
    ⟨g + 1, Nat.le_succ g, p.gate ⟨.const false, Fin.elim0⟩, .gate (Fin.last g)⟩
  | _, p, .and A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := Wire.castLE rB.le_size rA.out
    ⟨rB.size + 1, Nat.le_succ_of_le (rA.le_size.trans rB.le_size),
      rB.program.gate ⟨.and, ![outA, rB.out]⟩, .gate (Fin.last rB.size)⟩
  | _, p, .or A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := Wire.castLE rB.le_size rA.out
    ⟨rB.size + 1, Nat.le_succ_of_le (rA.le_size.trans rB.le_size),
      rB.program.gate ⟨.or, ![outA, rB.out]⟩, .gate (Fin.last rB.size)⟩
  | _, p, .imp A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := Wire.castLE rB.le_size rA.out
    let p1 := rB.program.gate ⟨.not, ![outA]⟩
    let p2 := p1.gate ⟨.or, ![.gate (Fin.last rB.size), rB.out.castSucc]⟩
    ⟨rB.size + 2, Nat.le_succ_of_le (Nat.le_succ_of_le (rA.le_size.trans rB.le_size)),
      p2, .gate (Fin.last (rB.size + 1))⟩

/-- Compile a propositional formula `ψ : Formula (Fin N)` into a De Morgan circuit. -/
def compileFormula {N : ℕ} (ψ : Formula (Fin N)) : Circuit Boolean.signature N 1 :=
  let r := compileFormulaStep (.empty : Program Boolean.signature N 0) ψ
  ⟨r.program, ![r.out]⟩

private theorem compileFormulaStep_spec {N : ℕ} (ψ : Formula (Fin N)) :
    ∀ {g : ℕ} (p : Program Boolean.signature N g),
      ProgramExtends p (compileFormulaStep p ψ).program (compileFormulaStep p ψ).le_size ∧
      (compileFormulaStep p ψ).size ≤ g + 2 * ψ.size ∧
      ∀ x : BitString N,
        (compileFormulaStep p ψ).program.trace Boolean.interpretation x
          (compileFormulaStep p ψ).out = ψ.eval x := by
  induction ψ with
  | atom i =>
    intro g p
    exact ⟨.refl p, by simp [compileFormulaStep, Proposition.size], fun _ => rfl⟩
  | falsum =>
    intro g p
    refine ⟨.step (.refl p) _, by simp [compileFormulaStep, Proposition.size], fun _ => ?_⟩
    simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
      Proposition.eval_falsum_bool]
  | and A B ihA ihB | or A B ihA ihB =>
    intro g p
    obtain ⟨hexA, hszA, hevA⟩ := ihA p
    obtain ⟨hexB, hszB, hevB⟩ := ihB (compileFormulaStep p A).program
    refine ⟨.step (hexA.trans hexB) _, by simp only [compileFormulaStep, Proposition.size]; omega,
      fun x => ?_⟩
    simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
      Proposition.eval_and_bool, Proposition.eval_or_bool, Matrix.cons_val_zero,
      Matrix.cons_val_one, hexB.trace_eq, hevA, hevB]
  | imp A B ihA ihB =>
    intro g p
    obtain ⟨hexA, hszA, hevA⟩ := ihA p
    obtain ⟨hexB, hszB, hevB⟩ := ihB (compileFormulaStep p A).program
    refine ⟨.step (.step (hexA.trans hexB) _) _,
      by simp only [compileFormulaStep, Proposition.size]; omega, fun x => ?_⟩
    simp only [compileFormulaStep, Program.trace_gate_last, Program.trace_gate_castSucc,
      Boolean.interpretation, Proposition.eval_imp_bool, Matrix.cons_val_zero,
      Matrix.cons_val_one, hexB.trace_eq, hevA, hevB]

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

private def binLine {N g : ℕ} (isOr : Bool) (u v : Wire N g) : Line Boolean.signature N g :=
  match isOr with
  | true => ⟨.or, ![u, v]⟩
  | false => ⟨.and, ![u, v]⟩

private theorem derivesIn_circuitExt_gate {V : Type*} {N g gq : ℕ}
    {p : Program Boolean.signature N g} {line : Line Boolean.signature N g}
    {q : Program Boolean.signature N gq} (w : Wire N gq → V) {hle : g + 1 ≤ gq}
    (hex : ProgramExtends (p.gate line) q hle) :
    Frege.DerivesIn ([] : List (Formula V))
      (imp (andList (circuitExtLines w q))
        (Formula.iff (var (w (Wire.castLE hle (.gate (Fin.last g)))))
          (gateFormula ((w ∘ Wire.castLE hle) ∘ Wire.castSucc) line)))
      (25 * (gq + 1) * ((andList (circuitExtLines w q)).size + 1)) := by
  have hmem : Formula.iff (var (w (Wire.castLE hle (.gate (Fin.last g)))))
      (gateFormula ((w ∘ Wire.castLE hle) ∘ Wire.castSucc) line) ∈ circuitExtLines w q :=
    hex.mem_circuitExtLines w (by rw [circuitExtLines_gate]; exact List.mem_cons_self)
  simpa only [length_circuitExtLines] using
    Frege.derivesIn_listConnective_mem false [] (circuitExtLines w q) hmem

private theorem frege_schema_compile_atom :
    ∃ C : ℕ, ∀ {V : Type*} (H a : Formula V) (M : ℕ), H.size ≤ M → a.size ≤ M →
      Frege.DerivesIn ([] : List (Formula V)) (imp H (Formula.iff a a)) (C * (M + 1)) := by
  let ψ : Formula (Fin 2) := imp (var 0) (Formula.iff (var 1) (var 1))
  exact ⟨Frege.tautBound 2 ψ.size, fun H a M hH ha =>
    Frege.derivesIn_tautSubst (Γ := []) ψ (Frege.allBool_eq_true_iff.1 (by decide))
      ![H, a] (fun i => by fin_cases i <;> assumption)⟩

private theorem frege_schema_compile_bin (isOr : Bool) :
    ∃ C : ℕ, ∀ {V : Type*} (H a A b B r : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → A.size ≤ M → b.size ≤ M → B.size ≤ M → r.size ≤ M →
      Frege.DerivesIn ([] : List (Formula V))
        (imp (imp H (Formula.iff a A))
          (imp (imp H (Formula.iff b B))
            (imp (imp H (Formula.iff r (if isOr then .or a b else .and a b)))
              (imp H (Formula.iff r (if isOr then .or A B else .and A B))))))
        (C * (M + 1)) := by
  let ψ : Formula (Fin 6) :=
    imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (imp (var 0) (Formula.iff (var 5)
            (if isOr then .or (var 1) (var 3) else .and (var 1) (var 3))))
          (imp (var 0) (Formula.iff (var 5)
            (if isOr then .or (var 2) (var 4) else .and (var 2) (var 4))))))
  refine ⟨Frege.tautBound 6 ψ.size, fun H a A b B r M hH ha hA hb hB hr => ?_⟩
  have h := Frege.derivesIn_tautSubst (Γ := []) ψ
    (Frege.allBool_eq_true_iff.1 (by cases isOr <;> decide)) ![H, a, A, b, B, r]
    (fun i => by fin_cases i <;> assumption)
  cases isOr <;> exact h

private theorem frege_schema_compile_imp :
    ∃ C : ℕ, ∀ {V : Type*} (H a A b B na r : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → A.size ≤ M → b.size ≤ M → B.size ≤ M →
      na.size ≤ M → r.size ≤ M →
      Frege.DerivesIn ([] : List (Formula V))
        (imp (imp H (Formula.iff a A))
          (imp (imp H (Formula.iff b B))
            (imp (imp H (Formula.iff na (Proposition.neg a)))
              (imp (imp H (Formula.iff r (.or na b)))
                (imp H (Formula.iff r (imp A B)))))))
        (C * (M + 1)) := by
  let ψ : Formula (Fin 7) :=
    imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (imp (var 0) (Formula.iff (var 5) (Proposition.neg (var 1))))
          (imp (imp (var 0) (Formula.iff (var 6) (.or (var 5) (var 3))))
            (imp (var 0) (Formula.iff (var 6) (imp (var 2) (var 4)))))))
  exact ⟨Frege.tautBound 7 ψ.size, fun H a A b B na r M hH ha hA hb hB hna hr =>
    Frege.derivesIn_tautSubst (Γ := []) ψ (Frege.allBool_eq_true_iff.1 (by decide))
      ![H, a, A, b, B, na, r] (fun i => by fin_cases i <;> assumption)⟩

private theorem exists_frege_circuitExt_iff_bin_step (isOr : Bool) :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (A B : Formula (Fin N))
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (M : ℕ)
      (hle : (compileFormulaStep p (if isOr then .or A B else .and A B)).size ≤ gq),
      ProgramExtends (compileFormulaStep p (if isOr then .or A B else .and A B)).program q hle →
      (if isOr then Proposition.or A B else Proposition.and A B).size ≤ M →
      ∀ {sA sB : ℕ},
      let rA := compileFormulaStep p A
      let rB := compileFormulaStep rA.program B
      have hle' : rB.size + 1 ≤ gq := by cases isOr <;> exact hle
      Frege.DerivesIn ([] : List (Formula V))
        (imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (Wire.castLE (rB.le_size.trans (Nat.le_of_succ_le hle')) rA.out)))
            (A.subst (var ∘ fun i => w (.input i))))) sA →
      Frege.DerivesIn ([] : List (Formula V))
        (imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (Wire.castLE (Nat.le_of_succ_le hle') rB.out)))
            (B.subst (var ∘ fun i => w (.input i))))) sB →
      Frege.DerivesIn ([] : List (Formula V))
        (imp (andList (circuitExtLines w q))
          (Formula.iff
            (var (w (Wire.castLE hle (compileFormulaStep p
              (if isOr then .or A B else .and A B)).out)))
            ((if isOr then Proposition.or A B else Proposition.and A B).subst
              (var ∘ fun i => w (.input i)))))
        (sA + sB + C * ((gq + 1) * ((andList (circuitExtLines w q)).size + M + 1))) := by
  obtain ⟨Cbin, hCbin⟩ := frege_schema_compile_bin isOr
  refine ⟨25 + Cbin + 200, fun {V N g gq} p A B q w M hle hex hM sA sB hA hB => ?_⟩
  let H := andList (circuitExtLines w q)
  let Mbig := H.size + M
  let K := (gq + 1) * (Mbig + 1)
  have hK_ge : Mbig + 1 ≤ K := Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
  have hsz_AB : (if isOr then Proposition.or A B else Proposition.and A B).size =
      A.size + B.size + 1 := by cases isOr <;> rfl
  have hA_sub := Frege.size_subst_var_eq (fun i => w (.input i)) A
  have hB_sub := Frege.size_subst_var_eq (fun i => w (.input i)) B
  let rA := compileFormulaStep p A
  let rB := compileFormulaStep rA.program B
  have hle' : rB.size + 1 ≤ gq := by cases isOr <;> exact hle
  let aV := w (Wire.castLE (rB.le_size.trans (Nat.le_of_succ_le hle')) rA.out)
  let bV := w (Wire.castLE (Nat.le_of_succ_le hle') rB.out)
  let rAtom : Formula V := var (w (Wire.castLE hle' (.gate (Fin.last rB.size))))
  have hex' : ProgramExtends (rB.program.gate
      (binLine isOr (Wire.castLE rB.le_size rA.out) rB.out)) q hle' := by
    cases isOr <;> exact hex
  have hG : Frege.DerivesIn []
      (imp H (Formula.iff rAtom (if isOr then .or (var aV) (var bV) else .and (var aV) (var bV))))
      (25 * (gq + 1) * (H.size + 1)) := by
    have h := derivesIn_circuitExt_gate w hex'
    cases isOr <;> simpa only [binLine, gateFormula_or, gateFormula_and, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Wire.castLE_castSucc, Wire.castLE_trans,
      Bool.false_eq_true, ↓reduceIte] using h
  have hS := hCbin H (var aV) (A.subst (var ∘ fun i => w (.input i)))
    (var bV) (B.subst (var ∘ fun i => w (.input i))) rAtom Mbig
    (by omega) (by simp only [Proposition.size, Mbig]; omega) (by dsimp only [Mbig]; omega)
    (by simp only [Proposition.size, Mbig]; omega) (by dsimp only [Mbig]; omega)
    (by simp only [rAtom, Proposition.size, Mbig]; omega)
  have hcomb := (hS.dMp3 hA hB hG).mono (t := sA + sB + (25 + Cbin + 200) * K) (by
    have hG_le : 25 * (gq + 1) * (H.size + 1) ≤ 25 * K := by
      dsimp only [K, Mbig]; nlinarith
    have hS_le : Cbin * (Mbig + 1) ≤ Cbin * K := Nat.mul_le_mul_left Cbin hK_ge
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
    dsimp only [H, rAtom, aV, bV] at hG_le hrem ⊢
    nlinarith)
  cases isOr <;> exact hcomb

private theorem exists_frege_circuitExt_iff_imp_step :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (A B : Formula (Fin N))
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (M : ℕ)
      (hle : (compileFormulaStep p (.imp A B)).size ≤ gq),
      ProgramExtends (compileFormulaStep p (.imp A B)).program q hle →
      (Proposition.imp A B).size ≤ M →
      ∀ {sA sB : ℕ},
      let rA := compileFormulaStep p A
      let rB := compileFormulaStep rA.program B
      Frege.DerivesIn ([] : List (Formula V))
        (imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (Wire.castLE
              (rB.le_size.trans (Nat.le_of_succ_le (Nat.le_of_succ_le hle))) rA.out)))
            (A.subst (var ∘ fun i => w (.input i))))) sA →
      Frege.DerivesIn ([] : List (Formula V))
        (imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (Wire.castLE (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) rB.out)))
            (B.subst (var ∘ fun i => w (.input i))))) sB →
      Frege.DerivesIn ([] : List (Formula V))
        (imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (Wire.castLE hle (compileFormulaStep p (.imp A B)).out)))
            ((Proposition.imp A B).subst (var ∘ fun i => w (.input i)))))
        (sA + sB + C * ((gq + 1) * ((andList (circuitExtLines w q)).size + M + 1))) := by
  obtain ⟨Cimp, hCimp⟩ := frege_schema_compile_imp
  refine ⟨50 + Cimp + 300, fun {V N g gq} p A B q w M hle hex hM sA sB hA hB => ?_⟩
  let H := andList (circuitExtLines w q)
  let Mbig := H.size + M
  let K := (gq + 1) * (Mbig + 1)
  have hK_ge : Mbig + 1 ≤ K := Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
  let rA := compileFormulaStep p A
  let rB := compileFormulaStep rA.program B
  let outA_rB : Wire N rB.size := Wire.castLE rB.le_size rA.out
  let p1 := rB.program.gate ⟨.not, ![outA_rB]⟩
  have hex1_q : ProgramExtends p1 q (Nat.le_of_succ_le hle) :=
    ProgramExtends.trans (.step (.refl p1) _) hex
  have hA_sub := Frege.size_subst_var_eq (fun i => w (.input i)) A
  have hB_sub := Frege.size_subst_var_eq (fun i => w (.input i)) B
  let aV := w (Wire.castLE (rB.le_size.trans (Nat.le_of_succ_le (Nat.le_of_succ_le hle))) rA.out)
  let bV := w (Wire.castLE (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) rB.out)
  let naV := w (Wire.castLE (Nat.le_of_succ_le hle) (.gate (Fin.last rB.size)))
  let rAtom : Formula V := var (w (Wire.castLE hle (.gate (Fin.last (rB.size + 1)))))
  have hG1 : Frege.DerivesIn [] (imp H (Formula.iff (var naV) (Proposition.neg (var aV))))
      (25 * (gq + 1) * (H.size + 1)) := by
    simpa only [gateFormula_not, Function.comp_apply, Matrix.cons_val_zero, outA_rB,
      Wire.castLE_castSucc, Wire.castLE_trans] using derivesIn_circuitExt_gate w hex1_q
  have hG2 : Frege.DerivesIn [] (imp H (Formula.iff rAtom (.or (var naV) (var bV))))
      (25 * (gq + 1) * (H.size + 1)) := by
    have h := derivesIn_circuitExt_gate w hex
    simp only [gateFormula_or, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rwa [Wire.castLE_castSucc (a := rB.size + 1) hle, Wire.castLE_castSucc (a := rB.size + 1) hle,
      Wire.castLE_castSucc (a := rB.size)] at h
  have hS := hCimp H (var aV) (A.subst (var ∘ fun i => w (.input i)))
    (var bV) (B.subst (var ∘ fun i => w (.input i))) (var naV) rAtom Mbig
    (by omega) (by simp only [Proposition.size, Mbig] at hM ⊢; omega)
    (by simp only [Proposition.size] at hM; dsimp only [Mbig]; omega)
    (by simp only [Proposition.size, Mbig] at hM ⊢; omega)
    (by simp only [Proposition.size] at hM; dsimp only [Mbig]; omega)
    (by simp only [Proposition.size, Mbig] at hM ⊢; omega)
    (by simp only [rAtom, Proposition.size, Mbig] at hM ⊢; omega)
  refine (hS.dMp4 hA hB hG1 hG2).mono ?_
  have hG_le : 25 * (gq + 1) * (H.size + 1) ≤ 25 * K := by dsimp only [K, Mbig]; nlinarith
  have hS_le : Cimp * (Mbig + 1) ≤ Cimp * K := Nat.mul_le_mul_left Cimp hK_ge
  have hrem : (imp H (Formula.iff (var bV) (B.subst (var ∘ fun i => w (.input i))))).size +
      2 * (imp H (Formula.iff (var naV) (Proposition.neg (var aV)))).size +
      3 * (imp H (Formula.iff rAtom (.or (var naV) (var bV)))).size +
      4 * (imp H (Formula.iff rAtom (imp (A.subst (var ∘ fun i => w (.input i)))
        (B.subst (var ∘ fun i => w (.input i)))))).size + 6 ≤ 300 * K :=
    (by simp only [Proposition.size, Formula.size_iff, Proposition.neg, Bot.bot, rAtom, hA_sub,
          hB_sub, Mbig] at hM ⊢; omega : _ ≤ 300 * (Mbig + 1)).trans (Nat.mul_le_mul_left 300 hK_ge)
  have hring : 25 * K + 25 * K + Cimp * K + 300 * K = (50 + Cimp + 300) * K := by ring
  change _ ≤ sA + sB + (50 + Cimp + 300) * K
  dsimp only [H, rAtom, aV, bV, naV] at hG_le hrem ⊢
  omega

private theorem exists_frege_circuitExt_iff_compileFormulaStep :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (ψ : Formula (Fin N))
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (M : ℕ)
      (hle : (compileFormulaStep p ψ).size ≤ gq),
      ProgramExtends (compileFormulaStep p ψ).program q hle →
      ψ.size ≤ M →
      Frege.DerivesIn ([] : List (Formula V))
        (imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (Wire.castLE hle (compileFormulaStep p ψ).out)))
            (ψ.subst (var ∘ fun i => w (.input i)))))
        (C * ψ.size * (gq + 1) * ((andList (circuitExtLines w q)).size + M + 1)) := by
  obtain ⟨Cat, hCat⟩ := frege_schema_compile_atom
  obtain ⟨Cand, hCand⟩ := exists_frege_circuitExt_iff_bin_step false
  obtain ⟨Cor, hCor⟩ := exists_frege_circuitExt_iff_bin_step true
  obtain ⟨Cimp, hCimp⟩ := exists_frege_circuitExt_iff_imp_step
  let C0 := 25 + Cat + Cand + Cor + Cimp
  refine ⟨C0, fun {V N g gq} p ψ => ?_⟩
  have hcombine : ∀ {a b c gq' Hsz M : ℕ}, c ≤ C0 →
      C0 * a * (gq' + 1) * (Hsz + M + 1) + C0 * b * (gq' + 1) * (Hsz + M + 1) +
        c * ((gq' + 1) * (Hsz + M + 1)) ≤
      C0 * (a + b + 1) * (gq' + 1) * (Hsz + M + 1) := by
    intro a b c gq' Hsz M hc
    have : c * ((gq' + 1) * (Hsz + M + 1)) ≤ C0 * ((gq' + 1) * (Hsz + M + 1)) :=
      Nat.mul_le_mul_right _ hc
    linarith
  induction ψ generalizing g with
  | atom i =>
    intro q w M hle _ hM
    let H := andList (circuitExtLines w q)
    refine (hCat H (var (w (.input i))) (H.size + M) (by omega)
      (by simp only [Proposition.size] at hM ⊢; omega)).mono ?_
    simp only [Proposition.size, mul_one]
    exact Nat.mul_le_mul_right _ (by dsimp only [C0]; nlinarith)
  | falsum =>
    intro q w M hle hex _
    have h := derivesIn_circuitExt_gate w hex
    simp only [gateFormula_const_false] at h
    refine h.mono ?_
    simp only [Proposition.size, mul_one]
    have h25 : 25 * (gq + 1) ≤ C0 * (gq + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
    nlinarith
  | and A B ihA ihB | or A B ihA ihB =>
    intro q w M hle hex hM
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    obtain ⟨hexB, -, -⟩ := compileFormulaStep_spec B rA.program
    have hexB_q : ProgramExtends rB.program q (Nat.le_of_succ_le hle) :=
      ProgramExtends.trans (.step (.refl rB.program) _) hex
    have hA := ihA p q w M _ (hexB.trans hexB_q) (by simp only [Proposition.size] at hM; omega)
    have hB := ihB rA.program q w M _ hexB_q (by simp only [Proposition.size] at hM; omega)
    first
      | exact (hCand p A B q w M hle hex hM hA hB).mono (hcombine (by dsimp only [C0]; omega))
      | exact (hCor p A B q w M hle hex hM hA hB).mono (hcombine (by dsimp only [C0]; omega))
  | imp A B ihA ihB =>
    intro q w M hle hex hM
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let p1 := rB.program.gate ⟨.not, ![Wire.castLE rB.le_size rA.out]⟩
    obtain ⟨hexB, -, -⟩ := compileFormulaStep_spec B rA.program
    have hex1_q : ProgramExtends p1 q (Nat.le_of_succ_le hle) :=
      ProgramExtends.trans (.step (.refl p1) _) hex
    have hexB_q : ProgramExtends rB.program q (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) :=
      ProgramExtends.trans (.step (.refl rB.program) _) hex1_q
    have hA := ihA p q w M _ (hexB.trans hexB_q) (by simp only [Proposition.size] at hM; omega)
    have hB := ihB rA.program q w M _ hexB_q (by simp only [Proposition.size] at hM; omega)
    exact (hCimp p A B q w M hle hex hM hA hB).mono (hcombine (by dsimp only [C0]; omega))

/-- Specialization at the root of `compileFormula`: from
`andList (circuitExtLines w (compileFormula ψ).program)`, `Frege` derives
`var (w ((compileFormula ψ).outputs 0)) → ψ.subst (var ∘ fun i => w (.input i))` in symbol size
`≤ C * (ψ.size + 1) ^ 3`. -/
theorem exists_frege_circuitExt_imp_compileFormula :
    ∃ C : ℕ, ∀ {V : Type*} {N : ℕ} (ψ : Formula (Fin N))
      (w : Wire N (compileFormula ψ).size → V),
      Frege.DerivesIn ([] : List (Formula V))
        (imp (andList (circuitExtLines w (compileFormula ψ).program))
          (imp (var (w ((compileFormula ψ).outputs 0)))
            (ψ.subst (var ∘ fun i => w (.input i)))))
        (C * (ψ.size + 1) ^ 3) := by
  obtain ⟨Cstep, hCstep⟩ := exists_frege_circuitExt_iff_compileFormulaStep
  let ψproj : Formula (Fin 3) :=
    imp (imp (var 0) (Formula.iff (var 1) (var 2))) (imp (var 0) (imp (var 1) (var 2)))
  let Cproj := Frege.tautBound 3 ψproj.size
  refine ⟨100 * Cstep + 50 * Cproj + 500, fun {V N} ψ w => ?_⟩
  let r := compileFormulaStep (.empty : Program Boolean.signature N 0) ψ
  let H := andList (circuitExtLines w r.program)
  let outA : Formula V := var (w r.out)
  let ψ' : Formula V := ψ.subst (var ∘ fun i => w (.input i))
  have h1 := hCstep (.empty : Program Boolean.signature N 0) ψ r.program w ψ.size le_rfl (.refl _)
    le_rfl
  rw [Wire.castLE_self] at h1
  have hr_sz : r.size ≤ 2 * ψ.size := size_compileFormula_le ψ
  have hH_sz : H.size ≤ 24 * ψ.size + 3 :=
    (size_andList_circuitExtLines_le w r.program).trans (by change 12 * r.size + 3 ≤ _; omega)
  have hψ'_sz : ψ'.size = ψ.size := Frege.size_subst_var_eq (fun i => w (.input i)) ψ
  let M := 25 * (ψ.size + 1)
  have hp : Frege.DerivesIn []
      (imp (imp H (Formula.iff outA ψ')) (imp H (imp outA ψ'))) (Cproj * (M + 1)) :=
    Frege.derivesIn_tautSubst (Γ := []) ψproj (Frege.allBool_eq_true_iff.1 (by decide))
      ![H, outA, ψ'] (M := M) (fun i => by
        fin_cases i
        · exact hH_sz.trans (by dsimp only [M]; omega)
        · change outA.size ≤ M; simp only [outA, Proposition.size, M]; omega
        · change ψ'.size ≤ M; dsimp only [M]; omega)
  refine (hp.dMp h1).mono ?_
  have hP1 : (r.size + 1) * (H.size + ψ.size + 1) ≤ 100 * (ψ.size + 1) ^ 2 := by nlinarith
  have hL1_le : Cstep * ψ.size * (r.size + 1) * (H.size + ψ.size + 1) ≤
      100 * Cstep * (ψ.size + 1) ^ 3 := by
    calc Cstep * ψ.size * (r.size + 1) * (H.size + ψ.size + 1)
        = Cstep * ψ.size * ((r.size + 1) * (H.size + ψ.size + 1)) := by ring
      _ ≤ Cstep * (ψ.size + 1) * (100 * (ψ.size + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left Cstep (Nat.le_succ _)) hP1
      _ = 100 * Cstep * (ψ.size + 1) ^ 3 := by ring
  have hcube : ψ.size + 1 ≤ (ψ.size + 1) ^ 3 := Nat.le_self_pow (by decide) (ψ.size + 1)
  have hLp_le : Cproj * (M + 1) ≤ 50 * Cproj * (ψ.size + 1) ^ 3 := by
    have hM1 : M + 1 ≤ 50 * (ψ.size + 1) ^ 3 := by dsimp only [M]; omega
    exact (Nat.mul_le_mul_left Cproj hM1).trans (by ring_nf; exact le_rfl)
  have hhead : (imp H (imp outA ψ')).size ≤ 500 * (ψ.size + 1) ^ 3 := by
    simp only [Proposition.size, outA, hψ'_sz]; omega
  exact (Nat.add_le_add (Nat.add_le_add hhead hLp_le) hL1_le).trans (by ring_nf; exact le_rfl)

end Cslib.Logic.PL.EF
