/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Computability.Complexity.Classes.PP.AllenderTC0
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import Mathlib.Tactic.Ring

/-!
# `DLOGTIME`-uniform `AC⁰`, `LH ⊆ DLOGTIME-uniform AC⁰`, and strict separations

This module defines `DLOGTIME`-uniform `AC⁰` (`Cslib.Circuits.Boolean.DLOGTIMEUniformAC0`) over the
library's canonical unbounded-fan-in Boolean basis `Unbounded.signature` and binary direct
connection language encoding `encTC0DCLQuery` (after [BarringtonImmermanStraubing1990] and
[Vollmer1999, Definition 4.28]), proves its structural inclusions into `AC0` and
`DLOGTIMEUniformTC0`, proves the forward `FO(≤, BIT)`-to-`AC⁰` compilation step
`LH ⊆ DLOGTIMEUniformAC0` of the Barrington–Immerman–Straubing characterization
`LH = DLOGTIME-uniform AC⁰` (after [BarringtonImmermanStraubing1990] and
[Immerman1999, Theorems 5.22 and 5.30, Corollary 5.32]; the converse `DLOGTIMEUniformAC0 ⊆ LH`
remains open), and derives the strict separations `DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0` and
`DLOGTIMEUniformAC0 ⊂ AC0`.

## Proof outline

1. **Basis embedding into `DLOGTIMEUniformTC0`** (`DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0`):
   translating an `Unbounded.signature` circuit family along `Unbounded.toExt` preserves circuit
   semantics, size, depth, fan-in, and the binary direct connection language verbatim because
   `AC0GateKind.toNat` aligns codes `0 = not`, `1 = and`, `2 = or` with `TC0GateKind.toNat`.
2. **Forward `FO(≤, BIT)`-to-`AC⁰` compilation (`LH_subset_DLOGTIMEUniformAC0`)**:
   every ordered first-order sentence `φ` over `language (wordLanguage Bool)` is compiled in
   post-order into a fixed flat table of `M` nodes of maximum bound-variable arity `K`. For
   `n ≥ 2`, letting `w := Nat.size n` (so `n < 2 ^ w ≤ 2 * n`), gate index
   `g = id * 2 ^ (K * w) + ∑_{r < K} v_r * 2 ^ (r * w)` puts the post-order node index `id < M` in
   the high bits above the `K` fixed-width `w`-bit variable slots, making topological order
   (`childGate < parentGate`), depth `≤ M`, polynomial size `M * 2 ^ (K * w)`, and fan-in `≤ n + 2`
   automatic. Because all coordinate extractions, shifts, comparisons, and `Nat.testBit` run in
   strict linear time (`ComputableInDegree ... 1 1` from
   `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear`), the direct
   connection language lies in `DTIME encTC0DCLQuery id`. Finite lengths `n = 0, 1` use 1-gate
   circuits.
3. **Strict separations**:
   `majority_notMem_AC0` and `majority_mem_DLOGTIMEUniformTC0` separate
   `DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0`; countability of `P` (`countable_P`) via
   `DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 ⊆ P` against the uncountably many unary-slice
   languages in `AC0` yields `DLOGTIMEUniformAC0 ⊂ AC0`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0GateKind`, `AC0GateKind.ofOp`, `AC0GateKind.toNat`: gate tags in
  `Unbounded.signature` aligned with `TC0GateKind`.
* `Cslib.Circuits.Boolean.ac0DirectConnectionLanguage`: binary direct connection language for
  single-output `Unbounded.signature` circuit families.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0`: `DLOGTIME`-uniform `AC⁰`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_AC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0`: structural inclusions.
* `Cslib.Circuits.Boolean.LH_subset_DLOGTIMEUniformAC0`: forward compilation step
  `LH ⊆ DLOGTIMEUniformAC0` of `LH = DLOGTIME-uniform AC⁰`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_ssubset_DLOGTIMEUniformTC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_ssubset_AC0`: strict separations.

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [N. Immerman, *Descriptive Complexity*, Theorems 5.22 and 5.30, Corollary 5.32][Immerman1999]
* [H. Vollmer, *Introduction to Circuit Complexity*, Definition 4.28][Vollmer1999]
* [E. Allender, *The Permanent Requires Large Uniform Threshold Circuits*][Allender1999]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [M. Furst, J. B. Saxe, M. Sipser, *Parity, circuits, and the polynomial-time hierarchy*]
  [FurstSaxeSipser1984]
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open ComputableInDegree (boolAnd boolOr ite_one natAdd_one natEq_one natLt_one natLe_one
  natEq_const natSizeUnary modTwoPowNat shiftRightNat shiftLeftNat natTestBit)
open FirstOrder Language

namespace Cslib.Circuits.Boolean

/-! ### `DLOGTIME`-uniform `AC⁰` definitions, inclusions, and separations -/

/-- Gate operation tag in the unbounded-fan-in `AC⁰` basis `Unbounded.signature`. -/
inductive AC0GateKind where
  /-- Unary negation gate (`Unbounded.Op.not`). -/
  | not
  /-- Unbounded-fan-in conjunction gate (`Unbounded.Op.and m`). -/
  | and
  /-- Unbounded-fan-in disjunction gate (`Unbounded.Op.or m`). -/
  | or
  deriving DecidableEq, Repr

/-- Extract the `AC0GateKind` of an unbounded-fan-in gate operation. -/
@[expose] def AC0GateKind.ofOp : Unbounded.Op → AC0GateKind
  | .not => .not
  | .and _ => .and
  | .or _ => .or

/-- Natural code of an `AC0GateKind`: `0` = `not`, `1` = `and`, `2` = `or`, matching
`TC0GateKind.toNat`. -/
@[expose] def AC0GateKind.toNat : AC0GateKind → ℕ
  | .not => 0
  | .and => 1
  | .or => 2

/-- Direct connection language for single-output `Unbounded.signature` circuit families, reusing
`TC0DCLQuery` (`not` = 0, `and` = 1, `or` = 2) so inclusions into `DLOGTIMEUniformTC0` keep the
same binary query encoding (after [BarringtonImmermanStraubing1990], [Vollmer1999,
Definition 4.28]). -/
@[expose] def ac0DirectConnectionLanguage (C : ∀ n, Circuit Unbounded.signature n 1) :
    Set TC0DCLQuery :=
  {q | match q.tag with
    | 0 => q.arg0 = ((C q.inputLen).outputs 0).toNat ∧ q.arg1 = 0 ∧ q.arg2 = 0
    | 1 => ∃ hg : q.arg0 < (C q.inputLen).size,
        (AC0GateKind.ofOp ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op).toNat = q.arg1 ∧
        q.arg2 = 0
    | 2 => ∃ (hg : q.arg0 < (C q.inputLen).size)
        (hj : q.arg1 < ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op.arity),
        (((C q.inputLen).program.lines ⟨q.arg0, hg⟩).wires ⟨q.arg1, hj⟩).toNat = q.arg2
    | _ => False}

/-- **`DLOGTIME`-uniform `AC⁰`** (after [BarringtonImmermanStraubing1990], [Vollmer1999,
Definition 4.28]): constant-depth, polynomial-size/fan-in single-output `Unbounded.signature`
circuit families whose binary direct connection language lies in
`Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformAC0 : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.signature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ac0DirectConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
      (C n).depth ≤ d ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ AC⁰`**. -/
theorem DLOGTIMEUniformAC0_subset_AC0 : DLOGTIMEUniformAC0 ⊆ AC0 := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact ConstDepth.mem_iff.mpr ⟨d, s, hs, fun n =>
    ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

private theorem exists_wires_mapOp_toExt {n g : ℕ} (p : Program Unbounded.signature n g)
    (k : Fin g) (j v : ℕ) :
    (∃ hj : j < ((p.mapOp Unbounded.toExt).lines k).op.arity,
      (((p.mapOp Unbounded.toExt).lines k).wires ⟨j, hj⟩).toNat = v) ↔
    (∃ hj : j < (p.lines k).op.arity, ((p.lines k).wires ⟨j, hj⟩).toNat = v) := by
  have h := Program.lines_mapOp (φ := Unbounded.toExt) p k
  revert h
  generalize (p.mapOp Unbounded.toExt).lines k = L
  rintro rfl
  rfl

private theorem directConnectionLanguage_mapOp_toExt
    (C : ∀ n, Circuit Unbounded.signature n 1) :
    directConnectionLanguage (fun n => (C n).mapOp Unbounded.toExt) =
      ac0DirectConnectionLanguage C := by
  ext ⟨tag, n, a0, a1, a2⟩
  simp only [directConnectionLanguage, ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
  match tag with
  | 0 => simp only [Circuit.mapOp_outputs]; exact Iff.rfl
  | 1 =>
    simp only [Circuit.size_mapOp, Circuit.mapOp_program, Program.lines_mapOp, Line.mapOp_op]
    refine exists_congr fun hg => ?_
    cases ((C n).program.lines ⟨a0, hg⟩).op <;> rfl
  | 2 =>
    simp only [Circuit.size_mapOp, Circuit.mapOp_program]
    exact exists_congr fun hg => exists_wires_mapOp_toExt (C n).program ⟨a0, hg⟩ a1 a2
  | tag + 3 => exact Iff.rfl

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ DLOGTIME`-uniform `TC⁰`**: embedding `Unbounded.signature` into
`Unbounded.extSignature` via `Unbounded.toExt` preserves the binary direct connection language
verbatim. -/
theorem DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0 :
    DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt, d, s, hs, ?_, fun n => ?_⟩
  · rwa [directConnectionLanguage_mapOp_toExt]
  · refine ⟨(hC n).1.mapOp, ?_, ?_, ?_⟩
    · simpa only [Circuit.depth_mapOp] using (hC n).2.1
    · simpa only [Circuit.size_mapOp] using (hC n).2.2.1
    · simpa only [Circuit.fanInAtMost_mapOp] using (hC n).2.2.2

/-- **`DLOGTIME`-uniform `AC⁰ ⊂ DLOGTIME`-uniform `TC⁰`**: witnessed unconditionally by
`Language.ofSlices majority` (from `majority_mem_DLOGTIMEUniformTC0` and
`majority_notMem_AC0`). -/
theorem DLOGTIMEUniformAC0_ssubset_DLOGTIMEUniformTC0 :
    DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0 :=
  (Set.ssubset_iff_of_subset DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0).2
    ⟨Language.ofSlices majority, majority_mem_DLOGTIMEUniformTC0,
      fun h => majority_notMem_AC0 (DLOGTIMEUniformAC0_subset_AC0 h)⟩

/-- **`DLOGTIME`-uniform `AC⁰ ⊂ AC⁰`**: every unary-slice language `{w | w.length ∈ S}` lies in
non-uniform `AC⁰` (by a 1-gate constant circuit at each length), giving uncountably many languages
in `AC⁰`, whereas `DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 ⊆ P encBits` is countable. -/
theorem DLOGTIMEUniformAC0_ssubset_AC0 : DLOGTIMEUniformAC0 ⊂ AC0 := by
  classical
  refine (Set.ssubset_iff_of_subset DLOGTIMEUniformAC0_subset_AC0).2 ?_
  by_contra hnot
  push Not at hnot
  have hsub : AC0 ⊆ Complexity.P encBits := fun L hL =>
    DLOGTIMEUniformTC0_subset_P (DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0 (hnot L hL))
  let unaryLang : Set ℕ → Language Bool := fun S => {w | w.length ∈ S}
  have hunary_AC0 (S : Set ℕ) : unaryLang S ∈ AC0 := by
    refine ConstDepth.mem_iff.mpr ⟨1, fun _ => 1, by fun_prop, fun n => ?_⟩
    refine ⟨Unbounded.constCircuit (Signature.Hom.id _) (decide (n ∈ S)),
      fun x => funext fun _ => ?_, Unbounded.depth_constCircuit_le _,
      (Unbounded.size_constCircuit _).le⟩
    rw [Unbounded.eval_constCircuit, single, Bool.eq_iff_iff, decide_eq_true_eq,
      Language.slice_eq_true_iff]
    change n ∈ S ↔ (List.ofFn x).length ∈ S
    rw [List.length_ofFn]
  have hinj : Function.Injective fun S : Set ℕ =>
      (⟨unaryLang S, hsub (hunary_AC0 S)⟩ : Complexity.P encBits) := by
    intro S T hST
    ext n
    have hmem := Set.ext_iff.mp (congrArg Subtype.val hST) (List.replicate n false)
    simpa only [unaryLang, Set.mem_ofPred_eq, List.length_replicate] using hmem
  have : Countable (Complexity.P encBits) := (Complexity.countable_P encBits).to_subtype
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective f hf

/-! ### Local linear-degree shorthands for DCL construction -/

private theorem deg_const1 {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (b : β) :
    ComputableInDegree (fun _ : α => b) encIn encOut 1 1 :=
  (ComputableInDegree.const b).mono (d' := 1) (e' := 1) (by decide) (by decide)

private theorem deg_comp11 {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInDegree f encB encC 1 1) (hg : ComputableInDegree g encA encB 1 1) :
    ComputableInDegree (fun x => f (g x)) encA encC 1 1 :=
  (hf.comp hg).mono (d' := 1) (e' := 1) (by decide) (by decide)

private theorem deg_bin11 {α β₁ β₂ γ : Type} {encA : α ↪ List Bool}
    {encB₁ : β₁ ↪ List Bool} {encB₂ : β₂ ↪ List Bool} {encC : γ ↪ List Bool}
    {f : β₁ × β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : ComputableInDegree f (encProd encB₁ encB₂) encC 1 1)
    (hg₁ : ComputableInDegree g₁ encA encB₁ 1 1)
    (hg₂ : ComputableInDegree g₂ encA encB₂ 1 1) :
    ComputableInDegree (fun x => f (g₁ x, g₂ x)) encA encC 1 1 :=
  (hf.comp (hg₁.prod hg₂)).mono (d' := 1) (e' := 1) (by decide) (by decide)

private theorem deg_unaryConstMul (c : ℕ) :
    ComputableInDegree (fun w : ℕ => c * w) encUnary encUnary 1 1 := by
  induction c with
  | zero => simpa only [Nat.zero_mul] using (deg_const1 (encIn := encUnary) (encOut := encUnary) 0)
  | succ c ih =>
    exact (ih.append ComputableInDegree.id' (encOut := encUnary)
      (g := fun w => (c + 1) * w) fun w => by
        simp only [encUnary_apply, ← List.replicate_add]; congr 1; ring).mono
      (d' := 1) (e' := 1) (by decide) (by decide)

/-! ### `LH ⊆ DLOGTIMEUniformAC0`: ordered `FO(≤, BIT)` compilation -/

/-- Terms in `Ordered.language (WordMSO.wordLanguage Bool)` with `m` bound variables and no free
variables: since the vocabulary has only the nullary numeric constants `0`, `1`, `max`, every term
is either a bound variable or one of those three constants. -/
private inductive SimpleTerm (m : ℕ) where
  | var (i : Fin m)
  | zero
  | one
  | max

private def SimpleTerm.ofTerm {m : ℕ} :
    (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m) → SimpleTerm m
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var i
  | .func (.inl f) _ => Empty.elim f
  | .func (.inr .zero) _ => .zero
  | .func (.inr .one) _ => .one
  | .func (.inr .max) _ => .max

private def SimpleTerm.evalNat (n : ℕ) (env : ℕ → ℕ) {m : ℕ} : SimpleTerm m → ℕ
  | .var i => env i.val
  | .zero => 0
  | .one => 1
  | .max => n - 1

private theorem SimpleTerm.evalNat_eq_realize {w : List Bool} (hw : 2 ≤ w.length) {m : ℕ}
    (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
    (v : Fin m → Fin w.length) :
    (SimpleTerm.ofTerm t).evalNat w.length (fun r => if h : r < m then (v ⟨r, h⟩).val else 0) =
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
        (Sum.elim Empty.elim v) t).val := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp only [SimpleTerm.ofTerm, SimpleTerm.evalNat, i.isLt, ↓reduceDIte]; rfl
  | func f ts =>
    rcases f with f | f
    · exact f.elim
    · cases f <;> rfl

/-- Atomic formulas over `Ordered.language (WordMSO.wordLanguage Bool)` with `m` bound variables. -/
private inductive FOAtom (m : ℕ) where
  | falsum
  | eq (t₁ t₂ : SimpleTerm m)
  | lt (t₁ t₂ : SimpleTerm m)
  | le (t₁ t₂ : SimpleTerm m)
  | bit (t₁ t₂ : SimpleTerm m)
  | letter (b : Bool) (t : SimpleTerm m)

/-- First-order AST over `{atom, not, or, all}` so every AST node compiles to a single gate per
variable assignment. -/
private inductive FOAst : ℕ → Type where
  | atom {m : ℕ} (a : FOAtom m) : FOAst m
  | not {m : ℕ} (ψ : FOAst m) : FOAst m
  | or {m : ℕ} (ψ₁ ψ₂ : FOAst m) : FOAst m
  | all {m : ℕ} (ψ : FOAst (m + 1)) : FOAst m

private def FOAst.ofBoundedFormula :
    {m : ℕ} →
      (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
        Empty m → FOAst m
  | _, .falsum => .atom .falsum
  | _, .equal t₁ t₂ => .atom (.eq (.ofTerm t₁) (.ofTerm t₂))
  | _, .rel (.inl .lt) ts => .atom (.lt (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, .rel (.inl (.letter b)) ts => .atom (.letter b (.ofTerm (ts 0)))
  | _, .rel (.inr .le) ts => .atom (.le (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, .rel (.inr .bit) ts => .atom (.bit (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, .imp φ₁ φ₂ => .or (.not (ofBoundedFormula φ₁)) (ofBoundedFormula φ₂)
  | _, .all ψ => .all (ofBoundedFormula ψ)

private def FOAtom.eval (n : ℕ) (x : BitString n) (env : ℕ → ℕ) {m : ℕ} : FOAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (t₁.evalNat n env = t₂.evalNat n env)
  | .lt t₁ t₂ => decide (t₁.evalNat n env < t₂.evalNat n env)
  | .le t₁ t₂ => decide (t₁.evalNat n env ≤ t₂.evalNat n env)
  | .bit t₁ t₂ => (t₁.evalNat n env).testBit (t₂.evalNat n env)
  | .letter b t =>
    if h : t.evalNat n env < n then decide (x ⟨t.evalNat n env, h⟩ = b) else false

private def FOAst.eval (n : ℕ) (x : BitString n) : {m : ℕ} → FOAst m → (Fin m → Fin n) → Bool
  | _, .atom a, v => a.eval n x fun r => if h : r < _ then (v ⟨r, h⟩).val else 0
  | _, .not ψ, v => !ψ.eval n x v
  | _, .or ψ₁ ψ₂, v => ψ₁.eval n x v || ψ₂.eval n x v
  | _, .all ψ, v => decide (∀ j : Fin n, ψ.eval n x (Fin.snoc v j) = true)

private theorem FOAst.eval_ofBoundedFormula {w : List Bool} (hw : 2 ≤ w.length) :
    ∀ {m : ℕ}
      (φ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
        Empty m)
      (v : Fin m → Fin w.length),
      (FOAst.ofBoundedFormula φ).eval w.length (fun i => w[i]) v = true ↔
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ Empty.elim v
  | _, .falsum, _ => by
    change false = true ↔ False
    simp only [Bool.false_eq_true]
  | _, .equal t₁ t₂, v => by
    change decide ((SimpleTerm.ofTerm t₁).evalNat w.length _ =
        (SimpleTerm.ofTerm t₂).evalNat w.length _) = true ↔
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) t₁ =
        @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) t₂
    rw [decide_eq_true_eq, SimpleTerm.evalNat_eq_realize hw t₁ v,
      SimpleTerm.evalNat_eq_realize hw t₂ v, Fin.val_inj]
  | _, .rel (.inl .lt) ts, v => by
    let xs : Fin 2 → Fin w.length := fun i =>
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
    simp only [FOAst.ofBoundedFormula, FOAst.eval, FOAtom.eval, decide_eq_true_eq,
      SimpleTerm.evalNat_eq_realize hw _ v]
    exact Fin.lt_def.symm.trans (Cslib.Logic.WordMSO.wordStructure.relMap_ltSymb w xs).symm
  | _, .rel (.inl (.letter b)) ts, v => by
    let xs : Fin 1 → Fin w.length := fun i =>
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
    have hval := SimpleTerm.evalNat_eq_realize hw (ts 0) v
    simp only [FOAst.ofBoundedFormula, FOAst.eval, FOAtom.eval]
    have hlt := hval ▸ (xs 0).isLt
    rw [dite_eq_left hlt, decide_eq_true_eq, show ⟨_, hlt⟩ = xs 0 from Fin.ext hval]
    exact (Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb w b xs).symm
  | _, .rel (.inr .le) ts, v => by
    change decide ((SimpleTerm.ofTerm (ts 0)).evalNat w.length _ ≤
        (SimpleTerm.ofTerm (ts 1)).evalNat w.length _) = true ↔
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts 0) ≤
        @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts 1))
    rw [decide_eq_true_eq, SimpleTerm.evalNat_eq_realize hw (ts 0) v,
      SimpleTerm.evalNat_eq_realize hw (ts 1) v, Fin.le_def]
  | _, .rel (.inr .bit) ts, v => by
    change ((SimpleTerm.ofTerm (ts 0)).evalNat w.length _).testBit
        ((SimpleTerm.ofTerm (ts 1)).evalNat w.length _) = true ↔
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
          (Sum.elim Empty.elim v) (ts 0)).val.testBit
        (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
          (Sum.elim Empty.elim v) (ts 1)).val = true
    rw [SimpleTerm.evalNat_eq_realize hw (ts 0) v, SimpleTerm.evalNat_eq_realize hw (ts 1) v]
  | _, .imp φ₁ φ₂, v => by
    change (!(FOAst.ofBoundedFormula φ₁).eval w.length (fun i => w[i]) v ||
        (FOAst.ofBoundedFormula φ₂).eval w.length (fun i => w[i]) v) = true ↔
      (@BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ₁ Empty.elim v →
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ₂ Empty.elim v)
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ← FOAst.eval_ofBoundedFormula hw φ₁ v, ← FOAst.eval_ofBoundedFormula hw φ₂ v]
    tauto
  | _, .all ψ, v => by
    change decide (∀ j : Fin w.length,
        (FOAst.ofBoundedFormula ψ).eval w.length (fun i => w[i]) (Fin.snoc v j) = true) = true ↔
      ∀ j : Fin w.length,
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ ψ Empty.elim
          (Fin.snoc v j)
    rw [decide_eq_true_eq]
    exact forall_congr' fun j => FOAst.eval_ofBoundedFormula hw ψ (Fin.snoc v j)

/-- Post-order compiled node of an `FOAst`. -/
private inductive FlatNode where
  | atom (m : ℕ) (a : FOAtom m)
  | not (m : ℕ) (child : ℕ)
  | or (m : ℕ) (left right : ℕ)
  | all (m : ℕ) (body : ℕ)

private def FlatNode.maxArity : FlatNode → ℕ
  | .atom m _ => m
  | .not m _ => m
  | .or m _ _ => m
  | .all m _ => m + 1

/-- Well-formedness of a flat post-order node at index `idx` under arity ceiling `K`. -/
private def FlatNode.Valid (K idx : ℕ) : FlatNode → Prop
  | .atom m _ => m ≤ K
  | .not m c => m ≤ K ∧ c < idx
  | .or m l r => m ≤ K ∧ l < idx ∧ r < idx
  | .all m b => m + 1 ≤ K ∧ b < idx

private def compileAcc (acc : List FlatNode) : {m : ℕ} → FOAst m → List FlatNode × ℕ
  | m, .atom a => (acc ++ [.atom m a], acc.length)
  | m, .not ψ =>
    let (acc₁, c) := compileAcc acc ψ
    (acc₁ ++ [.not m c], acc₁.length)
  | m, .or ψ₁ ψ₂ =>
    let (acc₁, l) := compileAcc acc ψ₁
    let (acc₂, r) := compileAcc acc₁ ψ₂
    (acc₂ ++ [.or m l r], acc₂.length)
  | m, .all ψ =>
    let (acc₁, b) := compileAcc acc ψ
    (acc₁ ++ [.all m b], acc₁.length)

private def maxListArity (nodes : List FlatNode) : ℕ :=
  nodes.foldl (fun acc node => max acc node.maxArity) 0

private theorem le_maxListArity_of_mem {nodes : List FlatNode} {node : FlatNode}
    (h : node ∈ nodes) : node.maxArity ≤ maxListArity nodes := by
  have hfold (l : List FlatNode) (init : ℕ) :
      init ≤ l.foldl (fun a x => max a x.maxArity) init ∧
      ∀ x ∈ l, x.maxArity ≤ l.foldl (fun a y => max a y.maxArity) init := by
    induction l generalizing init with
    | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (max init a.maxArity)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  exact (hfold nodes 0).2 node h

/-! #### Bit-packed gate arithmetic -/

private abbrev gateCoord (w g r : ℕ) : ℕ :=
  (g / 2 ^ (r * w)) % 2 ^ w

private theorem mul_add_div_right {a b m : ℕ} (hm : 0 < m) :
    (a * m + b) / m = a + b / m := by
  rw [Nat.mul_comm, Nat.mul_add_div hm]

private theorem gateCoord_mul_two_pow_add {w M r a b : ℕ} (hr : r < M) :
    gateCoord w (a * 2 ^ (M * w) + b) r = gateCoord w b r := by
  have hsplit : M * w = r * w + (w + (M - 1 - r) * w) := by
    have : M = r + (1 + (M - 1 - r)) := by omega
    conv_lhs => rw [this]
    ring
  have hpow1 : a * 2 ^ (M * w) = 2 ^ (r * w) * (a * 2 ^ (w + (M - 1 - r) * w)) := by
    rw [hsplit, pow_add]; ring
  have hpow2 : a * 2 ^ (w + (M - 1 - r) * w) = 2 ^ w * (a * 2 ^ ((M - 1 - r) * w)) := by
    rw [pow_add]; ring
  rw [gateCoord, gateCoord, hpow1, Nat.mul_add_div (by positivity), hpow2, Nat.mul_add_mod]

private theorem gateCoord_mod_two_pow {w M r g : ℕ} (hr : r < M) :
    gateCoord w (g % 2 ^ (M * w)) r = gateCoord w g r := by
  have h := gateCoord_mul_two_pow_add (w := w) (M := M) (r := r) (a := g / 2 ^ (M * w))
    (b := g % 2 ^ (M * w)) hr
  rw [Nat.mul_comm, Nat.div_add_mod] at h
  exact h.symm

private theorem childGate_lt_parent {w K c id g : ℕ} (hc : c < id) (hid : id = g / 2 ^ (K * w)) :
    c * 2 ^ (K * w) + g % 2 ^ (K * w) < g := by
  have hmod : g % 2 ^ (K * w) < 2 ^ (K * w) := Nat.mod_lt _ (by positivity)
  have hle : (c + 1) * 2 ^ (K * w) ≤ (g / 2 ^ (K * w)) * 2 ^ (K * w) :=
    Nat.mul_le_mul_right _ (by omega)
  have hdiv : (g / 2 ^ (K * w)) * 2 ^ (K * w) ≤ g := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le g _
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

private theorem allChildGate_low_lt {w K m j g : ℕ} (hm : m + 1 ≤ K) (hj : j < 2 ^ w) :
    j * 2 ^ (m * w) + g % 2 ^ (m * w) < 2 ^ (K * w) := by
  have hmod : g % 2 ^ (m * w) < 2 ^ (m * w) := Nat.mod_lt _ (by positivity)
  have hstep : (j + 1) * 2 ^ (m * w) ≤ 2 ^ w * 2 ^ (m * w) := Nat.mul_le_mul_right _ (by omega)
  have hpow : 2 ^ w * 2 ^ (m * w) = 2 ^ ((m + 1) * w) := by rw [← pow_add]; congr 1; ring
  have hle : 2 ^ ((m + 1) * w) ≤ 2 ^ (K * w) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w hm)
  rw [Nat.add_mul, Nat.one_mul] at hstep
  omega

private theorem allChildGate_lt_parent {w K m b id j g : ℕ} (hb : b < id)
    (hid : id = g / 2 ^ (K * w)) (hm : m + 1 ≤ K) (hj : j < 2 ^ w) :
    b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w)) < g := by
  have hlow := allChildGate_low_lt (g := g) hm hj
  have hle : (b + 1) * 2 ^ (K * w) ≤ (g / 2 ^ (K * w)) * 2 ^ (K * w) :=
    Nat.mul_le_mul_right _ (by omega)
  have hdiv : (g / 2 ^ (K * w)) * 2 ^ (K * w) ≤ g := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le g _
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

private theorem gateCoord_allChild {w K m b j g : ℕ} (hm : m + 1 ≤ K) (hj : j < 2 ^ w)
    (r : Fin (m + 1)) :
    gateCoord w (b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w))) r.val =
      Fin.lastCases j (fun r' => gateCoord w g r'.val) r := by
  refine Fin.lastCases ?_ (fun r' => ?_) r
  · simp only [Fin.lastCases_last, Fin.val_last]
    rw [gateCoord_mul_two_pow_add (by omega : m < K), gateCoord,
      mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.add_zero, Nat.mod_eq_of_lt hj]
  · simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
    have hrew : b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w)) =
        (b * 2 ^ ((K - m) * w) + j) * 2 ^ (m * w) + g % 2 ^ (m * w) := by
      have hsplit : 2 ^ (K * w) = 2 ^ ((K - m) * w) * 2 ^ (m * w) := by
        rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [hsplit]; ring
    rw [hrew, gateCoord_mul_two_pow_add r'.isLt, gateCoord_mod_two_pow r'.isLt]

private theorem toNat_castLE {n a b : ℕ} (h : a ≤ b) (w : Wire n a) :
    (Wire.castLE h w).toNat = w.toNat := by
  cases w <;> rfl

private theorem trace_ofLines_eq {σ : Signature} {n N : ℕ}
    (f : (k : Fin N) → Line σ n k.val) (I : Interpretation σ Bool) (x : Fin n → Bool)
    (g : Fin N) (line : Line σ n g.val) (hfl : f g = line) :
    (Program.ofLines f).trace I x (.gate g) =
      I line.op fun a => (Program.ofLines f).trace I x (Wire.castLE g.isLt.le (line.wires a)) := by
  subst hfl
  rw [Program.trace_gate, Program.lines_ofLines]
  rfl

/-! #### Flat-table `AC⁰` circuit construction for `n ≥ 2` -/

private def evalStaticAtom (n : ℕ) (env : ℕ → ℕ) {m : ℕ} : FOAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (t₁.evalNat n env = t₂.evalNat n env)
  | .lt t₁ t₂ => decide (t₁.evalNat n env < t₂.evalNat n env)
  | .le t₁ t₂ => decide (t₁.evalNat n env ≤ t₂.evalNat n env)
  | .bit t₁ t₂ => (t₁.evalNat n env).testBit (t₂.evalNat n env)
  | .letter _ _ => false

private def nodeKindCode (n g : ℕ) : FlatNode → ℕ
  | .atom _ (.letter b t) =>
    if t.evalNat n (gateCoord (Nat.size n) g) < n then (if b then 1 else 0) else 2
  | .atom _ a => if evalStaticAtom n (gateCoord (Nat.size n) g) a then 1 else 2
  | .not _ _ => 0
  | .or _ _ _ => 2
  | .all _ _ => 1

private def nodeEdgeMatch (K n g j v : ℕ) : FlatNode → Bool
  | .atom _ (.letter _ t) =>
    let pos := t.evalNat n (gateCoord (Nat.size n) g)
    decide (pos < n) && decide (j = 0) && decide (v = pos)
  | .atom _ _ => false
  | .not _ c =>
    decide (j = 0) && decide (v = n + (c * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)))
  | .or _ l r =>
    (decide (j = 0) && decide (v = n + (l * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)))) ||
    (decide (j = 1) && decide (v = n + (r * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n))))
  | .all m b =>
    decide (j < n) &&
    decide (v = n + (b * 2 ^ (K * Nat.size n) +
      (j * 2 ^ (m * Nat.size n) + g % 2 ^ (m * Nat.size n))))

private def flatGateLineOfNode (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    Line Unbounded.signature n g :=
  let w := Nat.size n
  let stride := 2 ^ (K * w)
  let constLine (b : Bool) : Line Unbounded.signature n g :=
    if b then ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩
  match node, hv with
  | .atom m a, _ =>
    match a with
    | .letter b t =>
      let pos := t.evalNat n (gateCoord w g)
      if hpos : pos < n then
        if b then ⟨.and 1, fun _ => .input ⟨pos, hpos⟩⟩
        else ⟨.not, fun _ => .input ⟨pos, hpos⟩⟩
      else ⟨.or 0, Fin.elim0⟩
    | .falsum => constLine (evalStaticAtom n (gateCoord w g) (.falsum : FOAtom m))
    | .eq t₁ t₂ => constLine (evalStaticAtom n (gateCoord w g) (.eq t₁ t₂))
    | .lt t₁ t₂ => constLine (evalStaticAtom n (gateCoord w g) (.lt t₁ t₂))
    | .le t₁ t₂ => constLine (evalStaticAtom n (gateCoord w g) (.le t₁ t₂))
    | .bit t₁ t₂ => constLine (evalStaticAtom n (gateCoord w g) (.bit t₁ t₂))
  | .not _ c, hv =>
    ⟨.not, fun _ => .gate ⟨c * stride + g % stride, childGate_lt_parent hv.2 rfl⟩⟩
  | .or _ l r, hv =>
    ⟨.or 2, fun j =>
      if j.val = 0 then .gate ⟨l * stride + g % stride, childGate_lt_parent hv.2.1 rfl⟩
      else .gate ⟨r * stride + g % stride, childGate_lt_parent hv.2.2 rfl⟩⟩
  | .all m b, hv =>
    ⟨.and n, fun j =>
      .gate ⟨b * stride + (j.val * 2 ^ (m * w) + g % 2 ^ (m * w)),
        allChildGate_lt_parent hv.2 rfl hv.1 (lt_trans j.isLt (Nat.lt_size_self n))⟩⟩

private theorem flatGateLineOfNode_arity_le (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (flatGateLineOfNode K n g node hv).op.arity ≤ n + 2 := by
  cases node with
  | atom _ a =>
    cases a <;> simp only [flatGateLineOfNode] <;> split_ifs <;>
      simp only [Unbounded.Op.arity] <;> omega
  | not _ _ | or _ _ _ | all _ _ => simp only [flatGateLineOfNode, Unbounded.Op.arity]; omega

private theorem flatGateLineOfNode_kind (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (AC0GateKind.ofOp (flatGateLineOfNode K n g node hv).op).toNat = nodeKindCode n g node := by
  cases node with
  | atom _ a =>
    cases a with
    | letter b t => simp only [flatGateLineOfNode, nodeKindCode]; split_ifs <;> cases b <;> rfl
    | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ =>
      simp only [flatGateLineOfNode, nodeKindCode]; split_ifs <;> rfl
  | not _ _ | or _ _ _ | all _ _ => rfl

private theorem flatGateLineOfNode_edge_iff (K n g j v : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (∃ hj : j < (flatGateLineOfNode K n g node hv).op.arity,
      ((flatGateLineOfNode K n g node hv).wires ⟨j, hj⟩).toNat = v) ↔
      nodeEdgeMatch K n g j v node = true := by
  cases node with
  | atom _ a =>
    cases a with
    | letter b t =>
      dsimp only [flatGateLineOfNode]
      simp only [nodeEdgeMatch, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hpos : t.evalNat n (gateCoord (Nat.size n) g) < n
      · rw [dite_eq_left hpos]
        cases b <;>
          simp only [↓reduceIte, Bool.false_eq_true, Unbounded.Op.arity, hpos, true_and] <;>
          exact ⟨fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩⟩
      · rw [dite_eq_right hpos]
        simp only [Unbounded.Op.arity, hpos, false_and, iff_false, not_exists]
        intro hj; omega
    | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ =>
      dsimp only [flatGateLineOfNode]
      simp only [nodeEdgeMatch, Bool.false_eq_true, iff_false, not_exists]
      split_ifs <;> (intro hj; simp only [Unbounded.Op.arity] at hj; omega)
  | not _ c =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Wire.toNat_gate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩⟩
  | or _ l r =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hj, hw⟩
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte, Wire.toNat_gate] at hw; exact Or.inl ⟨hj0, hw.symm⟩
      · simp only [hj0, ↓reduceIte, Wire.toNat_gate] at hw; exact Or.inr ⟨by omega, hw.symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by decide, rfl⟩
  | all m b =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Wire.toNat_gate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hw⟩ => ⟨hj, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨hj, hw.symm⟩⟩

private theorem wire_ne_gate_of_letter {n g : ℕ} (b : Bool) (pos : ℕ) [hdec : Decidable (pos < n)] :
    let line : Line Unbounded.signature n g :=
      if hpos : pos < n then
        if b then ⟨.and 1, fun _ => .input ⟨pos, hpos⟩⟩
        else ⟨.not, fun _ => .input ⟨pos, hpos⟩⟩
      else ⟨.or 0, Fin.elim0⟩
    ∀ (a : Fin line.op.arity) (j : Fin g), line.wires a ≠ .gate j := by
  cases hdec with
  | isFalse _ => intro _ a; exact a.elim0
  | isTrue _ => cases b <;> (intro _ _ _ h; cases h)

private theorem flatGateLineOfNode_gate_div_lt (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n)))
    (a : Fin (flatGateLineOfNode K n g node hv).op.arity) (j : Fin g)
    (hw : (flatGateLineOfNode K n g node hv).wires a = .gate j) :
    j.val / 2 ^ (K * Nat.size n) < g / 2 ^ (K * Nat.size n) := by
  cases node with
  | atom _ a' =>
    cases a' with
    | letter b t =>
      exact False.elim (wire_ne_gate_of_letter b (t.evalNat n (gateCoord (Nat.size n) g)) a j hw)
    | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ =>
      dsimp only [flatGateLineOfNode] at a
      split_ifs at a <;> exact a.elim0
  | not _ c =>
    dsimp only [flatGateLineOfNode] at hw
    have hjv := (congrArg Fin.val (Wire.gate.inj hw)).symm
    rw [hjv, mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.add_zero]
    exact hv.2
  | or _ l r =>
    dsimp only [flatGateLineOfNode] at hw
    split_ifs at hw <;> {
      have hjv := (congrArg Fin.val (Wire.gate.inj hw)).symm
      rw [hjv, mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.add_zero]
      first | exact hv.2.1 | exact hv.2.2 }
  | all m b =>
    dsimp only [flatGateLineOfNode] at hw
    have hjv := (congrArg Fin.val (Wire.gate.inj hw)).symm
    have hlow := allChildGate_low_lt (w := Nat.size n) (K := K) (m := m) (j := a.val) (g := g)
      hv.1 (lt_trans a.isLt (Nat.lt_size_self n))
    rw [hjv, mul_add_div_right (by positivity), Nat.div_eq_of_lt hlow, Nat.add_zero]
    exact hv.2

private def flatGateLine (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (n : ℕ) (k : Fin (nodes.length * 2 ^ (K * Nat.size n))) :
    Line Unbounded.signature n k.val :=
  have hid : k.val / 2 ^ (K * Nat.size n) < nodes.length :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr k.isLt
  flatGateLineOfNode K n k.val nodes[k.val / 2 ^ (K * Nat.size n)] (hvalid _ hid)

private def flatCircuit (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) : Circuit Unbounded.signature n 1 where
  size := nodes.length * 2 ^ (K * Nat.size n)
  program := Program.ofLines (flatGateLine nodes K hvalid n)
  outputs := fun _ =>
    .gate ⟨(nodes.length - 1) * 2 ^ (K * Nat.size n),
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩

private theorem flatCircuit_fanInAtMost (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) :
    (flatCircuit nodes K hvalid hne n).FanInAtMost (n + 2) := by
  rw [Circuit.FanInAtMost, Program.fanInAtMost_iff]
  intro k
  dsimp only [flatCircuit] at k ⊢
  rw [Program.lines_ofLines]
  exact flatGateLineOfNode_arity_le K n k.val _ _

private theorem flatCircuit_depth_le (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) :
    (flatCircuit nodes K hvalid hne n).depth ≤ nodes.length := by
  set stride := 2 ^ (K * Nat.size n)
  set f := flatGateLine nodes K hvalid n
  have hgate : ∀ id : ℕ, ∀ k : Fin (nodes.length * stride),
      k.val / stride = id → (Program.ofLines f).depths k ≤ id + 1 := by
    intro id
    induction id using Nat.strong_induction_on with
    | _ id ih =>
      intro k hk
      rw [Program.depths_eq_depth_lines, Program.lines_ofLines, ← Line.depthWith_one,
        Line.depthWith_eq_sup]
      simp only [Pi.one_apply, Line.mapWires, Function.comp_apply]
      refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
      cases hwf : (f k).wires a with
      | input i => simp only [Wire.castLE, Program.wireDepths_input, Nat.zero_le]
      | gate j' =>
        simp only [Wire.castLE, Program.wireDepths_gateWire]
        have hj_lt : j'.val / stride < id :=
          hk ▸ flatGateLineOfNode_gate_div_lt K n k.val _ _ a j' hwf
        exact Nat.le_of_lt_succ (Nat.lt_of_le_of_lt
          (ih (j'.val / stride) hj_lt (j'.castLE k.isLt.le) rfl) (Nat.succ_lt_succ hj_lt))
  rw [Circuit.depth_le_iff]
  intro _
  have hle := hgate (nodes.length - 1) ⟨(nodes.length - 1) * stride,
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩ (Nat.mul_div_cancel _ (by positivity))
  change (Program.ofLines f).depths ⟨(nodes.length - 1) * stride, _⟩ ≤ nodes.length
  omega

/-! #### Compilation correctness and semantic equivalence -/

private theorem compileAcc_prefix_length (acc : List FlatNode) {m : ℕ} (φ : FOAst m) :
    acc <+: (compileAcc acc φ).1 ∧ (compileAcc acc φ).2 + 1 = (compileAcc acc φ).1.length := by
  induction φ generalizing acc with
  | atom _ => exact ⟨List.prefix_append _ _, by simp only [compileAcc, List.length_append,
      List.length_singleton]⟩
  | not ψ ih | all ψ ih =>
    exact ⟨(ih acc).1.trans (List.prefix_append _ _), by simp only [compileAcc, List.length_append,
      List.length_singleton]⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    exact ⟨(ih₁ acc).1.trans ((ih₂ _).1.trans (List.prefix_append _ _)), by
      simp only [compileAcc, List.length_append, List.length_singleton]⟩

private theorem compileAcc_valid (acc : List FlatNode) {m : ℕ} (φ : FOAst m) :
    (∀ i (hi : i < acc.length), FlatNode.Valid (maxListArity acc) i acc[i]) →
    ∀ i (hi : i < (compileAcc acc φ).1.length),
      FlatNode.Valid (maxListArity (compileAcc acc φ).1) i (compileAcc acc φ).1[i] := by
  have hmono {K₁ K₂ idx : ℕ} {node : FlatNode} (hK : K₁ ≤ K₂) (hv : node.Valid K₁ idx) :
      node.Valid K₂ idx := by
    cases node with
    | atom _ _ => exact hv.trans hK
    | not _ _ | or _ _ _ | all _ _ => exact ⟨hv.1.trans hK, hv.2⟩
  have happend (l : List FlatNode) (node : FlatNode)
      (hl : ∀ i (hi : i < l.length), FlatNode.Valid (maxListArity l) i l[i])
      (hnode : FlatNode.Valid node.maxArity l.length node)
      (i : ℕ) (hi : i < (l ++ [node]).length) :
      FlatNode.Valid (maxListArity (l ++ [node])) i (l ++ [node])[i] := by
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < l.length
    · rw [List.getElem_append_left hlt]
      exact hmono (by
        simp only [maxListArity, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact le_max_left _ _) (hl i hlt)
    · obtain rfl : i = l.length := by omega
      rw [List.getElem_append_right le_rfl]
      simpa only [Nat.sub_self, List.getElem_singleton] using
        hmono (le_maxListArity_of_mem
          (List.mem_append_right l (List.mem_singleton_self node))) hnode
  induction φ generalizing acc with
  | @atom m a => intro hacc; exact happend acc (.atom m a) hacc le_rfl
  | @not m ψ ih =>
    intro hacc
    have hlen₁ := (compileAcc_prefix_length acc ψ).2
    have hacc₁ := ih acc hacc
    rcases h1 : compileAcc acc ψ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁ hacc₁
    simpa only [compileAcc, h1] using
      happend l₁ (.not m idx₁) hacc₁ ⟨le_rfl, by dsimp only at hlen₁; omega⟩
  | @or m ψ₁ ψ₂ ih₁ ih₂ =>
    intro hacc
    have hlen₁ := (compileAcc_prefix_length acc ψ₁).2
    have hacc₁ := ih₁ acc hacc
    rcases h1 : compileAcc acc ψ₁ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁ hacc₁
    obtain ⟨hp₂, hlen₂⟩ := compileAcc_prefix_length l₁ ψ₂
    have hacc₂ := ih₂ l₁ hacc₁
    rcases h2 : compileAcc l₁ ψ₂ with ⟨l₂, idx₂⟩
    rw [h2] at hp₂ hlen₂ hacc₂
    dsimp only at hlen₁ hp₂ hlen₂
    have := hp₂.length_le
    simpa only [compileAcc, h1, h2] using happend l₂ (.or m idx₁ idx₂) hacc₂
      ⟨le_rfl, by omega, by omega⟩
  | @all m ψ ih =>
    intro hacc
    have hlen₁ := (compileAcc_prefix_length acc ψ).2
    have hacc₁ := ih acc hacc
    rcases h1 : compileAcc acc ψ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁ hacc₁
    simpa only [compileAcc, h1] using
      happend l₁ (.all m idx₁) hacc₁ ⟨le_rfl, by dsimp only at hlen₁; omega⟩

private theorem eval_dite_line {n N g : ℕ} {p : Program Unbounded.signature n N}
    {x : Fin n → Bool} {P : Prop} [hdec : Decidable P] (hP : P)
    (l₁ : P → Line Unbounded.signature n g) (l₂ : ¬P → Line Unbounded.signature n g) (hg : g ≤ N) :
    Unbounded.interpretation (if h : P then l₁ h else l₂ h).op
      (fun a => p.trace Unbounded.interpretation x
        (Wire.castLE hg ((if h : P then l₁ h else l₂ h).wires a))) =
    Unbounded.interpretation (l₁ hP).op
      (fun a => p.trace Unbounded.interpretation x (Wire.castLE hg ((l₁ hP).wires a))) := by
  cases hdec with | isFalse h => exact absurd hP h | isTrue _ => rfl

private theorem eval_ite_line {n N g : ℕ} {p : Program Unbounded.signature n N}
    {x : Fin n → Bool} {c : Bool} (l₁ l₂ : Line Unbounded.signature n g) (hg : g ≤ N) :
    Unbounded.interpretation (if c then l₁ else l₂).op
      (fun a => p.trace Unbounded.interpretation x
        (Wire.castLE hg ((if c then l₁ else l₂).wires a))) =
    if c then
      Unbounded.interpretation l₁.op
        (fun a => p.trace Unbounded.interpretation x (Wire.castLE hg (l₁.wires a)))
    else
      Unbounded.interpretation l₂.op
        (fun a => p.trace Unbounded.interpretation x (Wire.castLE hg (l₂.wires a))) := by
  cases c <;> rfl

private theorem eval_flatGateLineOfNode_atom {K n N g m : ℕ}
    {p : Program Unbounded.signature n N} {x : Fin n → Bool} (a : FOAtom m)
    (hv : (FlatNode.atom m a).Valid K (g / 2 ^ (K * Nat.size n))) (hg : g ≤ N)
    (hpos_lt : ∀ b t, a = .letter b t → t.evalNat n (gateCoord (Nat.size n) g) < n) :
    Unbounded.interpretation (flatGateLineOfNode K n g (.atom m a) hv).op
      (fun i => p.trace Unbounded.interpretation x
        (Wire.castLE hg ((flatGateLineOfNode K n g (.atom m a) hv).wires i))) =
      a.eval n x (gateCoord (Nat.size n) g) := by
  have hconst (b : Bool) :
      Unbounded.interpretation
        (if b then (⟨.and 0, Fin.elim0⟩ : Line Unbounded.signature n g) else ⟨.or 0, Fin.elim0⟩).op
        (fun i => p.trace Unbounded.interpretation x
          (Wire.castLE hg ((if b then (⟨.and 0, Fin.elim0⟩ : Line Unbounded.signature n g)
            else ⟨.or 0, Fin.elim0⟩).wires i))) = b := by
    cases b
    · exact decide_eq_false fun ⟨j, _⟩ => j.elim0
    · exact decide_eq_true fun j => j.elim0
  cases a with
  | letter b t =>
    have hlt := hpos_lt b t rfl
    dsimp only [flatGateLineOfNode, FOAtom.eval]
    rw [eval_dite_line hlt _ _ hg, eval_ite_line _ _ hg, dite_eq_left hlt]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Unbounded.interpretation_not, Wire.castLE,
        Program.trace_input]
      cases x ⟨t.evalNat n (gateCoord (Nat.size n) g), hlt⟩ <;> rfl
    · simp only [↓reduceIte, Unbounded.interpretation_and, Wire.castLE, Program.trace_input,
        Fin.forall_fin_one]
  | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ => exact hconst _

private theorem flatCircuit_eval_compileAcc {nodes : List FlatNode} {K : ℕ}
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    {n : ℕ} (hn : 2 ≤ n) (x : BitString n) :
    ∀ {m : ℕ} (φ : FOAst m) (acc : List FlatNode),
      (compileAcc acc φ).1 <+: nodes →
      ∀ (v : Fin m → Fin n) (g : Fin (nodes.length * 2 ^ (K * Nat.size n))),
        g.val / 2 ^ (K * Nat.size n) = (compileAcc acc φ).2 →
        (∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = (v r).val) →
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) = φ.eval n x v := by
  have htrace_append (l : List FlatNode) (node : FlatNode) (hpref : l ++ [node] <+: nodes)
      (g : Fin (nodes.length * 2 ^ (K * Nat.size n)))
      (hgid : g.val / 2 ^ (K * Nat.size n) = l.length) :
      ∃ hv : node.Valid K (g.val / 2 ^ (K * Nat.size n)),
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) =
        Unbounded.interpretation (flatGateLineOfNode K n g.val node hv).op fun a =>
          (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
            (Wire.castLE g.isLt.le ((flatGateLineOfNode K n g.val node hv).wires a)) := by
    have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mpr g.isLt
    have hget := List.IsPrefix.getElem hpref (i := l.length)
      (by simp only [List.length_append, List.length_singleton]; omega)
    have hnode : nodes[g.val / 2 ^ (K * Nat.size n)]'hlt = node := by
      simpa only [hgid, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        using hget.symm
    have hv : node.Valid K (g.val / 2 ^ (K * Nat.size n)) := hnode ▸ hvalid _ hlt
    refine ⟨hv, trace_ofLines_eq _ Unbounded.interpretation x g _ ?_⟩
    have hcongr : ∀ (nd : FlatNode) (h₁ : nd.Valid K (g.val / 2 ^ (K * Nat.size n)))
        (h₂ : node.Valid K (g.val / 2 ^ (K * Nat.size n))),
        nd = node → flatGateLineOfNode K n g.val nd h₁ = flatGateLineOfNode K n g.val node h₂ := by
      rintro _ _ _ rfl
      rfl
    exact hcongr _ _ hv hnode
  have heval_child {m : ℕ} {ψ : FOAst m} {acc' : List FlatNode}
      (ih : ∀ acc, (compileAcc acc ψ).1 <+: nodes → ∀ (v : Fin m → Fin n)
        (g : Fin (nodes.length * 2 ^ (K * Nat.size n))),
        g.val / 2 ^ (K * Nat.size n) = (compileAcc acc ψ).2 →
        (∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = (v r).val) →
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) = ψ.eval n x v)
      (hpref' : (compileAcc acc' ψ).1 <+: nodes) (v : Fin m → Fin n)
      (g : Fin (nodes.length * 2 ^ (K * Nat.size n))) (hvm : m ≤ K)
      (henv : ∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = (v r).val) {idx : ℕ}
      (hidx : (compileAcc acc' ψ).2 = idx) (hc_lt : idx < g.val / 2 ^ (K * Nat.size n)) :
      (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate ⟨idx * 2 ^ (K * Nat.size n) + g.val % 2 ^ (K * Nat.size n),
            lt_trans (childGate_lt_parent hc_lt rfl) g.isLt⟩) =
        ψ.eval n x v :=
    ih acc' hpref' v _ (by
      dsimp only
      rw [mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.add_zero, hidx]) fun r => by
      have hrK : r.val < K := lt_of_lt_of_le r.isLt hvm
      rw [gateCoord_mul_two_pow_add hrK, gateCoord_mod_two_pow hrK]
      exact henv r
  intro m φ
  induction φ with
  | @atom m a =>
    intro acc hpref v g hgid henv
    obtain ⟨hv, htr⟩ := htrace_append acc (.atom m a) hpref g hgid
    have hterm_eq (t : SimpleTerm m) :
        t.evalNat n (gateCoord (Nat.size n) g.val) =
          t.evalNat n (fun r => if h : r < m then (v ⟨r, h⟩).val else 0) := by
      cases t with
      | var i =>
        simp only [SimpleTerm.evalNat, i.isLt, ↓reduceDIte]
        exact henv i
      | zero | one | max => rfl
    rw [htr, eval_flatGateLineOfNode_atom a hv g.isLt.le (fun _ t _ => by
      rw [hterm_eq]
      cases t with
      | var i =>
        simp only [SimpleTerm.evalNat, i.isLt, ↓reduceDIte]
        exact (v i).isLt
      | zero | one | max =>
        simp only [SimpleTerm.evalNat]
        omega)]
    cases a <;> simp only [FOAst.eval, FOAtom.eval, hterm_eq]
  | @not m ψ ih =>
    intro acc hpref v g hgid henv
    have hlen₁ := (compileAcc_prefix_length acc ψ).2
    rcases h1 : compileAcc acc ψ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁
    simp only [compileAcc, h1] at hpref hgid
    have hpref₁ : (compileAcc acc ψ).1 <+: nodes :=
      h1 ▸ (List.prefix_append l₁ [.not m idx₁]).trans hpref
    obtain ⟨hv, htr⟩ := htrace_append l₁ (.not m idx₁) hpref g hgid
    rw [htr]
    simp only [flatGateLineOfNode, FOAst.eval, Unbounded.interpretation_not, Wire.castLE,
      Fin.castLE_mk]
    exact congrArg (!·) (heval_child ih hpref₁ v g hv.1 henv (by rw [h1])
      (by dsimp only at hlen₁; omega))
  | @or m ψ₁ ψ₂ ih₁ ih₂ =>
    intro acc hpref v g hgid henv
    have hlen₁ := (compileAcc_prefix_length acc ψ₁).2
    rcases h1 : compileAcc acc ψ₁ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁
    obtain ⟨hp₂, hlen₂⟩ := compileAcc_prefix_length l₁ ψ₂
    rcases h2 : compileAcc l₁ ψ₂ with ⟨l₂, idx₂⟩
    rw [h2] at hp₂ hlen₂
    simp only [compileAcc, h1, h2] at hpref hgid
    have hpref₂ : (compileAcc l₁ ψ₂).1 <+: nodes :=
      h2 ▸ (List.prefix_append l₂ [.or m idx₁ idx₂]).trans hpref
    have hpref₁ : (compileAcc acc ψ₁).1 <+: nodes := h1 ▸ hp₂.trans (by rwa [h2] at hpref₂)
    obtain ⟨hv, htr⟩ := htrace_append l₂ (.or m idx₁ idx₂) hpref g hgid
    have hle12 : l₁.length ≤ l₂.length := hp₂.length_le
    have hleft := heval_child ih₁ hpref₁ v g hv.1 henv (by rw [h1]) (by dsimp only at hlen₁; omega)
    have hright := heval_child ih₂ hpref₂ v g hv.1 henv (by rw [h2]) (by dsimp only at hlen₂; omega)
    rw [htr]
    simp only [flatGateLineOfNode, FOAst.eval, Unbounded.interpretation_or]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.or_eq_true, Fin.exists_fin_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Wire.castLE, Fin.castLE_mk,
      hleft, hright]
  | @all m ψ ih =>
    intro acc hpref v g hgid henv
    have hlen₁ := (compileAcc_prefix_length acc ψ).2
    rcases h1 : compileAcc acc ψ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁
    simp only [compileAcc, h1] at hpref hgid
    have hpref₁ : (compileAcc acc ψ).1 <+: nodes :=
      h1 ▸ (List.prefix_append l₁ [.all m idx₁]).trans hpref
    obtain ⟨hv, htr⟩ := htrace_append l₁ (.all m idx₁) hpref g hgid
    rw [htr]
    simp only [flatGateLineOfNode, FOAst.eval, Unbounded.interpretation_and, Wire.castLE,
      Fin.castLE_mk]
    congr 1
    refine propext (forall_congr' fun j => ?_)
    have hlow := allChildGate_low_lt (w := Nat.size n) (K := K) (m := m) (j := j.val) (g := g.val)
      hv.1 (lt_trans j.isLt (Nat.lt_size_self n))
    have hchild := ih acc hpref₁ (Fin.snoc v j)
      ⟨idx₁ * 2 ^ (K * Nat.size n) + (j.val * 2 ^ (m * Nat.size n) + g.val % 2 ^ (m * Nat.size n)),
        lt_trans (allChildGate_lt_parent (by dsimp only at hlen₁; omega) rfl hv.1
          (lt_trans j.isLt (Nat.lt_size_self n))) g.isLt⟩
      (by
        rw [h1]
        dsimp only
        rw [mul_add_div_right (by positivity), Nat.div_eq_of_lt hlow, Nat.add_zero])
      (fun r => by
        rw [gateCoord_allChild hv.1 (lt_trans j.isLt (Nat.lt_size_self n)) r]
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp only [Fin.lastCases_last, Fin.snoc_last]
        · simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc]
          exact henv r')
    rw [hchild]

/-! #### Linear-time DCL decider for compiled `FlatNode` circuits -/

private theorem deg_evalTerm (n_fn g_fn : TC0DCLQuery → ℕ)
    (hn : ComputableInDegree n_fn encTC0DCLQuery encNat 1 1)
    (hg : ComputableInDegree g_fn encTC0DCLQuery encNat 1 1)
    {m : ℕ} (t : SimpleTerm m) :
    ComputableInDegree (fun q => t.evalNat (n_fn q) (gateCoord (Nat.size (n_fn q)) (g_fn q)))
      encTC0DCLQuery encNat 1 1 := by
  cases t with
  | var i =>
    have hw := deg_comp11 natSizeUnary hn
    have hdiv := deg_comp11 shiftRightNat (hg.prod (deg_comp11 (deg_unaryConstMul i.val) hw))
    exact deg_comp11 modTwoPowNat (hdiv.prod hw)
  | zero => exact deg_const1 0
  | one => exact deg_const1 1
  | max => exact deg_comp11 ComputableInDegree.natPred hn

private theorem deg_evalStaticAtom (n_fn g_fn : TC0DCLQuery → ℕ)
    (hn : ComputableInDegree n_fn encTC0DCLQuery encNat 1 1)
    (hg : ComputableInDegree g_fn encTC0DCLQuery encNat 1 1)
    {m : ℕ} (a : FOAtom m) :
    ComputableInDegree (fun q => evalStaticAtom (n_fn q) (gateCoord (Nat.size (n_fn q)) (g_fn q)) a)
      encTC0DCLQuery encBool 1 1 := by
  cases a with
  | falsum | letter _ _ => exact deg_const1 false
  | eq t₁ t₂ => exact natEq_one (deg_evalTerm n_fn g_fn hn hg t₁) (deg_evalTerm n_fn g_fn hn hg t₂)
  | lt t₁ t₂ => exact natLt_one (deg_evalTerm n_fn g_fn hn hg t₁) (deg_evalTerm n_fn g_fn hn hg t₂)
  | le t₁ t₂ => exact natLe_one (deg_evalTerm n_fn g_fn hn hg t₁) (deg_evalTerm n_fn g_fn hn hg t₂)
  | bit t₁ t₂ =>
    exact deg_bin11 natTestBit (deg_evalTerm n_fn g_fn hn hg t₁) (deg_evalTerm n_fn g_fn hn hg t₂)

private def dclNodeList (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool) :
    List (FlatNode × ℕ) → TC0DCLQuery → Bool
  | [], _ => false
  | (node, idx) :: rest, q =>
    (decide (q.arg0 / 2 ^ (K * Nat.size q.inputLen) = idx) && matchNode node q) ||
    dclNodeList K matchNode rest q

private abbrev dclKindList (K : ℕ) : List (FlatNode × ℕ) → TC0DCLQuery → Bool :=
  dclNodeList K fun node q => decide (nodeKindCode q.inputLen q.arg0 node = q.arg1)

private abbrev dclEdgeList (K : ℕ) : List (FlatNode × ℕ) → TC0DCLQuery → Bool :=
  dclNodeList K fun node q => nodeEdgeMatch K q.inputLen q.arg0 q.arg1 q.arg2 node

private theorem deg_nodeKindEq (node : FlatNode) :
    ComputableInDegree
      (fun q : TC0DCLQuery => decide (nodeKindCode q.inputLen q.arg0 node = q.arg1))
      encTC0DCLQuery encBool 1 1 := by
  have hn := encTC0DCLQuery_inputLen_deg
  have ha0 := encTC0DCLQuery_arg0_deg
  have ha1 := encTC0DCLQuery_arg1_deg
  have hstatic {m : ℕ} (a : FOAtom m)
      (heq : ∀ q : TC0DCLQuery, nodeKindCode q.inputLen q.arg0 (.atom m a) =
        if evalStaticAtom q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) a then 1 else 2) :
      ComputableInDegree
        (fun q : TC0DCLQuery => decide (nodeKindCode q.inputLen q.arg0 (.atom m a) = q.arg1))
        encTC0DCLQuery encBool 1 1 :=
    (natEq_one
      (ite_one (deg_evalStaticAtom (fun q => q.inputLen) (fun q => q.arg0) hn ha0 a)
        (deg_const1 (encOut := encNat) 1) (deg_const1 (encOut := encNat) 2)) ha1
    ).of_enc_eq fun q => by rw [heq]
  cases node with
  | atom m a =>
    cases a with
    | letter b t =>
      have hlt := natLt_one (deg_evalTerm (fun q => q.inputLen) (fun q => q.arg0) hn ha0 t) hn
      have hcode : ComputableInDegree (fun q : TC0DCLQuery =>
          if decide (t.evalNat q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) < q.inputLen)
          then (if b then (1 : ℕ) else 0) else 2) encTC0DCLQuery encNat 1 1 :=
        ite_one hlt (deg_const1 (encOut := encNat) _) (deg_const1 (encOut := encNat) 2)
      exact (natEq_one hcode ha1).of_enc_eq fun q => by
        congr 1; simp only [nodeKindCode]
        by_cases hlt' : t.evalNat q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) < q.inputLen
        · simp only [hlt', decide_true, ↓reduceIte]
        · simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
    | falsum => exact hstatic .falsum fun _ => rfl
    | eq t₁ t₂ => exact hstatic (.eq t₁ t₂) fun _ => rfl
    | lt t₁ t₂ => exact hstatic (.lt t₁ t₂) fun _ => rfl
    | le t₁ t₂ => exact hstatic (.le t₁ t₂) fun _ => rfl
    | bit t₁ t₂ => exact hstatic (.bit t₁ t₂) fun _ => rfl
  | not _ _ => exact natEq_one (deg_const1 0) ha1
  | or _ _ _ => exact natEq_one (deg_const1 2) ha1
  | all _ _ => exact natEq_one (deg_const1 1) ha1

private theorem deg_nodeEdgeMatch (K : ℕ) (node : FlatNode) :
    ComputableInDegree
      (fun q : TC0DCLQuery => nodeEdgeMatch K q.inputLen q.arg0 q.arg1 q.arg2 node)
      encTC0DCLQuery encBool 1 1 := by
  have hn := encTC0DCLQuery_inputLen_deg
  have ha0 := encTC0DCLQuery_arg0_deg
  have ha1 := encTC0DCLQuery_arg1_deg
  have ha2 := encTC0DCLQuery_arg2_deg
  have hw := deg_comp11 natSizeUnary hn
  have hKw := deg_comp11 (deg_unaryConstMul K) hw
  have hmodK := deg_comp11 modTwoPowNat (ha0.prod hKw)
  have hconstShift (c : ℕ) := deg_bin11 shiftLeftNat (deg_const1 c) hKw
  cases node with
  | atom _ a =>
    cases a with
    | letter _ t =>
      have ht := deg_evalTerm (fun q => q.inputLen) (fun q => q.arg0) hn ha0 t
      exact boolAnd (boolAnd (natLt_one ht hn) (natEq_const ha1 0)) (natEq_one ha2 ht)
    | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ => exact deg_const1 false
  | not _ c =>
    have hwire := natAdd_one hn (natAdd_one (hconstShift c) hmodK)
    exact boolAnd (natEq_const ha1 0) (natEq_one ha2 hwire)
  | or _ l r =>
    have hwireL := natAdd_one hn (natAdd_one (hconstShift l) hmodK)
    have hwireR := natAdd_one hn (natAdd_one (hconstShift r) hmodK)
    exact boolOr
      (boolAnd (natEq_const ha1 0) (natEq_one ha2 hwireL))
      (boolAnd (natEq_const ha1 1) (natEq_one ha2 hwireR))
  | all m b =>
    have hmw := deg_comp11 (deg_unaryConstMul m) hw
    have hjShift := deg_comp11 shiftLeftNat (ha1.prod hmw)
    have hmodm := deg_comp11 modTwoPowNat (ha0.prod hmw)
    have hwire := natAdd_one hn (natAdd_one (hconstShift b) (natAdd_one hjShift hmodm))
    exact boolAnd (natLt_one ha1 hn) (natEq_one ha2 hwire)

private theorem deg_dclNodeList (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool)
    (hm : ∀ node, ComputableInDegree (matchNode node) encTC0DCLQuery encBool 1 1)
    (pairs : List (FlatNode × ℕ)) :
    ComputableInDegree (dclNodeList K matchNode pairs) encTC0DCLQuery encBool 1 1 := by
  have hdiv := deg_comp11 shiftRightNat
    (encTC0DCLQuery_arg0_deg.prod (deg_comp11 (deg_unaryConstMul K)
      (deg_comp11 natSizeUnary encTC0DCLQuery_inputLen_deg)))
  induction pairs with
  | nil => exact deg_const1 false
  | cons p rest ih => exact boolOr (boolAnd (natEq_const hdiv p.2) (hm p.1)) ih

private theorem dclNodeList_eq_true_iff (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool)
    (pairs : List (FlatNode × ℕ)) (q : TC0DCLQuery) :
    dclNodeList K matchNode pairs q = true ↔
      ∃ p ∈ pairs, q.arg0 / 2 ^ (K * Nat.size q.inputLen) = p.2 ∧ matchNode p.1 q = true := by
  induction pairs with
  | nil => simp only [dclNodeList, Bool.false_eq_true, List.not_mem_nil, false_and, exists_false]
  | cons p rest ih =>
    simp only [dclNodeList, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact ⟨fun
        | .inl ⟨h1, h2⟩ => ⟨p, .inl rfl, h1, h2⟩
        | .inr ⟨r, hr, h1, h2⟩ => ⟨r, .inr hr, h1, h2⟩,
      fun
        | ⟨_, .inl rfl, h1, h2⟩ => .inl ⟨h1, h2⟩
        | ⟨r, .inr hr, h1, h2⟩ => .inr ⟨r, hr, h1, h2⟩⟩

/-! #### Small-length (`n = 0, 1`) single-gate circuits and per-length DCL specifications -/

private def circuitLen0 (b0 : Bool) : Circuit Unbounded.signature 0 1 :=
  if b0 then Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  else Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0

private def circuitLen1 (b10 b11 : Bool) : Circuit Unbounded.signature 1 1 :=
  match b10, b11 with
  | false, false => Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0
  | true, true => Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  | false, true => Circuit.oneGate (σ := Unbounded.signature) (.and 1) fun _ => 0
  | true, false => Circuit.oneGate (σ := Unbounded.signature) .not fun _ => 0

private theorem eval_circuitLen0 (b0 : Bool) (x : BitString 0) :
    (circuitLen0 b0).eval Unbounded.interpretation x 0 = b0 := by
  cases b0 <;> simp [circuitLen0, Circuit.eval_oneGate]

private theorem eval_circuitLen1 (b10 b11 : Bool) (x : BitString 1) :
    (circuitLen1 b10 b11).eval Unbounded.interpretation x 0 = if x 0 then b11 else b10 := by
  cases b10 <;> cases b11 <;> cases h : x 0 <;> simp [circuitLen1, Circuit.eval_oneGate, h]

private def dclOneGate (n kindCode : ℕ) (hasEdge : Bool) (q : TC0DCLQuery) : Bool :=
  (decide (q.tag = 0) && decide (q.arg0 = n) && decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
  (decide (q.tag = 1) && decide (q.arg0 = 0) && decide (q.arg1 = kindCode) &&
    decide (q.arg2 = 0)) ||
  (hasEdge && decide (q.tag = 2) && decide (q.arg0 = 0) && decide (q.arg1 = 0) &&
    decide (q.arg2 = 0))

private theorem deg_dclOneGate (n kindCode : ℕ) (hasEdge : Bool) :
    ComputableInDegree (dclOneGate n kindCode hasEdge) encTC0DCLQuery encBool 1 1 := by
  have htag := encTC0DCLQuery_tag_deg
  have ha0 := encTC0DCLQuery_arg0_deg
  have ha1 := encTC0DCLQuery_arg1_deg
  have ha2 := encTC0DCLQuery_arg2_deg
  exact boolOr
    (boolOr
      (boolAnd (boolAnd (boolAnd (natEq_const htag 0) (natEq_const ha0 n))
        (natEq_const ha1 0)) (natEq_const ha2 0))
      (boolAnd (boolAnd (boolAnd (natEq_const htag 1) (natEq_const ha0 0))
        (natEq_const ha1 kindCode)) (natEq_const ha2 0)))
    (boolAnd (boolAnd (boolAnd (boolAnd (deg_const1 hasEdge) (natEq_const htag 2))
      (natEq_const ha0 0)) (natEq_const ha1 0)) (natEq_const ha2 0))

private theorem dcl_oneGate_iff {n : ℕ} (op : Unbounded.Op) (wires : Fin op.arity → Fin n)
    (har : op.arity ≤ 1) (hw : ∀ i, (wires i).val = 0) (tag a0 a1 a2 : ℕ) :
    let C₁ := Circuit.oneGate (σ := Unbounded.signature) op wires
    (match tag with
      | 0 => a0 = (C₁.outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < C₁.size,
          (AC0GateKind.ofOp (C₁.program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < C₁.size)
          (hj : a1 < (C₁.program.lines ⟨a0, hg⟩).op.arity),
          ((C₁.program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate n (AC0GateKind.ofOp op).toNat (decide (op.arity = 1))
      ⟨tag, n, a0, a1, a2⟩ = true := by
  intro C₁
  match tag with
  | 0 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Wire.toNat_gate, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, OfNat.zero_ne_ofNat, true_and, false_and, and_false,
      or_false]; omega
  | 1 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Nat.one_ne_zero, Nat.reduceEqDiff, and_false, false_and, false_or,
      or_false, true_and]
    constructor
    · rintro ⟨hg, hk, ha2⟩
      have ha0 : a0 = 0 := by omega
      subst ha0
      exact ⟨⟨rfl, hk.symm⟩, ha2⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨Nat.zero_lt_one, rfl, rfl⟩
  | 2 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Nat.reduceEqDiff, false_and, false_or]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp har with har0 | har1
    · constructor
      · rintro ⟨hg, hj, _⟩
        have ha0 : a0 = 0 := by omega
        subst ha0
        change a1 < op.arity at hj
        omega
      · rintro ⟨⟨⟨⟨hb, _⟩, _⟩, _⟩, _⟩
        omega
    · constructor
      · rintro ⟨hg, hj, hwire⟩
        have ha0 : a0 = 0 := by omega
        subst ha0
        change a1 < op.arity at hj
        have ha1 : a1 = 0 := by omega
        subst ha1
        exact ⟨⟨⟨⟨har1, trivial⟩, rfl⟩, rfl⟩, hwire.symm.trans (hw ⟨0, hj⟩)⟩
      · rintro ⟨⟨⟨⟨_, _⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Nat.zero_lt_one, show 0 < op.arity by omega, hw _⟩
  | tag + 3 =>
    simp only [dclOneGate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and, Nat.reduceEqDiff, or_self]

private def kindCodeLen1 (b10 b11 : Bool) : ℕ :=
  match b10, b11 with
  | false, false => 2
  | true, true | false, true => 1
  | true, false => 0

private theorem dcl_circuitLen0_iff (b0 : Bool) (tag a0 a1 a2 : ℕ) :
    (match tag with
      | 0 => a0 = ((circuitLen0 b0).outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < (circuitLen0 b0).size,
          (AC0GateKind.ofOp ((circuitLen0 b0).program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < (circuitLen0 b0).size)
          (hj : a1 < ((circuitLen0 b0).program.lines ⟨a0, hg⟩).op.arity),
          (((circuitLen0 b0).program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate 0 (if b0 then 1 else 2) false ⟨tag, 0, a0, a1, a2⟩ = true := by
  cases b0 <;> exact dcl_oneGate_iff _ _ (by decide) (fun i => i.elim0) tag a0 a1 a2

private theorem dcl_circuitLen1_iff (b10 b11 : Bool) (tag a0 a1 a2 : ℕ) :
    (match tag with
      | 0 => a0 = ((circuitLen1 b10 b11).outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < (circuitLen1 b10 b11).size,
          (AC0GateKind.ofOp ((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < (circuitLen1 b10 b11).size)
          (hj : a1 < ((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).op.arity),
          (((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11) ⟨tag, 1, a0, a1, a2⟩ = true := by
  cases b10 <;> cases b11 <;>
    exact dcl_oneGate_iff _ _ (by decide) (fun i => by first | exact i.elim0 | rfl) tag a0 a1 a2

private theorem circuitLen0_bounds (b0 : Bool) :
    (circuitLen0 b0).depth ≤ 1 ∧ (circuitLen0 b0).size ≤ 1 ∧ (circuitLen0 b0).FanInAtMost 1 := by
  cases b0 <;> refine ⟨(Circuit.depth_oneGate _ _).le, le_rfl,
    Program.fanInAtMost_iff.mpr fun k => by fin_cases k; decide⟩

private theorem circuitLen1_bounds (b10 b11 : Bool) :
    (circuitLen1 b10 b11).depth ≤ 1 ∧ (circuitLen1 b10 b11).size ≤ 1 ∧
      (circuitLen1 b10 b11).FanInAtMost 1 := by
  cases b10 <;> cases b11 <;> refine ⟨(Circuit.depth_oneGate _ _).le, le_rfl,
    Program.fanInAtMost_iff.mpr fun k => by fin_cases k; decide⟩

private theorem dcl_flatCircuit_iff (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (m tag a0 a1 a2 : ℕ) :
    let C := flatCircuit nodes K hvalid hne m
    (match tag with
      | 0 => a0 = (C.outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < C.size,
          (AC0GateKind.ofOp (C.program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < C.size)
          (hj : a1 < (C.program.lines ⟨a0, hg⟩).op.arity),
          ((C.program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    ((decide (tag = 0) &&
        decide (a0 = m + (nodes.length - 1) * 2 ^ (K * Nat.size m)) &&
        decide (a1 = 0) && decide (a2 = 0)) ||
      (decide (tag = 1) && dclKindList K nodes.zipIdx ⟨tag, m, a0, a1, a2⟩ && decide (a2 = 0)) ||
      (decide (tag = 2) && dclEdgeList K nodes.zipIdx ⟨tag, m, a0, a1, a2⟩)) = true := by
  have hlookup (P : FlatNode → Prop) :
      (∃ p ∈ nodes.zipIdx, a0 / 2 ^ (K * Nat.size m) = p.2 ∧ P p.1) ↔
      ∃ hg : a0 < nodes.length * 2 ^ (K * Nat.size m),
        P (nodes[a0 / 2 ^ (K * Nat.size m)]'((Nat.div_lt_iff_lt_mul (by positivity)).mpr hg)) := by
    constructor
    · rintro ⟨⟨node, idx⟩, hp, hdiv, hP⟩
      obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
      have hg := (Nat.div_lt_iff_lt_mul (by positivity)).mp (hdiv ▸ hidx)
      refine ⟨hg, ?_⟩
      simpa only [hdiv, hget] using hP
    · rintro ⟨hg, hP⟩
      have hid := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hg
      exact ⟨⟨nodes[a0 / 2 ^ (K * Nat.size m)], a0 / 2 ^ (K * Nat.size m)⟩,
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hid, rfl⟩), rfl, hP⟩
  simp only [flatCircuit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  match tag with
  | 0 => simp only [Wire.toNat_gate, true_and, OfNat.zero_ne_ofNat, false_and, or_false]; tauto
  | 1 =>
    simp only [Nat.one_ne_zero, false_and, true_and, Nat.reduceEqDiff, false_or, or_false,
      dclKindList, dclNodeList_eq_true_iff, decide_eq_true_eq,
      hlookup (fun node => nodeKindCode m a0 node = a1), Program.lines_ofLines, Line.mapWires_op,
      flatGateLine, flatGateLineOfNode_kind]
    tauto
  | 2 =>
    simp only [Nat.reduceEqDiff, false_and, false_or, true_and, dclEdgeList,
      dclNodeList_eq_true_iff, hlookup (fun node => nodeEdgeMatch K m a0 a1 a2 node = true)]
    refine exists_congr fun hg => ?_
    rw [Program.lines_ofLines]
    simp only [Line.mapWires, Function.comp_apply, toNat_castLE, flatGateLine]
    exact flatGateLineOfNode_edge_iff K m a0 a1 a2 _ _
  | tag + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and,
      Nat.reduceEqDiff, or_self]

/-- Forward inclusion `Complexity.LH encBits ⊆ DLOGTIMEUniformAC0`: the uniform
`FO(≤, BIT)`-to-`AC⁰` compilation step of the Barrington–Immerman–Straubing characterization
`LH = DLOGTIME-uniform AC⁰` (after [BarringtonImmermanStraubing1990] and the `FO`-to-circuit
direction of [Immerman1999, Theorems 5.22 and 5.30, Corollary 5.32]; the converse
`DLOGTIMEUniformAC0 ⊆ LH` remains open). Every ordered first-order sentence over `FO(≤, BIT)` on
binary words compiles to a `DLOGTIME`-uniform `AC⁰` circuit family, with finite lengths `n = 0, 1`
handled by 1-gate circuits. -/
theorem LH_subset_DLOGTIMEUniformAC0 :
    Complexity.LH encBits ⊆ DLOGTIMEUniformAC0 := by
  classical
  rintro (A : Language Bool) ⟨φ, hφ⟩
  let ast : FOAst 0 := FOAst.ofBoundedFormula φ
  let nodes : List FlatNode := (compileAcc [] ast).1
  let K : ℕ := maxListArity nodes
  have hres := compileAcc_prefix_length [] ast
  have hne : 0 < nodes.length := by dsimp only [nodes]; omega
  have hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i] :=
    compileAcc_valid [] ast (fun _ hi => absurd hi (Nat.not_lt_zero _))
  let b0 : Bool := decide ([] ∈ A)
  let b10 : Bool := decide ([false] ∈ A)
  let b11 : Bool := decide ([true] ∈ A)
  let C : ∀ n, Circuit Unbounded.signature n 1
    | 0 => circuitLen0 b0
    | 1 => circuitLen1 b10 b11
    | n + 2 => flatCircuit nodes K hvalid hne (n + 2)
  refine ⟨C, max 1 nodes.length, fun n => nodes.length * (2 * n + 2) ^ K + n + 2, by fun_prop,
    ?_, fun n => ?_⟩
  · let pairs := nodes.zipIdx
    let decGe2 : TC0DCLQuery → Bool := fun q =>
      (decide (q.tag = 0) &&
        decide (q.arg0 = q.inputLen + (nodes.length - 1) * 2 ^ (K * Nat.size q.inputLen)) &&
        decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
      (decide (q.tag = 1) && dclKindList K pairs q && decide (q.arg2 = 0)) ||
      (decide (q.tag = 2) && dclEdgeList K pairs q)
    let dec : TC0DCLQuery → Bool := fun q =>
      if decide (q.inputLen = 0) then dclOneGate 0 (if b0 then 1 else 2) false q
      else if decide (q.inputLen = 1) then dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11) q
      else decGe2 q
    have hdecGe2 : ComputableInDegree decGe2 encTC0DCLQuery encBool 1 1 := by
      have htag := encTC0DCLQuery_tag_deg
      have hn := encTC0DCLQuery_inputLen_deg
      have ha0 := encTC0DCLQuery_arg0_deg
      have ha1 := encTC0DCLQuery_arg1_deg
      have ha2 := encTC0DCLQuery_arg2_deg
      have hKw := deg_comp11 (deg_unaryConstMul K) (deg_comp11 natSizeUnary hn)
      have houtWire := natAdd_one hn (deg_bin11 shiftLeftNat (deg_const1 (nodes.length - 1)) hKw)
      exact boolOr
        (boolOr
          (boolAnd (boolAnd (boolAnd (natEq_const htag 0) (natEq_one ha0 houtWire))
            (natEq_const ha1 0)) (natEq_const ha2 0))
          (boolAnd (boolAnd (natEq_const htag 1) (deg_dclNodeList K _ deg_nodeKindEq pairs))
            (natEq_const ha2 0)))
        (boolAnd (natEq_const htag 2) (deg_dclNodeList K _ (deg_nodeEdgeMatch K) pairs))
    have hdec : ComputableInDegree dec encTC0DCLQuery encBool 1 1 :=
      ite_one (natEq_const encTC0DCLQuery_inputLen_deg 0)
        (deg_dclOneGate 0 (if b0 then 1 else 2) false)
        (ite_one (natEq_const encTC0DCLQuery_inputLen_deg 1)
          (deg_dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11)) hdecGe2)
    have hset : ac0DirectConnectionLanguage C = {q | dec q = true} := by
      ext ⟨tag, n, a0, a1, a2⟩
      simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
      cases n with
      | zero =>
        simp only [dec, decide_true, ↓reduceIte, C]
        exact dcl_circuitLen0_iff b0 tag a0 a1 a2
      | succ n =>
        cases n with
        | zero =>
          simp only [dec, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
            decide_true, C]
          exact dcl_circuitLen1_iff b10 b11 tag a0 a1 a2
        | succ n =>
          have hm0 : n + 2 ≠ 0 := by omega
          have hm1 : n + 2 ≠ 1 := by omega
          simp only [dec, hm0, hm1, decide_false, Bool.false_eq_true, ↓reduceIte, decGe2, C]
          exact dcl_flatCircuit_iff nodes K hvalid hne (n + 2) tag a0 a1 a2
    rw [hset]
    exact Complexity.setOf_mem_DTIME_of_computableInO hdec.inO_one fun _ => le_rfl
  · cases n with
    | zero =>
      obtain ⟨hd, hs, hf⟩ := circuitLen0_bounds b0
      refine ⟨fun x => funext fun o => ?_, hd.trans (le_max_left 1 _),
        hs.trans (Nat.le_add_left 1 _),
        Program.fanInAtMost_iff.mpr fun k =>
          (Program.fanInAtMost_iff.mp hf k).trans (Nat.le_add_left 1 _)⟩
      rw [Subsingleton.elim o 0, eval_circuitLen0, single, Bool.eq_iff_iff,
        Language.slice_eq_true_iff, List.eq_nil_of_length_eq_zero List.length_ofFn,
        decide_eq_true_eq]
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨hd, hs, hf⟩ := circuitLen1_bounds b10 b11
        refine ⟨fun x => funext fun o => ?_, hd.trans (le_max_left 1 _),
          hs.trans (Nat.le_add_left 1 _),
          Program.fanInAtMost_iff.mpr fun k =>
            (Program.fanInAtMost_iff.mp hf k).trans (Nat.le_add_left 1 _)⟩
        rw [Subsingleton.elim o 0, eval_circuitLen1, single, Bool.eq_iff_iff,
          Language.slice_eq_true_iff, List.ofFn_succ, List.ofFn_zero]
        cases x 0 <;> simp [b10, b11]
      | succ n =>
        refine ⟨fun x => funext fun o => ?_,
          (flatCircuit_depth_le nodes K hvalid hne (n + 2)).trans (le_max_right 1 _), ?_,
          Program.fanInAtMost_iff.mpr fun k =>
            (Program.fanInAtMost_iff.mp (flatCircuit_fanInAtMost nodes K hvalid hne (n + 2)) k
              ).trans (Nat.le_add_left _ _)⟩
        · rw [Subsingleton.elim o 0, single, Bool.eq_iff_iff, Language.slice_eq_true_iff]
          have hge2 : 2 ≤ (List.ofFn x).length :=
            (List.length_ofFn (f := x)).symm ▸ Nat.le_add_left 2 n
          have heval := flatCircuit_eval_compileAcc hvalid (by omega) x ast [] (List.prefix_refl _)
            Fin.elim0 ⟨(nodes.length - 1) * 2 ^ (K * Nat.size (n + 2)),
              Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩
            (by
              rw [Nat.mul_div_cancel _ (by positivity)]
              dsimp only [nodes]
              omega)
            (fun r => r.elim0)
          have hreal := FOAst.eval_ofBoundedFormula (w := List.ofFn x) hge2 φ Fin.elim0
          have hcast : ast.eval (n + 2) x Fin.elim0 =
              ast.eval (List.ofFn x).length (fun i => (List.ofFn x)[i]) Fin.elim0 := by
            have hfn : ∀ (m : ℕ) (y : BitString m) (w : List Bool) (hw : w.length = m),
                (∀ i : Fin w.length, w[i] = y (Fin.cast hw i)) →
                ast.eval m y Fin.elim0 = ast.eval w.length (fun i => w[i]) Fin.elim0 := by
              rintro m y w rfl hwi
              congr 1
              funext i
              exact (hwi i).symm
            exact hfn (n + 2) x (List.ofFn x) List.length_ofFn fun i => by
              simp only [Fin.getElem_fin, List.getElem_ofFn]
              rfl
          have hgoal : (flatCircuit nodes K hvalid hne (n + 2)).eval Unbounded.interpretation x 0 =
              true ↔ φ.Realize (Cslib.Logic.FO.Ordered.ofWord (List.ofFn x) hge2) := by
            simp only [flatCircuit, Circuit.eval, Function.comp_apply]
            rw [heval, hcast, hreal, Sentence.Realize, Formula.Realize,
              Subsingleton.elim (default : Fin 0 → _) Fin.elim0,
              Subsingleton.elim (default : Empty → _) Empty.elim]
            exact Iff.rfl
          exact hgoal.trans (hφ (List.ofFn x) hge2).symm
        · change nodes.length * 2 ^ (K * Nat.size (n + 2)) ≤
            nodes.length * (2 * (n + 2) + 2) ^ K + (n + 2) + 2
          have h2w : 2 ^ Nat.size (n + 2) ≤ 2 * (n + 2) + 2 := by
            have h := two_pow_length_encNat_le (n + 2)
            rwa [encNat_apply, Nat.size_eq_bits_len] at h
          have hpow : 2 ^ (K * Nat.size (n + 2)) ≤ (2 * (n + 2) + 2) ^ K := by
            rw [Nat.mul_comm, pow_mul]
            exact Nat.pow_le_pow_left h2w K
          exact ((Nat.mul_le_mul_left nodes.length hpow).trans (Nat.le_add_right _ _)).trans
            (Nat.le_add_right _ _)

end Cslib.Circuits.Boolean
