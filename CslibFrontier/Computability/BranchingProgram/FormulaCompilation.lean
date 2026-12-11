/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Poly
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass

/-!
# De Morgan formula compilation to branching programs, `bpQuerySize`, and `NC¹ ⊆ BPPoly`

This module connects De Morgan formulas (`Formula Boolean.signature n`) to deterministic branching
programs (`BranchingProgram`) and defines the semantic query-node size `bpQuerySize` and nonuniform
polynomial-size branching-program class `BPPoly`:

1. **Exact leaf-size-preserving compilation (`Formula.toBranchingProgram`):** polarity push-down
   compiles any De Morgan formula `F` into an equivalent deterministic branching program with
   exact query count `F.leafSize`, exact per-set query count `#(F.toBranchingProgram.queriesIn S) =
   F.leafSizeIn S`, and exact node count `F.leafSize + 2` (the two canonical sinks plus one query
   node per leaf, folklore; cf. [Jukna, Section 1.3 and Chapter 15][Jukna2012]).
2. **Semantic query complexity (`bpQuerySize`) and complexity class (`BPPoly`):**
   `bpQuerySize f` is the minimum number of query nodes (`BranchingProgram.branchCount`) of a
   deterministic branching program computing `f`, attained for every `f : BooleanFunction n` via
   `Formula.exists_computes` (`exists_bp_eval_eq_branchCount_eq`). Hence
   `bpQuerySize f ≤ formulaSize f ≤ 2 ^ formulaDepth f`, `FormulaPoly ⊆ BPPoly`, and
   `NC 1 ⊆ BPPoly` (via `FormulaPoly_eq_NC_one` from `BarringtonClass`, [Spira1971]).

## Main definitions

* `Cslib.Circuits.Formula.toBranchingProgram`: exact leaf-size-preserving compilation of a De Morgan
  formula to a deterministic branching program.
* `Cslib.BranchingPrograms.bpQuerySize`: minimum number of query nodes of a deterministic branching
  program computing a Boolean function.
* `Cslib.BranchingPrograms.BPPoly`: languages whose slices have polynomial-size deterministic
  branching programs.

## Main results

* `Cslib.Circuits.Formula.eval_toBranchingProgram`,
  `Cslib.Circuits.Formula.branchCount_toBranchingProgram`,
  `Cslib.Circuits.Formula.size_toBranchingProgram`,
  `Cslib.Circuits.Formula.card_queriesIn_toBranchingProgram`: exact evaluation, query-count, and
  size preservation of formula compilation.
* `Cslib.BranchingPrograms.exists_bp_eval_eq_branchCount_eq`: attainment of `bpQuerySize f`.
* `Cslib.BranchingPrograms.bpQuerySize_le_formulaSize`,
  `Cslib.BranchingPrograms.bpQuerySize_le_two_pow_formulaDepth`: formula-size and formula-depth
  upper bounds on `bpQuerySize`.
* `Cslib.BranchingPrograms.FormulaPoly_subset_BPPoly`,
  `Cslib.BranchingPrograms.NC_one_subset_BPPoly`: nonuniform class inclusions `FormulaPoly ⊆ BPPoly`
  and `NC¹ ⊆ BPPoly`.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Section 1.3 and
  Chapter 15][Jukna2012]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.BranchingPrograms

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Formula Finset

/-! ### Exact De Morgan formula compilation -/

section FormulaToBP

private theorem eval_cast_nodes {ι α : Type*} {a b : ℕ} (h : a = b)
    (Q : BranchingProgram.Nodes ι α a) (x : ι → α) (v : Fin a) :
    (h ▸ Q).eval x (h ▸ v) = Q.eval x v := by
  subst h
  rfl

private theorem branchCount_cast_nodes {ι α : Type*} {a b : ℕ} (h : a = b)
    (Q : BranchingProgram.Nodes ι α a) : (h ▸ Q).branchCount = Q.branchCount := by
  subst h
  rfl

private theorem card_queriesIn_cast_nodes {ι α : Type*} [DecidableEq ι] {a b : ℕ} (h : a = b)
    (S : Finset ι) (Q : BranchingProgram.Nodes ι α a) :
    #((h ▸ Q).queriesIn S) = #(Q.queriesIn S) := by
  subst h
  rfl

private theorem fin_castAdd_cast {a b c : ℕ} (v : Fin a) :
    ((Nat.add_assoc a b c).symm ▸ ((v.castAdd b).castAdd c) : Fin (a + (b + c))) =
      v.castAdd (b + c) := by
  apply Fin.ext
  have hval : ∀ {d : ℕ} (hd : a + b + c = d) (u : Fin (a + b + c)),
      (hd ▸ u : Fin d).val = u.val := by
    rintro d rfl u
    rfl
  rw [hval]
  rfl

/-- Append a De Morgan formula `F` (negated iff `pol = true`) onto an existing branching-program
table `Q`, jumping to `tFalse` on `false` and `tTrue` on `true`, adding exactly `F.leafSize` query
nodes. -/
private def compileFormulaAux {n : ℕ} :
    Formula Boolean.signature n → Bool →
      {k : ℕ} → (Q : BranchingProgram.Nodes (Fin n) Bool k) → (tFalse tTrue : Fin k) →
      (m : ℕ) × BranchingProgram.Nodes (Fin n) Bool (k + m) × Fin (k + m)
  | .input i, pol, _, Q, tFalse, tTrue =>
    ⟨1, Q.node (.branch i fun a => if a ^^ pol then tTrue else tFalse), Fin.last _⟩
  | .gate op args, pol, _, Q, tFalse, tTrue =>
    match op, args with
    | Boolean.Op.const b, _ => ⟨0, Q, if b ^^ pol then tTrue else tFalse⟩
    | Boolean.Op.not, args => compileFormulaAux (args 0) (!pol) Q tFalse tTrue
    | Boolean.Op.and, args =>
      let ⟨m₁, Q₁, e₁⟩ := compileFormulaAux (args 1) pol Q tFalse tTrue
      let ⟨m₀, Q₀, e₀⟩ :=
        if pol then compileFormulaAux (args 0) true Q₁ e₁ (tTrue.castAdd m₁)
        else compileFormulaAux (args 0) false Q₁ (tFalse.castAdd m₁) e₁
      ⟨m₁ + m₀, (Nat.add_assoc _ m₁ m₀).symm ▸ Q₀, (Nat.add_assoc _ m₁ m₀).symm ▸ e₀⟩
    | Boolean.Op.or, args =>
      let ⟨m₁, Q₁, e₁⟩ := compileFormulaAux (args 1) pol Q tFalse tTrue
      let ⟨m₀, Q₀, e₀⟩ :=
        if pol then compileFormulaAux (args 0) true Q₁ (tFalse.castAdd m₁) e₁
        else compileFormulaAux (args 0) false Q₁ e₁ (tTrue.castAdd m₁)
      ⟨m₁ + m₀, (Nat.add_assoc _ m₁ m₀).symm ▸ Q₀, (Nat.add_assoc _ m₁ m₀).symm ▸ e₀⟩

/-- Shared specification combiner for short-circuiting binary gates (`.and`/`.or`, both polarities)
in `compileFormulaAux_spec`. -/
private theorem compileBin_spec {n k : ℕ}
    {F F₀ F₁ : Formula Boolean.signature n} {pol : Bool}
    {Q : BranchingProgram.Nodes (Fin n) Bool k} {tFalse tTrue : Fin k}
    (hleaf : F.leafSize = F₀.leafSize + F₁.leafSize)
    (hleafIn : ∀ S, F.leafSizeIn S = F₀.leafSizeIn S + F₁.leafSizeIn S)
    {r₁ : (m : ℕ) × BranchingProgram.Nodes (Fin n) Bool (k + m) × Fin (k + m)}
    (h1 : r₁.1 = F₁.leafSize ∧
      r₁.2.1.branchCount = Q.branchCount + F₁.leafSize ∧
      (∀ S : Finset (Fin n), #(r₁.2.1.queriesIn S) = #(Q.queriesIn S) + F₁.leafSizeIn S) ∧
      (∀ x (u : Fin k), r₁.2.1.eval x (u.castAdd r₁.1) = Q.eval x u) ∧
      (∀ x, r₁.2.1.eval x r₁.2.2 =
        if F₁.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse))
    {tF₀ tT₀ : Fin (k + r₁.1)}
    {r₀ : (m : ℕ) × BranchingProgram.Nodes (Fin n) Bool (k + r₁.1 + m) × Fin (k + r₁.1 + m)}
    (h0 : r₀.1 = F₀.leafSize ∧
      r₀.2.1.branchCount = r₁.2.1.branchCount + F₀.leafSize ∧
      (∀ S : Finset (Fin n),
        #(r₀.2.1.queriesIn S) = #(r₁.2.1.queriesIn S) + F₀.leafSizeIn S) ∧
      (∀ x (u : Fin (k + r₁.1)), r₀.2.1.eval x (u.castAdd r₀.1) = r₁.2.1.eval x u) ∧
      (∀ x, r₀.2.1.eval x r₀.2.2 =
        if F₀.eval Boolean.interpretation x ^^ pol then r₁.2.1.eval x tT₀
        else r₁.2.1.eval x tF₀))
    (heval : ∀ x,
      (if F₀.eval Boolean.interpretation x ^^ pol then r₁.2.1.eval x tT₀
        else r₁.2.1.eval x tF₀) =
      if F.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse) :
    let r : (m : ℕ) × BranchingProgram.Nodes (Fin n) Bool (k + m) × Fin (k + m) :=
      ⟨r₁.1 + r₀.1, (Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1,
        (Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.2⟩
    r.1 = F.leafSize ∧
    r.2.1.branchCount = Q.branchCount + F.leafSize ∧
    (∀ S : Finset (Fin n), #(r.2.1.queriesIn S) = #(Q.queriesIn S) + F.leafSizeIn S) ∧
    (∀ x (u : Fin k), r.2.1.eval x (u.castAdd r.1) = Q.eval x u) ∧
    (∀ x, r.2.1.eval x r.2.2 =
      if F.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change r₁.1 + r₀.1 = F.leafSize
    omega
  · change ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1).branchCount = Q.branchCount + F.leafSize
    rw [branchCount_cast_nodes, h0.2.1, h1.2.1, hleaf]
    omega
  · intro S
    change #(((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1).queriesIn S) =
      #(Q.queriesIn S) + F.leafSizeIn S
    rw [card_queriesIn_cast_nodes, h0.2.2.1, h1.2.2.1, hleafIn]
    omega
  · intro x u
    change ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1).eval x (u.castAdd (r₁.1 + r₀.1)) = Q.eval x u
    rw [← fin_castAdd_cast (b := r₁.1) (c := r₀.1) u, eval_cast_nodes, h0.2.2.2.1, h1.2.2.2.1]
  · intro x
    change ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1).eval x
      ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.2) = _
    rw [eval_cast_nodes, h0.2.2.2.2, heval]

private theorem compileFormulaAux_spec {n : ℕ} (F : Formula Boolean.signature n) :
    ∀ (pol : Bool) {k : ℕ} (Q : BranchingProgram.Nodes (Fin n) Bool k) (tFalse tTrue : Fin k),
      let r := compileFormulaAux F pol Q tFalse tTrue
      r.1 = F.leafSize ∧
      r.2.1.branchCount = Q.branchCount + F.leafSize ∧
      (∀ S : Finset (Fin n), #(r.2.1.queriesIn S) = #(Q.queriesIn S) + F.leafSizeIn S) ∧
      (∀ x (u : Fin k), r.2.1.eval x (u.castAdd r.1) = Q.eval x u) ∧
      (∀ x, r.2.1.eval x r.2.2 =
        if F.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse) := by
  induction F with
  | input i =>
    intro pol k Q tFalse tTrue
    refine ⟨rfl, by simp [compileFormulaAux, BranchingProgram.Nodes.branchCount],
      fun S => by simp only [compileFormulaAux, BranchingProgram.Nodes.card_queriesIn_node_branch,
        leafSizeIn],
      fun x u => BranchingProgram.Nodes.eval_node_castSucc Q _ x u, fun x => ?_⟩
    simp only [compileFormulaAux, BranchingProgram.Nodes.eval_node_last_branch, eval_input]
    by_cases hcond : (x i ^^ pol) = true <;> simp [hcond]
  | gate op args ih =>
    intro pol k Q tFalse tTrue
    cases op with
    | const b =>
      refine ⟨by simp [compileFormulaAux, leafSize], by simp [compileFormulaAux, leafSize],
        fun S => by simp [compileFormulaAux, leafSizeIn], fun _ _ => rfl, fun x => ?_⟩
      change Q.eval x (if b ^^ pol then tTrue else tFalse) =
        if b ^^ pol then Q.eval x tTrue else Q.eval x tFalse
      by_cases hcond : (b ^^ pol) = true <;> simp [hcond]
    | not =>
      have h0 := ih 0 (!pol) Q tFalse tTrue
      have hgate : Formula.gate Boolean.Op.not args = (args 0).not := gate_not_eq args
      refine ⟨by simpa [compileFormulaAux, hgate, leafSize_not] using h0.1,
        by simpa [compileFormulaAux, hgate, leafSize_not] using h0.2.1,
        fun S => by simpa [compileFormulaAux, hgate, leafSizeIn_not] using h0.2.2.1 S,
        h0.2.2.2.1, fun x => ?_⟩
      rw [hgate, eval_not]
      have hxor : (!(args 0).eval Boolean.interpretation x ^^ pol) =
          ((args 0).eval Boolean.interpretation x ^^ !pol) := by
        cases (args 0).eval Boolean.interpretation x <;> cases pol <;> rfl
      rw [hxor]
      exact h0.2.2.2.2 x
    | and | or =>
      have h1 := ih 1 pol Q tFalse tTrue
      set r₁ := compileFormulaAux (args 1) pol Q tFalse tTrue
      have hgate :
          (Formula.gate Boolean.Op.and args = (args 0).and (args 1)) ∧
          (Formula.gate Boolean.Op.or args = (args 0).or (args 1)) :=
        ⟨gate_and_eq args, gate_or_eq args⟩
      cases pol <;>
        exact compileBin_spec (by simp [hgate.1, hgate.2, leafSize_and, leafSize_or])
          (fun S => by simp [hgate.1, hgate.2, leafSizeIn_and, leafSizeIn_or])
          h1 (ih 0 _ r₁.2.1 _ _) fun x => by
            simp only [hgate.1, hgate.2, eval_and, eval_or]
            cases (args 0).eval Boolean.interpretation x <;>
              first | simpa using h1.2.2.2.1 x _ | simpa using h1.2.2.2.2 x

/-- Compile any De Morgan formula `F` into an equivalent deterministic branching program with
exact query count `F.leafSize` and exact size `F.leafSize + 2`. -/
def _root_.Cslib.Circuits.Formula.toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) : BranchingProgram (Fin n) Bool :=
  let ⟨_, nodes, entry⟩ := compileFormulaAux F false (BranchingProgram.Nodes.twoSink (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)
  { nodes := nodes, start := entry }

@[simp] theorem _root_.Cslib.Circuits.Formula.eval_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) (x : BitString n) :
    F.toBranchingProgram.eval x = F.eval Boolean.interpretation x := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.twoSink (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).2.2.2.2 x
  dsimp only [Formula.toBranchingProgram, BranchingProgram.eval]
  rw [h, BranchingProgram.Nodes.eval_twoSink_sinkIdx, BranchingProgram.Nodes.eval_twoSink_sinkIdx]
  cases F.eval Boolean.interpretation x <;> rfl

@[simp] theorem _root_.Cslib.Circuits.Formula.branchCount_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) :
    F.toBranchingProgram.branchCount = F.leafSize := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.twoSink (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).2.1
  simpa [Formula.toBranchingProgram, BranchingProgram.branchCount] using h

@[simp] theorem _root_.Cslib.Circuits.Formula.size_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) :
    F.toBranchingProgram.size = F.leafSize + 2 := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.twoSink (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).1
  change 2 + _ = F.leafSize + 2
  omega

@[simp] theorem _root_.Cslib.Circuits.Formula.card_queriesIn_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) (S : Finset (Fin n)) :
    #(F.toBranchingProgram.queriesIn S) = F.leafSizeIn S := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.twoSink (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).2.2.1 S
  simpa [Formula.toBranchingProgram, BranchingProgram.queriesIn] using h

end FormulaToBP

/-! ### Semantic `bpQuerySize`, `BPPoly`, and `NC¹` bridge -/

section SemanticComplexity

variable {n : ℕ}

/-- Minimum number of query nodes in a deterministic branching program computing `f`. -/
noncomputable def bpQuerySize (f : BooleanFunction n) : ℕ :=
  sInf {q | ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = q}

theorem bpQuerySize_le {f : BooleanFunction n} {P : BranchingProgram (Fin n) Bool}
    (hP : P.eval = f) : bpQuerySize f ≤ P.branchCount :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem exists_bp_eval_eq_branchCount_eq (f : BooleanFunction n) :
    ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = bpQuerySize f := by
  obtain ⟨F, hF⟩ := Formula.exists_computes f
  refine Nat.sInf_mem
    (s := {q | ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = q})
    ⟨F.leafSize, F.toBranchingProgram, ?_, F.branchCount_toBranchingProgram⟩
  funext x
  rw [F.eval_toBranchingProgram, hF x]

@[simp] theorem bpQuerySize_const (b : Bool) : bpQuerySize (fun _ : BitString n => b) = 0 :=
  Nat.le_zero.1 (bpQuerySize_le (P := BranchingProgram.const (Fin n) Bool b) (funext fun _ => rfl))

theorem bpQuerySize_le_formulaSize (f : BooleanFunction n) : bpQuerySize f ≤ formulaSize f := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  calc bpQuerySize f ≤ F.toBranchingProgram.branchCount :=
        bpQuerySize_le (funext fun x => by rw [F.eval_toBranchingProgram, hF x])
    _ = F.leafSize := F.branchCount_toBranchingProgram
    _ = formulaSize f := hL

theorem bpQuerySize_le_two_pow_formulaDepth (f : BooleanFunction n) :
    bpQuerySize f ≤ 2 ^ formulaDepth f :=
  (bpQuerySize_le_formulaSize f).trans (formulaSize_le_two_pow_formulaDepth f)

/-- Languages whose slices have polynomial-size deterministic branching programs. -/
@[expose] def BPPoly : Set (Language Bool) :=
  {L | PolynomiallyBounded fun n => bpQuerySize (L.slice n)}

theorem FormulaPoly_subset_BPPoly : FormulaPoly ⊆ BPPoly :=
  fun _ hL => hL.mono_of_le fun _ => bpQuerySize_le_formulaSize _

/-- **`NC¹ ⊆ BPPoly`**: every language in `NC¹` has polynomial-size deterministic branching
programs (via `FormulaPoly = NC 1` and exact formula compilation). -/
theorem NC_one_subset_BPPoly : NC 1 ⊆ BPPoly := by
  rw [← FormulaPoly_eq_NC_one]
  exact FormulaPoly_subset_BPPoly

end SemanticComplexity

end Cslib.BranchingPrograms
