/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.Formula
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Division-free Brent formula balancing

Every arithmetic formula `F : Formula (arithSignature C) n` over a commutative semiring can be
rebalanced without division to depth `4 * ⌊log₂ (F.size + 1)⌋ + 1` and quadratic size
(`F.brentBalance.leafCount ≤ F.leafCount ^ 2`,
`F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2`) while computing the exact same value under any
zero-preserving interpretation (`Formula.eval_brentBalance`, `Formula.depth_brentBalance_le`,
`Formula.leafCount_brentBalance_le`, `Formula.size_brentBalance_le`), and in particular the exact
same formal polynomial in `MvPolynomial (Fin n) K` (`Formula.eval_brentBalance_mvPolynomial`).

Following Brent [Brent1974] (§5 Theorem 2, p. 205) in the division-free centroid form sketched in
[OpenAI2026ValiantHierarchy] (`build/path.tex`, proof of Theorem `thm:full-flat-graph`,
lines 235–245), `Formula.leafCount` counts both input leaves and nullary constant gates
(`1 ≤ F.leafCount ≤ F.size + 1`). Whenever `F.leafCount ≥ 2`, walking down the heavier child at
binary gates locates a proper subformula `g` with
`F.leafCount < 3 * g.leafCount ≤ 2 * F.leafCount`. Decomposing the context around that occurrence
writes `F ≡ a * g + b` (or `g + b` when no multiplication gate lies on the path from `g` to the
root), where `a` multiplies the siblings at multiplication gates along the path and `b` substitutes
`0` for the chosen occurrence with local zero simplification at its parent. Each of `g`, `b`, and
`a` has at most `⌊2 * F.leafCount / 3⌋` leaves, so two recursive stages halve `leafCount` while
adding at most `4` to the depth; meanwhile `a.leafCount + g.leafCount ≤ F.leafCount` and
`b.leafCount + g.leafCount ≤ F.leafCount` together with `F.leafCount < 3 * g.leafCount` keep the
tree leaf count at most `F.leafCount ^ 2`. Unlike Brent's shared-subexpression DAG work bound
(`4 log₂ n + 2(n - 1)/p` over a commutative ring in [Brent1974] §5 Theorem 2, which reuses
subformulas in a circuit to keep total operations linear), this purely tree-structured
division-free formula construction incurs at most quadratic formula-size blowup and preserves
syntactic multilinearity (`Formula.IsSyntacticallyMultilinear.brentBalance`) as a direct corollary
of the centroid decomposition.

## Main definitions

* `Cslib.Circuits.Formula.brentBalance`: division-free recursive centroid balancing of an
  arithmetic formula.

## Main results

* `Cslib.Circuits.Formula.eval_brentBalance`,
  `Cslib.Circuits.Formula.eval_brentBalance_mvPolynomial`: `brentBalance` preserves evaluation in
  every commutative semiring and preserves the computed formal polynomial.
* `Cslib.Circuits.Formula.depth_brentBalance_le_of_leafCount`,
  `Cslib.Circuits.Formula.depth_brentBalance_le`: the balanced formula has depth at most
  `4 * Nat.log 2 F.leafCount + 1 ≤ 4 * Nat.log 2 (F.size + 1) + 1`.
* `Cslib.Circuits.Formula.leafCount_brentBalance_le`,
  `Cslib.Circuits.Formula.size_brentBalance_le`: quadratic leaf-count and formula-size upper bounds
  `F.brentBalance.leafCount ≤ F.leafCount ^ 2` and
  `F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2`.
* `Cslib.Circuits.Formula.varSupport_brentBalance_subset`: `brentBalance` does not introduce new
  input variables.
* `Cslib.Circuits.Formula.IsSyntacticallyMultilinear.brentBalance`: `brentBalance` preserves
  syntactic multilinearity (original direct corollary of the division-free centroid construction).

## References

* [R. P. Brent, *The parallel evaluation of general arithmetic expressions*][Brent1974]
  (§5 Theorem 2, p. 205; tree-structured quadratic formula size here vs. Brent's shared-DAG linear
  operation bound)
* [OpenAI, *Paths, Trees, and Grids Separate Valiant's Hierarchy*][OpenAI2026ValiantHierarchy]
  (unrefereed preprint; `build/path.tex`, proof of Theorem `thm:full-flat-graph`, lines 235–245)
-/

public section

namespace Cslib.Circuits.Formula

universe v u

variable {C : Type v} {R : Type u} {n : ℕ}

private theorem leafCount_add_gate (args : Fin 2 → Formula (arithSignature C) n) :
    (Formula.gate (σ := arithSignature C) .add args).leafCount =
      (args 0).leafCount + (args 1).leafCount := by
  simp only [leafCount_gate, arithSignature, ArithOp.arity, OfNat.ofNat_ne_zero, ↓reduceIte,
    Fin.sum_univ_two]

private theorem leafCount_mul_gate (args : Fin 2 → Formula (arithSignature C) n) :
    (Formula.gate (σ := arithSignature C) .mul args).leafCount =
      (args 0).leafCount + (args 1).leafCount := by
  simp only [leafCount_gate, arithSignature, ArithOp.arity, OfNat.ofNat_ne_zero, ↓reduceIte,
    Fin.sum_univ_two]

private theorem leafCount_const_gate (c : C) (args : Fin 0 → Formula (arithSignature C) n) :
    (Formula.gate (σ := arithSignature C) (.const c) args).leafCount = 1 :=
  rfl

private theorem leafCount_mkAdd (F G : Formula (arithSignature C) n) :
    (mkAdd F G).leafCount = F.leafCount + G.leafCount :=
  leafCount_add_gate _

private theorem leafCount_mkMul (F G : Formula (arithSignature C) n) :
    (mkMul F G).leafCount = F.leafCount + G.leafCount :=
  leafCount_mul_gate _

private theorem leafCount_mkZero [Zero C] :
    (mkZero : Formula (arithSignature C) n).leafCount = 1 :=
  rfl

/-- A formula with at most one leaf is an input or a constant, so its depth is at most `1`. -/
private theorem depth_le_one_of_leafCount_le_one {F : Formula (arithSignature C) n}
    (hF : F.leafCount ≤ 1) : F.depth ≤ 1 := by
  cases F with
  | input _ => simp only [depth_input, Nat.zero_le]
  | gate op args =>
    cases op with
    | const _ =>
      simp only [depth_gate, Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero']
      omega
    | add =>
      have h0 := (args 0).one_le_leafCount
      have h1 := (args 1).one_le_leafCount
      rw [leafCount_add_gate] at hF
      omega
    | mul =>
      have h0 := (args 0).one_le_leafCount
      have h1 := (args 1).one_le_leafCount
      rw [leafCount_mul_gate] at hF
      omega

private theorem depth_mkAdd (F G : Formula (arithSignature C) n) :
    (mkAdd F G).depth = max F.depth G.depth + 1 := by
  rw [← depthWith_one, mkAdd, depthWith_gate₂, depthWith_one, depthWith_one]
  rfl

private theorem depth_mkMul (F G : Formula (arithSignature C) n) :
    (mkMul F G).depth = max F.depth G.depth + 1 := by
  rw [← depthWith_one, mkMul, depthWith_gate₂, depthWith_one, depthWith_one]
  rfl

private theorem eval_mkAdd [Add R] [Mul R] (constant : C → R)
    (F G : Formula (arithSignature C) n) (x : Fin n → R) :
    (mkAdd F G).eval (arithInterpretationWith C constant) x =
      F.eval (arithInterpretationWith C constant) x +
        G.eval (arithInterpretationWith C constant) x := by
  rw [mkAdd, eval_gate₂]
  rfl

private theorem eval_mkMul [Add R] [Mul R] (constant : C → R)
    (F G : Formula (arithSignature C) n) (x : Fin n → R) :
    (mkMul F G).eval (arithInterpretationWith C constant) x =
      F.eval (arithInterpretationWith C constant) x *
        G.eval (arithInterpretationWith C constant) x := by
  rw [mkMul, eval_gate₂]
  rfl

private theorem eval_mkZero [Zero C] [Add R] [Mul R] (constant : C → R)
    (x : Fin n → R) :
    (mkZero : Formula (arithSignature C) n).eval (arithInterpretationWith C constant) x =
      constant 0 :=
  rfl

/-- Result of decomposing a formula `F` around a `1/3`–`2/3` leaf centroid `sub`: semantically
`F ≡ mulFactor * sub + rem` (or `sub + rem` when `mulFactor = none`). -/
private structure CentroidSplit (C : Type v) (n : ℕ) where
  sub : Formula (arithSignature C) n
  mulFactor : Option (Formula (arithSignature C) n)
  rem : Formula (arithSignature C) n

/-- Walk down the heavier child until finding a subformula `sub` with `3 * sub.leafCount ≤ 2 * L`,
accumulating sibling factors at `.mul` gates into `mulFactor` and zero-specialized siblings into
`rem`. -/
private def splitCentroid [Zero C] (L : ℕ) :
    Formula (arithSignature C) n → CentroidSplit C n
  | .input i => ⟨.input i, none, mkZero⟩
  | .gate (.const c) args => ⟨.gate (.const c) args, none, mkZero⟩
  | .gate .add args =>
    let F₀ := args 0
    let F₁ := args 1
    if F₁.leafCount ≤ F₀.leafCount then
      if 3 * F₀.leafCount ≤ 2 * L then
        ⟨F₀, none, F₁⟩
      else
        let s := splitCentroid L F₀
        ⟨s.sub, s.mulFactor, mkAdd s.rem F₁⟩
    else
      if 3 * F₁.leafCount ≤ 2 * L then
        ⟨F₁, none, F₀⟩
      else
        let s := splitCentroid L F₁
        ⟨s.sub, s.mulFactor, mkAdd F₀ s.rem⟩
  | .gate .mul args =>
    let F₀ := args 0
    let F₁ := args 1
    if F₁.leafCount ≤ F₀.leafCount then
      if 3 * F₀.leafCount ≤ 2 * L then
        ⟨F₀, some F₁, mkZero⟩
      else
        let s := splitCentroid L F₀
        let mf := match s.mulFactor with
          | none => F₁
          | some a => mkMul a F₁
        ⟨s.sub, some mf, mkMul s.rem F₁⟩
    else
      if 3 * F₁.leafCount ≤ 2 * L then
        ⟨F₁, some F₀, mkZero⟩
      else
        let s := splitCentroid L F₁
        let mf := match s.mulFactor with
          | none => F₀
          | some a => mkMul F₀ a
        ⟨s.sub, some mf, mkMul F₀ s.rem⟩

/-- Size invariants of `splitCentroid`: `sub` lies strictly above `L / 3` and at most `2 * L / 3`,
while `rem` and any `mulFactor` have leaf count bounded by `F.leafCount - sub.leafCount`. -/
private abbrev SplitBounds (L : ℕ) (s : CentroidSplit C n) (m : ℕ) : Prop :=
  L < 3 * s.sub.leafCount ∧
    3 * s.sub.leafCount ≤ 2 * L ∧
    s.sub.leafCount ≤ m ∧
    s.rem.leafCount + s.sub.leafCount ≤ m ∧
    ∀ a, s.mulFactor = some a → a.leafCount + s.sub.leafCount ≤ m

private theorem splitCentroid_bounds [Zero C] {L : ℕ} {F : Formula (arithSignature C) n}
    (hL : 2 ≤ L) (hgt : 2 * L < 3 * F.leafCount) :
    SplitBounds L (splitCentroid L F) F.leafCount := by
  induction F with
  | input _ =>
    rw [leafCount_input] at hgt
    omega
  | gate op args ih =>
    cases op with
    | const c =>
      rw [leafCount_const_gate] at hgt
      omega
    | add =>
      rw [leafCount_add_gate] at hgt ⊢
      have h0pos := (args 0).one_le_leafCount
      have h1pos := (args 1).one_le_leafCount
      have hrec {A B rem : Formula (arithSignature C) n}
          (hsum : A.leafCount + B.leafCount = (args 0).leafCount + (args 1).leafCount)
          (hA : SplitBounds L (splitCentroid L A) A.leafCount)
          (hrem : rem.leafCount = (splitCentroid L A).rem.leafCount + B.leafCount) :
          SplitBounds L ⟨(splitCentroid L A).sub, (splitCentroid L A).mulFactor, rem⟩
            ((args 0).leafCount + (args 1).leafCount) := by
        obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := hA
        dsimp only [SplitBounds]
        exact ⟨hA1, hA2, by omega, by omega, fun a ha => by
          have := hA5 a ha
          omega⟩
      dsimp only [splitCentroid, SplitBounds]
      split_ifs with hcmp hstop hstop' <;> dsimp only
      · exact ⟨by omega, hstop, by omega, by omega, fun _ h => by cases h⟩
      · exact hrec rfl (ih 0 (by omega)) (leafCount_mkAdd _ _)
      · exact ⟨by omega, hstop', by omega, by omega, fun _ h => by cases h⟩
      · exact hrec (Nat.add_comm _ _) (ih 1 (by omega))
          ((leafCount_mkAdd _ _).trans (Nat.add_comm _ _))
    | mul =>
      rw [leafCount_mul_gate] at hgt ⊢
      have h0pos := (args 0).one_le_leafCount
      have h1pos := (args 1).one_le_leafCount
      have hrec {A B rem mf : Formula (arithSignature C) n}
          (hsum : A.leafCount + B.leafCount = (args 0).leafCount + (args 1).leafCount)
          (hA : SplitBounds L (splitCentroid L A) A.leafCount)
          (hrem : rem.leafCount = (splitCentroid L A).rem.leafCount + B.leafCount)
          (hmf : match (splitCentroid L A).mulFactor with
            | none => mf.leafCount ≤ B.leafCount
            | some a₀ => mf.leafCount ≤ a₀.leafCount + B.leafCount) :
          SplitBounds L ⟨(splitCentroid L A).sub, some mf, rem⟩
            ((args 0).leafCount + (args 1).leafCount) := by
        obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := hA
        dsimp only [SplitBounds]
        refine ⟨hA1, hA2, by omega, by omega, fun a ha => ?_⟩
        cases ha
        cases hm : (splitCentroid L A).mulFactor with
        | none =>
          rw [hm] at hmf
          omega
        | some a₀ =>
          rw [hm] at hmf
          have := hA5 a₀ hm
          omega
      dsimp only [splitCentroid, SplitBounds]
      split_ifs with hcmp hstop hstop' <;> dsimp only
      · refine ⟨by omega, hstop, by omega, ?_, fun a ha => ?_⟩
        · rw [leafCount_mkZero]
          omega
        · cases ha
          omega
      · refine hrec rfl (ih 0 (by omega)) (leafCount_mkMul _ _) ?_
        cases (splitCentroid L (args 0)).mulFactor with
        | none => exact le_rfl
        | some a₀ => exact (leafCount_mkMul a₀ (args 1)).le
      · refine ⟨by omega, hstop', by omega, ?_, fun a ha => ?_⟩
        · rw [leafCount_mkZero]
          omega
        · cases ha
          omega
      · refine hrec (Nat.add_comm _ _) (ih 1 (by omega))
          ((leafCount_mkMul _ _).trans (Nat.add_comm _ _)) ?_
        cases (splitCentroid L (args 1)).mulFactor with
        | none => exact le_rfl
        | some a₀ => exact ((leafCount_mkMul (args 0) a₀).trans (Nat.add_comm _ _)).le

/-- Algebraic correctness of `splitCentroid` in any commutative semiring. -/
private theorem eval_splitCentroid [Zero C] [CommSemiring R] (constant : C → R)
    (hzero : constant 0 = 0) {L : ℕ} {F : Formula (arithSignature C) n}
    (hL : 2 ≤ L) (hgt : 2 * L < 3 * F.leafCount) (x : Fin n → R) :
    (match (splitCentroid L F).mulFactor with
      | none => (splitCentroid L F).sub.eval (arithInterpretationWith C constant) x
      | some a =>
          a.eval (arithInterpretationWith C constant) x *
            (splitCentroid L F).sub.eval (arithInterpretationWith C constant) x) +
        (splitCentroid L F).rem.eval (arithInterpretationWith C constant) x =
      F.eval (arithInterpretationWith C constant) x := by
  induction F with
  | input _ =>
    rw [leafCount_input] at hgt
    omega
  | gate op args ih =>
    cases op with
    | const c =>
      rw [leafCount_const_gate] at hgt
      omega
    | add =>
      rw [leafCount_add_gate] at hgt
      dsimp only [splitCentroid]
      split_ifs with hcmp hstop hstop' <;> dsimp only
      · simp only [eval_gate, arithInterpretationWith_add]
      · have ih0 := ih 0 (by omega)
        rw [eval_mkAdd, ← add_assoc, ih0]
        simp only [eval_gate, arithInterpretationWith_add]
      · simp only [eval_gate, arithInterpretationWith_add]
        exact add_comm _ _
      · have ih1 := ih 1 (by omega)
        rw [eval_mkAdd, add_left_comm, ih1]
        simp only [eval_gate, arithInterpretationWith_add]
    | mul =>
      rw [leafCount_mul_gate] at hgt
      dsimp only [splitCentroid]
      split_ifs with hcmp hstop hstop' <;> dsimp only
      · rw [eval_mkZero, hzero, add_zero]
        simp only [eval_gate, arithInterpretationWith_mul]
        exact mul_comm _ _
      · have ih0 := ih 0 (by omega)
        rw [eval_mkMul]
        simp only [eval_gate, arithInterpretationWith_mul, ← ih0]
        cases (splitCentroid L (args 0)).mulFactor with
        | none => ring
        | some a₀ =>
          rw [eval_mkMul]
          ring
      · rw [eval_mkZero, hzero, add_zero]
        simp only [eval_gate, arithInterpretationWith_mul]
      · have ih1 := ih 1 (by omega)
        rw [eval_mkMul]
        simp only [eval_gate, arithInterpretationWith_mul, ← ih1]
        cases (splitCentroid L (args 1)).mulFactor with
        | none => ring
        | some a₀ =>
          rw [eval_mkMul]
          ring

/-- Every piece produced by `splitCentroid F.leafCount F` on a formula with at least two leaves
has at most `⌊2 * F.leafCount / 3⌋` leaves. -/
private theorem splitCentroid_self_pieces [Zero C] {F : Formula (arithSignature C) n}
    (hF : ¬ F.leafCount ≤ 1) :
    3 * (splitCentroid F.leafCount F).sub.leafCount ≤ 2 * F.leafCount ∧
      3 * (splitCentroid F.leafCount F).rem.leafCount ≤ 2 * F.leafCount ∧
      (∀ a, (splitCentroid F.leafCount F).mulFactor = some a →
        3 * a.leafCount ≤ 2 * F.leafCount) := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    splitCentroid_bounds (L := F.leafCount) (F := F) (by omega) (by omega)
  refine ⟨h2, by omega, fun a ha => ?_⟩
  have := h5 a ha
  omega

/-- Division-free recursive centroid balancing of an arithmetic formula ([Brent1974], §5 Theorem 2,
p. 205; [OpenAI2026ValiantHierarchy], `build/path.tex`, proof of Theorem `thm:full-flat-graph`,
lines 235–245). -/
def brentBalance [Zero C] (F : Formula (arithSignature C) n) : Formula (arithSignature C) n :=
  if hF : F.leafCount ≤ 1 then
    F
  else
    have hpieces := splitCentroid_self_pieces hF
    have _hsub : (splitCentroid F.leafCount F).sub.leafCount < F.leafCount := by
      have := hpieces.1
      omega
    have _hrem : (splitCentroid F.leafCount F).rem.leafCount < F.leafCount := by
      have := hpieces.2.1
      omega
    let g' := brentBalance (splitCentroid F.leafCount F).sub
    let b' := brentBalance (splitCentroid F.leafCount F).rem
    match hm : (splitCentroid F.leafCount F).mulFactor with
    | none => mkAdd g' b'
    | some a =>
      have _ha : a.leafCount < F.leafCount := by
        have := hpieces.2.2 a hm
        omega
      mkAdd (mkMul (brentBalance a) g') b'
termination_by F.leafCount

/-- **Division-free Brent evaluation invariance**: `brentBalance` evaluates identically to `F` in
every commutative semiring whenever the constant symbol `0` is interpreted as `0`. -/
theorem eval_brentBalance [Zero C] [CommSemiring R] (constant : C → R) (hzero : constant 0 = 0)
    (F : Formula (arithSignature C) n) (x : Fin n → R) :
    F.brentBalance.eval (arithInterpretationWith C constant) x =
      F.eval (arithInterpretationWith C constant) x := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F with
  | ind L ih =>
    subst hL
    unfold brentBalance
    split_ifs with hF
    · rfl
    · have hpieces := splitCentroid_self_pieces hF
      have hev := eval_splitCentroid constant hzero (L := F.leafCount) (F := F)
        (by omega) (by omega) x
      dsimp only
      cases hm : (splitCentroid F.leafCount F).mulFactor with
      | none =>
        rw [hm] at hev
        have hsub : (splitCentroid F.leafCount F).sub.leafCount < F.leafCount := by
          have := hpieces.1
          omega
        have hrem : (splitCentroid F.leafCount F).rem.leafCount < F.leafCount := by
          have := hpieces.2.1
          omega
        rw [eval_mkAdd, ih _ hsub _ rfl, ih _ hrem _ rfl, hev]
      | some a =>
        rw [hm] at hev
        have ha : a.leafCount < F.leafCount := by
          have := hpieces.2.2 a hm
          omega
        have hsub : (splitCentroid F.leafCount F).sub.leafCount < F.leafCount := by
          have := hpieces.1
          omega
        have hrem : (splitCentroid F.leafCount F).rem.leafCount < F.leafCount := by
          have := hpieces.2.1
          omega
        rw [eval_mkAdd, eval_mkMul, ih _ ha _ rfl, ih _ hsub _ rfl, ih _ hrem _ rfl, hev]

/-- **Division-free Brent polynomial equivalence**: over any commutative semiring `K`,
`F.brentBalance` computes the exact same formal `MvPolynomial` as `F`. -/
@[simp] theorem eval_brentBalance_mvPolynomial {K : Type u} [CommSemiring K]
    (F : Formula (arithSignature K) n) :
    F.brentBalance.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X =
      F.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X :=
  eval_brentBalance MvPolynomial.C (map_zero _) F MvPolynomial.X

/-- One step of `brentBalance` adds at most `2` to the maximum balanced depth of its pieces. -/
private theorem depth_brentBalance_step_le [Zero C] {F : Formula (arithSignature C) n} {d : ℕ}
    (hF : ¬ F.leafCount ≤ 1)
    (hsub : (splitCentroid F.leafCount F).sub.brentBalance.depth ≤ d)
    (hrem : (splitCentroid F.leafCount F).rem.brentBalance.depth ≤ d)
    (hmul : ∀ a, (splitCentroid F.leafCount F).mulFactor = some a → a.brentBalance.depth ≤ d) :
    F.brentBalance.depth ≤ d + 2 := by
  unfold brentBalance
  rw [dite_eq_right hF]
  dsimp only
  cases hm : (splitCentroid F.leafCount F).mulFactor with
  | none =>
    rw [depth_mkAdd]
    omega
  | some a =>
    have ha := hmul a hm
    rw [depth_mkAdd, depth_mkMul]
    omega

private theorem depth_brentBalance_le_one_of_leafCount_le_one [Zero C]
    {F : Formula (arithSignature C) n} (hF : F.leafCount ≤ 1) :
    F.brentBalance.depth ≤ 1 := by
  unfold brentBalance
  rw [dite_eq_left hF]
  exact depth_le_one_of_leafCount_le_one hF

/-- **Brent depth bound in leaf count** ([Brent1974], §5 Theorem 2, p. 205;
[OpenAI2026ValiantHierarchy], `build/path.tex`, proof of Theorem `thm:full-flat-graph`,
lines 235–245): the rebalanced division-free formula has depth at most
`4 * Nat.log 2 F.leafCount + 1`. -/
theorem depth_brentBalance_le_of_leafCount [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.depth ≤ 4 * Nat.log 2 F.leafCount + 1 := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F with
  | ind L ih =>
    subst hL
    by_cases h1 : F.leafCount ≤ 1
    · exact (depth_brentBalance_le_one_of_leafCount_le_one h1).trans (by omega)
    · have hpieces := splitCentroid_self_pieces h1
      by_cases hL4 : F.leafCount < 4
      · have hlogL : Nat.log 2 F.leafCount = 1 := by
          have : F.leafCount = 2 ∨ F.leafCount = 3 := by omega
          rcases this with h | h <;> rw [h] <;> decide
        have hpiece_le (P : Formula (arithSignature C) n)
            (hP : 3 * P.leafCount ≤ 2 * F.leafCount) : P.brentBalance.depth ≤ 3 := by
          rcases le_or_gt P.leafCount 1 with hP1 | hP2
          · exact (depth_brentBalance_le_one_of_leafCount_le_one hP1).trans (by omega)
          · have hpP := splitCentroid_self_pieces (F := P) (by omega)
            have hle1 (Q : Formula (arithSignature C) n) (hQ : 3 * Q.leafCount ≤ 2 * P.leafCount) :
                Q.brentBalance.depth ≤ 1 :=
              depth_brentBalance_le_one_of_leafCount_le_one (by omega)
            exact depth_brentBalance_step_le (F := P) (d := 1) (by omega) (hle1 _ hpP.1)
              (hle1 _ hpP.2.1) fun a ha => hle1 _ (hpP.2.2 a ha)
        rw [hlogL]
        exact (depth_brentBalance_step_le h1 (hpiece_le _ hpieces.1)
          (hpiece_le _ hpieces.2.1)
          (fun a ha => hpiece_le _ (hpieces.2.2 a ha))).trans (by omega)
      · have hlog_ge : 2 ≤ Nat.log 2 F.leafCount :=
          Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ F.leafCount)
        have hlog_div : Nat.log 2 (F.leafCount / 2) + 1 = Nat.log 2 F.leafCount := by
          rw [Nat.log_div_base]
          omega
        have hpiece_le (P : Formula (arithSignature C) n)
            (hP : 3 * P.leafCount ≤ 2 * F.leafCount) :
            P.brentBalance.depth ≤ 4 * (Nat.log 2 F.leafCount - 1) + 3 := by
          by_cases hP1 : P.leafCount ≤ 1
          · exact (depth_brentBalance_le_one_of_leafCount_le_one hP1).trans (by omega)
          · have hpP := splitCentroid_self_pieces hP1
            have hsubpiece (Q : Formula (arithSignature C) n)
                (hQ : 3 * Q.leafCount ≤ 2 * P.leafCount) :
                Q.brentBalance.depth ≤ 4 * (Nat.log 2 F.leafCount - 1) + 1 := by
              have hQhalf : Q.leafCount ≤ F.leafCount / 2 := by omega
              have hQlt : Q.leafCount < F.leafCount := by omega
              have hlogQ : Nat.log 2 Q.leafCount ≤ Nat.log 2 F.leafCount - 1 := by
                have := Nat.log_mono_right (b := 2) hQhalf
                omega
              exact (ih Q.leafCount hQlt Q rfl).trans (by omega)
            exact depth_brentBalance_step_le hP1 (hsubpiece _ hpP.1)
              (hsubpiece _ hpP.2.1) fun a ha => hsubpiece _ (hpP.2.2 a ha)
        exact (depth_brentBalance_step_le h1 (hpiece_le _ hpieces.1)
          (hpiece_le _ hpieces.2.1)
          (fun a ha => hpiece_le _ (hpieces.2.2 a ha))).trans (by omega)

/-- **Division-free Brent formula balancing** ([Brent1974], §5 Theorem 2, p. 205, tree-structured
formula variant with quadratic size; [OpenAI2026ValiantHierarchy], `build/path.tex`, proof of
Theorem `thm:full-flat-graph`, lines 235–245): every arithmetic formula `F` has a division-free
balanced counterpart `F.brentBalance` of depth at most `4 * Nat.log 2 (F.size + 1) + 1`. -/
theorem depth_brentBalance_le [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.depth ≤ 4 * Nat.log 2 (F.size + 1) + 1 := by
  have hle : F.leafCount ≤ F.size + 1 := by
    simpa only [Nat.reduceSub, one_mul] using
      F.leafCount_le (r := 2) (fun op => by cases op <;> simp)
  have hlog : Nat.log 2 F.leafCount ≤ Nat.log 2 (F.size + 1) :=
    Nat.log_mono_right hle
  exact F.depth_brentBalance_le_of_leafCount.trans (by omega)

/-- Every arithmetic formula has at most `2 * F.leafCount - 1` operation nodes. -/
private theorem size_add_one_le_two_mul_leafCount (F : Formula (arithSignature C) n) :
    F.size + 1 ≤ 2 * F.leafCount := by
  induction F with
  | input _ =>
    rw [size_input, leafCount_input]
    omega
  | gate op args ih =>
    cases op with
    | const c =>
      rw [size_gate, leafCount_const_gate, Fin.sum_univ_zero]
    | add =>
      have h0 := ih 0
      have h1 := ih 1
      rw [size_gate, leafCount_add_gate, Fin.sum_univ_two]
      omega
    | mul =>
      have h0 := ih 0
      have h1 := ih 1
      rw [size_gate, leafCount_mul_gate, Fin.sum_univ_two]
      omega

/-- **Quadratic leaf-count bound for division-free Brent balancing**: the rebalanced formula
`F.brentBalance` has at most `F.leafCount ^ 2` leaves. -/
theorem leafCount_brentBalance_le [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.leafCount ≤ F.leafCount ^ 2 := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F with
  | ind L ih =>
    subst hL
    unfold brentBalance
    split_ifs with hF
    · have hpos := F.one_le_leafCount
      have : F.leafCount = 1 := by omega
      rw [this]
      decide
    · obtain ⟨h1, h2, h3, h4, h5⟩ :=
        splitCentroid_bounds (L := F.leafCount) (F := F) (by omega) (by omega)
      set g := (splitCentroid F.leafCount F).sub.leafCount
      set d := F.leafCount - g
      have hL_eq : F.leafCount = g + d := by omega
      have hsq : d ^ 2 ≤ 2 * g * d := by
        simpa only [sq] using Nat.mul_le_mul_right d (show d ≤ 2 * g by omega)
      have hquad : g ^ 2 + d ^ 2 + d ^ 2 ≤ F.leafCount ^ 2 := by
        have hstep : g ^ 2 + d ^ 2 + d ^ 2 ≤ g ^ 2 + 2 * g * d + d ^ 2 := by omega
        have hexp : g ^ 2 + 2 * g * d + d ^ 2 = (g + d) ^ 2 := by ring
        rw [hL_eq, ← hexp]
        exact hstep
      have hg_lt : g < F.leafCount := by omega
      have hrem_lt : (splitCentroid F.leafCount F).rem.leafCount < F.leafCount := by omega
      have ih_sub := ih g hg_lt (splitCentroid F.leafCount F).sub rfl
      have ih_rem := ih _ hrem_lt (splitCentroid F.leafCount F).rem rfl
      have hrem_sq : (splitCentroid F.leafCount F).rem.leafCount ^ 2 ≤ d ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      dsimp only
      cases hm : (splitCentroid F.leafCount F).mulFactor with
      | none =>
        rw [leafCount_mkAdd]
        omega
      | some a =>
        have ha_le : a.leafCount + g ≤ F.leafCount := h5 a hm
        have ha_lt : a.leafCount < F.leafCount := by omega
        have ih_a := ih a.leafCount ha_lt a rfl
        have ha_sq : a.leafCount ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) 2
        rw [leafCount_mkAdd, leafCount_mkMul]
        omega

/-- **Quadratic formula-size bound for division-free Brent balancing**: the rebalanced formula
`F.brentBalance` has size satisfying `F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2`. -/
theorem size_brentBalance_le [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2 := by
  have hle : F.leafCount ≤ F.size + 1 := by
    simpa only [Nat.reduceSub, one_mul] using
      F.leafCount_le (r := 2) (fun op => by cases op <;> simp)
  have hsq : F.leafCount ^ 2 ≤ (F.size + 1) ^ 2 := Nat.pow_le_pow_left hle 2
  exact (size_add_one_le_two_mul_leafCount F.brentBalance).trans
    (Nat.mul_le_mul_left 2 (F.leafCount_brentBalance_le.trans hsq))

/-- `splitCentroid` never introduces input variables outside `F.varSupport`. -/
private theorem splitCentroid_varSupport_subset [Zero C] (L : ℕ)
    (F : Formula (arithSignature C) n) :
    (splitCentroid L F).sub.varSupport ⊆ F.varSupport ∧
      (splitCentroid L F).rem.varSupport ⊆ F.varSupport ∧
      ∀ a, (splitCentroid L F).mulFactor = some a → a.varSupport ⊆ F.varSupport := by
  induction F with
  | input _ =>
    exact ⟨Finset.Subset.rfl, (varSupport_mkZero (C := C) (n := n)).symm ▸ Finset.empty_subset _,
      fun _ h => by cases h⟩
  | gate op args ih =>
    have hsub_arg : ∀ d : Fin ((arithSignature C).Arity op),
        (args d).varSupport ⊆ (Formula.gate op args).varSupport :=
      fun d => Finset.subset_biUnion_of_mem (fun j => (args j).varSupport) (Finset.mem_univ d)
    cases op with
    | const _ =>
      exact ⟨Finset.Subset.rfl, (varSupport_mkZero (C := C) (n := n)).symm ▸ Finset.empty_subset _,
        fun _ h => by cases h⟩
    | add =>
      dsimp only [splitCentroid]
      split_ifs <;> dsimp only
      · exact ⟨hsub_arg 0, hsub_arg 1, fun _ h => by cases h⟩
      · obtain ⟨i1, i2, i3⟩ := ih 0
        refine ⟨i1.trans (hsub_arg 0), ?_, fun a ha => (i3 a ha).trans (hsub_arg 0)⟩
        rw [varSupport_mkAdd]
        exact Finset.union_subset (i2.trans (hsub_arg 0)) (hsub_arg 1)
      · exact ⟨hsub_arg 1, hsub_arg 0, fun _ h => by cases h⟩
      · obtain ⟨i1, i2, i3⟩ := ih 1
        refine ⟨i1.trans (hsub_arg 1), ?_, fun a ha => (i3 a ha).trans (hsub_arg 1)⟩
        rw [varSupport_mkAdd]
        exact Finset.union_subset (hsub_arg 0) (i2.trans (hsub_arg 1))
    | mul =>
      have hzero_sub : (mkZero : Formula (arithSignature C) n).varSupport ⊆
          (Formula.gate (σ := arithSignature C) .mul args).varSupport :=
        (varSupport_mkZero (C := C) (n := n)).symm ▸ Finset.empty_subset _
      dsimp only [splitCentroid]
      split_ifs <;> dsimp only
      · exact ⟨hsub_arg 0, hzero_sub, fun _ ha => Option.some.inj ha ▸ hsub_arg 1⟩
      · obtain ⟨i1, i2, i3⟩ := ih 0
        refine ⟨i1.trans (hsub_arg 0),
          (varSupport_mkMul _ _).symm ▸ Finset.union_subset (i2.trans (hsub_arg 0)) (hsub_arg 1),
          fun _ ha => ?_⟩
        cases ha
        cases hm : (splitCentroid L (args 0)).mulFactor with
        | none => exact hsub_arg 1
        | some a₀ =>
          exact (varSupport_mkMul _ _).symm ▸
            Finset.union_subset ((i3 a₀ hm).trans (hsub_arg 0)) (hsub_arg 1)
      · exact ⟨hsub_arg 1, hzero_sub, fun _ ha => Option.some.inj ha ▸ hsub_arg 0⟩
      · obtain ⟨i1, i2, i3⟩ := ih 1
        refine ⟨i1.trans (hsub_arg 1),
          (varSupport_mkMul _ _).symm ▸ Finset.union_subset (hsub_arg 0) (i2.trans (hsub_arg 1)),
          fun _ ha => ?_⟩
        cases ha
        cases hm : (splitCentroid L (args 1)).mulFactor with
        | none => exact hsub_arg 0
        | some a₀ =>
          exact (varSupport_mkMul _ _).symm ▸
            Finset.union_subset (hsub_arg 0) ((i3 a₀ hm).trans (hsub_arg 1))

/-- Combine a centroid split `s` of `A` with a disjoint syntactically multilinear sibling `B`. -/
private theorem isSM_mul_step {s : CentroidSplit C n} {A B : Formula (arithSignature C) n}
    (hB : B.IsSyntacticallyMultilinear)
    (hsub_in : s.sub.varSupport ⊆ A.varSupport)
    (hrem_in : s.rem.varSupport ⊆ A.varSupport)
    (hmul_in : ∀ a, s.mulFactor = some a → a.varSupport ⊆ A.varSupport)
    (hrem_sm : s.rem.IsSyntacticallyMultilinear)
    (hmul_sm : ∀ a, s.mulFactor = some a →
      a.IsSyntacticallyMultilinear ∧ Disjoint a.varSupport s.sub.varSupport)
    (hdisj : Disjoint A.varSupport B.varSupport) :
    (mkMul s.rem B).IsSyntacticallyMultilinear ∧
      (mkMul B s.rem).IsSyntacticallyMultilinear ∧
      (match s.mulFactor with | none => B | some a => mkMul a B).IsSyntacticallyMultilinear ∧
      Disjoint (match s.mulFactor with | none => B | some a => mkMul a B).varSupport
        s.sub.varSupport ∧
      (match s.mulFactor with | none => B | some a => mkMul B a).IsSyntacticallyMultilinear ∧
      Disjoint (match s.mulFactor with | none => B | some a => mkMul B a).varSupport
        s.sub.varSupport := by
  have hremB : Disjoint s.rem.varSupport B.varSupport :=
    Finset.disjoint_of_subset_left hrem_in hdisj
  have hBsub : Disjoint B.varSupport s.sub.varSupport :=
    Finset.disjoint_of_subset_right hsub_in hdisj.symm
  refine ⟨isSM_mkMul hrem_sm hB hremB, isSM_mkMul hB hrem_sm hremB.symm, ?_⟩
  cases hm : s.mulFactor with
  | none => exact ⟨hB, hBsub, hB, hBsub⟩
  | some a₀ =>
    obtain ⟨ha_sm, ha_disj⟩ := hmul_sm a₀ hm
    have haB : Disjoint a₀.varSupport B.varSupport :=
      Finset.disjoint_of_subset_left (hmul_in a₀ hm) hdisj
    refine ⟨isSM_mkMul ha_sm hB haB, ?_, isSM_mkMul hB ha_sm haB.symm, ?_⟩
    · rw [varSupport_mkMul]
      exact Finset.disjoint_union_left.mpr ⟨ha_disj, hBsub⟩
    · rw [varSupport_mkMul]
      exact Finset.disjoint_union_left.mpr ⟨hBsub, ha_disj⟩

/-- `splitCentroid` preserves syntactic multilinearity and keeps `mulFactor` disjoint from `sub`. -/
private theorem splitCentroid_isSyntacticallyMultilinear [Zero C] (L : ℕ)
    {F : Formula (arithSignature C) n} (hF : F.IsSyntacticallyMultilinear) :
    (splitCentroid L F).sub.IsSyntacticallyMultilinear ∧
      (splitCentroid L F).rem.IsSyntacticallyMultilinear ∧
      ∀ a, (splitCentroid L F).mulFactor = some a →
        a.IsSyntacticallyMultilinear ∧
        Disjoint a.varSupport (splitCentroid L F).sub.varSupport := by
  induction F with
  | input _ => exact ⟨hF, isSM_mkZero, fun _ h => by cases h⟩
  | gate op args ih =>
    obtain ⟨hop, hargs⟩ := hF
    cases op with
    | const _ => exact ⟨⟨hop, hargs⟩, isSM_mkZero, fun _ h => by cases h⟩
    | add =>
      dsimp only [splitCentroid]
      split_ifs <;> dsimp only
      · exact ⟨hargs 0, hargs 1, fun _ h => by cases h⟩
      · obtain ⟨i1, i2, i3⟩ := ih 0 (hargs 0)
        exact ⟨i1, isSM_mkAdd i2 (hargs 1), i3⟩
      · exact ⟨hargs 1, hargs 0, fun _ h => by cases h⟩
      · obtain ⟨i1, i2, i3⟩ := ih 1 (hargs 1)
        exact ⟨i1, isSM_mkAdd (hargs 0) i2, i3⟩
    | mul =>
      have hdisj01 : Disjoint (args 0).varSupport (args 1).varSupport :=
        hop rfl (by decide : (0 : Fin 2) ≠ 1)
      dsimp only [splitCentroid]
      split_ifs <;> dsimp only
      · refine ⟨hargs 0, isSM_mkZero, fun a ha => ?_⟩
        injection ha with ha
        subst ha
        exact ⟨hargs 1, hdisj01.symm⟩
      · obtain ⟨s1, s2, s3⟩ := splitCentroid_varSupport_subset L (args 0)
        obtain ⟨i1, i2, i3⟩ := ih 0 (hargs 0)
        obtain ⟨hr, _, hmf_sm, hmf_disj, _, _⟩ := isSM_mul_step (hargs 1) s1 s2 s3 i2 i3 hdisj01
        refine ⟨i1, hr, fun a ha => ?_⟩
        injection ha with ha
        subst ha
        exact ⟨hmf_sm, hmf_disj⟩
      · refine ⟨hargs 1, isSM_mkZero, fun a ha => ?_⟩
        injection ha with ha
        subst ha
        exact ⟨hargs 0, hdisj01⟩
      · obtain ⟨s1, s2, s3⟩ := splitCentroid_varSupport_subset L (args 1)
        obtain ⟨i1, i2, i3⟩ := ih 1 (hargs 1)
        obtain ⟨_, hr, _, _, hmf_sm, hmf_disj⟩ :=
          isSM_mul_step (hargs 0) s1 s2 s3 i2 i3 hdisj01.symm
        refine ⟨i1, hr, fun a ha => ?_⟩
        injection ha with ha
        subst ha
        exact ⟨hmf_sm, hmf_disj⟩

/-- `brentBalance` never introduces input variables outside `F.varSupport`. -/
theorem varSupport_brentBalance_subset [Zero C] (F : Formula (arithSignature C) n) :
    F.brentBalance.varSupport ⊆ F.varSupport := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F with
  | ind L ih =>
    subst hL
    unfold Formula.brentBalance
    split_ifs with hF
    · exact Finset.Subset.rfl
    · have hpieces := splitCentroid_self_pieces hF
      obtain ⟨hsub_in, hrem_in, hmul_in⟩ := splitCentroid_varSupport_subset F.leafCount F
      have hsub_lt : (splitCentroid F.leafCount F).sub.leafCount < F.leafCount := by
        have := hpieces.1
        omega
      have hrem_lt : (splitCentroid F.leafCount F).rem.leafCount < F.leafCount := by
        have := hpieces.2.1
        omega
      have hg_in := ih _ hsub_lt _ rfl
      have hb_in := ih _ hrem_lt _ rfl
      dsimp only
      cases hm : (splitCentroid F.leafCount F).mulFactor with
      | none =>
        rw [varSupport_mkAdd]
        exact Finset.union_subset (hg_in.trans hsub_in) (hb_in.trans hrem_in)
      | some a =>
        have ha_lt : a.leafCount < F.leafCount := by
          have := hpieces.2.2 a hm
          omega
        have ha_in := ih a.leafCount ha_lt a rfl
        rw [varSupport_mkAdd, varSupport_mkMul]
        exact Finset.union_subset
          (Finset.union_subset (ha_in.trans (hmul_in a hm)) (hg_in.trans hsub_in))
          (hb_in.trans hrem_in)

/-- `brentBalance` preserves `IsSyntacticallyMultilinear` (original direct corollary of the
division-free centroid balancing construction). -/
theorem IsSyntacticallyMultilinear.brentBalance [Zero C] {F : Formula (arithSignature C) n}
    (hF : F.IsSyntacticallyMultilinear) :
    F.brentBalance.IsSyntacticallyMultilinear := by
  induction hL : F.leafCount using Nat.strongRecOn generalizing F hF with
  | ind L ih =>
    subst hL
    unfold Formula.brentBalance
    split_ifs with hF1
    · exact hF
    · have hpieces := splitCentroid_self_pieces hF1
      obtain ⟨hsub_sm, hrem_sm, hmul_sm⟩ :=
        splitCentroid_isSyntacticallyMultilinear F.leafCount hF
      have hsub_lt : (splitCentroid F.leafCount F).sub.leafCount < F.leafCount := by
        have := hpieces.1
        omega
      have hrem_lt : (splitCentroid F.leafCount F).rem.leafCount < F.leafCount := by
        have := hpieces.2.1
        omega
      have hg_sm := ih _ hsub_lt hsub_sm rfl
      have hb_sm := ih _ hrem_lt hrem_sm rfl
      dsimp only
      cases hm : (splitCentroid F.leafCount F).mulFactor with
      | none => exact isSM_mkAdd hg_sm hb_sm
      | some a =>
        obtain ⟨ha_sm, ha_disj⟩ := hmul_sm a hm
        have ha_lt : a.leafCount < F.leafCount := by
          have := hpieces.2.2 a hm
          omega
        have ha'_sm := ih a.leafCount ha_lt ha_sm rfl
        have ha'_in := varSupport_brentBalance_subset a
        have hg_in := varSupport_brentBalance_subset (splitCentroid F.leafCount F).sub
        exact isSM_mkAdd
          (isSM_mkMul ha'_sm hg_sm
            (Finset.disjoint_of_subset_left ha'_in
              (Finset.disjoint_of_subset_right hg_in ha_disj)))
          hb_sm

private example :
    let x : Fin 4 → Formula (arithSignature ℤ) 4 := Formula.input
    let F : Formula (arithSignature ℤ) 4 := mkAdd (mkMul (x 0) (x 1)) (mkMul (x 2) (x 3))
    F.brentBalance.IsSyntacticallyMultilinear ∧ F.brentBalance.depth ≤ 9 ∧
      F.brentBalance.leafCount ≤ 16 := by
  intro x F
  have h01 : Disjoint (x 0).varSupport (x 1).varSupport := by
    simp [x, Formula.varSupport]
  have h23 : Disjoint (x 2).varSupport (x 3).varSupport := by
    simp [x, Formula.varSupport]
  have hSM : F.IsSyntacticallyMultilinear :=
    isSM_mkAdd (isSM_mkMul trivial trivial h01) (isSM_mkMul trivial trivial h23)
  refine ⟨hSM.brentBalance, F.depth_brentBalance_le_of_leafCount.trans (by decide), ?_⟩
  exact F.leafCount_brentBalance_le.trans (by decide)

end Cslib.Circuits.Formula
