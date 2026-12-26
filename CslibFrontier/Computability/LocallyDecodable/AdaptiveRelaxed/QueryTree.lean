/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.FreeM.QueryTree
public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Computability.LocallyDecodable.Basic
public import CslibFrontier.Init

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample

/-!
# Bounded-depth adaptive query-tree compilation for relaxed local decoders

This module defines adaptive `(q, δ, ε_c, s)` relaxed local decoders over `ProbOracleComp`
(`RelaxedLocalDecoder`, `IsAdaptiveRelaxedTargetDecoder`, `IsAdaptiveRelaxedLDC`) allowing `⊥`
(`none`) aborts and repeated queries, and compiles every `q`-query-bounded probabilistic decoder
into a finite distribution over `Cslib.QueryTree` (`toQueryTreePMF`) preserving `decodeLaw`
(`map_eval_toQueryTreePMF`).

## Modeling conventions

* `Cslib.QueryTree P B α q` models deterministic adaptive query trees of depth at most `q`, where
  leaves `.ret out` permit early termination and `.query pos next` branches on the queried symbol
  `B` (repeated queries to `pos` along a branch are allowed).
* `IsAdaptiveRelaxedLDC` and `IsAdaptiveTreeLDC` adopt the **two-condition** relaxed local decoding
  formulation: completeness error at most `ε_c` (`≥ 1 - ε_c` outputting `some (x i)`) on
  uncorrupted codewords and relaxed soundness error at most `s` (`≤ s` outputting a non-abort
  symbol `some v` with `v ≠ x i`) on every word within Hamming radius `δ |P|`, omitting any
  separate average non-abort (`≠ ⊥`) rate condition. Lower bounds proved from `IsAdaptiveRelaxedLDC`
  or `IsAdaptiveTreeLDC` therefore apply strictly more generally than under the three-condition
  definition.

## Main definitions

* `Cslib.Code.RelaxedLocalDecoder`, `Cslib.Code.IsAdaptiveRelaxedTargetDecoder`,
  `Cslib.Code.IsAdaptiveRelaxedLDC`, `Cslib.Code.IsAdaptiveTreeTargetDecoder`,
  `Cslib.Code.IsAdaptiveTreeLDC`.
* `Cslib.Code.toQueryTreePMF`: presampled tree distribution matching `decodeLaw`.

## Main results

* `Cslib.Code.toQueryTreePMF_interpret_query`: compiling a coin-free oracle program recovers its
  deterministic query tree `Cslib.QueryTree.ofOracleComp` as a point mass.
* `Cslib.Code.map_eval_toQueryTreePMF`:
  `(toQueryTreePMF q prog hq).map (·.eval y) = decodeLaw prog y`.
* `Cslib.Code.map_queryList_eval_toQueryTreePMF`:
  `(toQueryTreePMF q prog hq).map (fun t => (t.queryList y, t.eval y)) = decodeTraceLaw prog y`.
* `Cslib.Code.expectedReads_eq_tsum_toQueryTreePMF`:
  `expectedReads prog y j = ∑' t, toQueryTreePMF q prog hq t * ((t.queryList y).count j : ℝ≥0∞)`.
* `Cslib.Code.IsAdaptiveRelaxedTargetDecoder.toTreeTargetDecoder`,
  `Cslib.Code.IsAdaptiveRelaxedLDC.toAdaptiveTreeLDC`: embedding `ProbOracleComp` relaxed decoders
  into bounded-depth adaptive query-tree distributions.
-/

namespace Cslib.Code

open Finset OracleComp
open Cslib.Probability.PMF
open scoped ENNReal

public section

/-! ### Adaptive relaxed decoders and tree compilation -/

section Decoders

variable {ι P B A : Type}

/-- An adaptive relaxed local decoder: for each message index `i`, a probabilistic oracle program
querying codeword coordinates `P → B` and outputting `Option A` (`none` = abort `⊥`). -/
abbrev RelaxedLocalDecoder (ι P B A : Type) :=
  ι → ProbOracleComp (fun _ : P => B) (Option A)

/-- Adaptive `(q, δ, ε_c, s)` relaxed target decoder over `ProbOracleComp`. -/
structure IsAdaptiveRelaxedTargetDecoder [Fintype P] [DecidableEq B] [DecidableEq A]
    {X : Type} (C : X → P → B) (target : X → ι → A) (q : ℕ) (δ ε_c s : ℝ)
    (D : RelaxedLocalDecoder ι P B A) : Prop where
  /-- Every target decoder makes at most `q` queries on every execution path. -/
  isQueryBounded : ∀ i, (D i).IsQueryBounded q
  /-- Completeness `≥ 1 - ε_c` on every uncorrupted codeword. -/
  completeness : ∀ x i, 1 - ε_c ≤ (decodeLaw (D i) (C x) (some (target x i))).toReal
  /-- Relaxed soundness `≤ s` against outputting a wrong non-abort symbol. -/
  soundness : ∀ x i (w : P → B), (hammingDist w (C x) : ℝ) ≤ δ * Fintype.card P →
    ((decodeLaw (D i) w).toOuterMeasure
      {o : Option A | o ≠ some (target x i) ∧ o ≠ none}).toReal ≤ s

/-- Existence of an adaptive `(q, δ, ε_c, s)` relaxed local decoder for `C`. -/
@[expose] def IsAdaptiveRelaxedLDC [Fintype P] [DecidableEq B] [DecidableEq A]
    (C : (ι → A) → P → B) (q : ℕ) (δ ε_c s : ℝ) : Prop :=
  ∃ D : RelaxedLocalDecoder ι P B A,
    IsAdaptiveRelaxedTargetDecoder C (fun x i => x i) q δ ε_c s D

/-- Tree-distribution form of an adaptive `(q, δ, ε_c, s)` relaxed target decoder. -/
structure IsAdaptiveTreeTargetDecoder [Fintype P] [DecidableEq B] [DecidableEq A]
    {X : Type} (C : X → P → B) (target : X → ι → A) {q : ℕ} (δ ε_c s : ℝ)
    (μ : ι → PMF (QueryTree P B (Option A) q)) : Prop where
  /-- Completeness `≥ 1 - ε_c` on every uncorrupted codeword. -/
  completeness : ∀ x i,
    1 - ε_c ≤ (((μ i).map (·.eval (C x))) (some (target x i))).toReal
  /-- Relaxed soundness `≤ s` against outputting a wrong non-abort symbol. -/
  soundness : ∀ x i (w : P → B), (hammingDist w (C x) : ℝ) ≤ δ * Fintype.card P →
    (((μ i).map (·.eval w)).toOuterMeasure
      {o : Option A | o ≠ some (target x i) ∧ o ≠ none}).toReal ≤ s

/-- Existence of a `q`-bounded adaptive query-tree `(δ, ε_c, s)` relaxed local decoder for `C`. -/
@[expose] def IsAdaptiveTreeLDC [Fintype P] [DecidableEq B] [DecidableEq A]
    (C : (ι → A) → P → B) (q : ℕ) (δ ε_c s : ℝ) : Prop :=
  ∃ μ : ι → PMF (QueryTree P B (Option A) q),
    IsAdaptiveTreeTargetDecoder C (fun x i => x i) δ ε_c s μ

/-- Presample all internal coins of a `q`-query-bounded `ProbOracleComp` into a distribution over
`QueryTree P B α q`. -/
noncomputable def toQueryTreePMF {P B α : Type} [Finite P] [Fintype B] [Finite α] :
    (q : ℕ) → (prog : ProbOracleComp (fun _ : P => B) α) → prog.IsQueryBounded q →
      PMF (QueryTree P B α q)
  | _, .pure a, _ => PMF.pure (.ret a)
  | q, .liftBind (.inl n) cont, h =>
    (ProbComp.unifOracle n).bind fun c =>
      toQueryTreePMF q (cont c) ((IsCostBounded.liftBind_iff.mp h).2 c)
  | 0, .liftBind (.inr _) _, h =>
    False.elim (Nat.not_succ_le_zero 0 (IsCostBounded.liftBind_iff.mp h).1)
  | q + 1, .liftBind (.inr j) cont, h =>
    (Cslib.Probability.PMF.pi fun b : B =>
      toQueryTreePMF q (cont b) ((IsCostBounded.liftBind_iff.mp h).2 b)).map (.query j)

/-- Evaluating both the ordered query trace and output of the compiled query-tree distribution
on `y` reproduces `decodeTraceLaw prog y`. -/
theorem map_queryList_eval_toQueryTreePMF {P B α : Type} [Finite P] [Fintype B] [Finite α]
    (q : ℕ) (prog : ProbOracleComp (fun _ : P => B) α) (hq : prog.IsQueryBounded q)
    (y : P → B) :
    (toQueryTreePMF q prog hq).map (fun t => (t.queryList y, t.eval y)) =
      decodeTraceLaw prog y := by
  induction prog generalizing q with
  | pure a =>
    simp only [toQueryTreePMF, decodeTraceLaw, PMF.pure_map, QueryTree.queryList_ret,
      QueryTree.eval_ret]
  | liftBind q' cont ih =>
    cases q' with
    | inl n =>
      simp only [toQueryTreePMF, decodeTraceLaw, PMF.map_bind]
      exact congrArg _ (funext fun c => ih c q _)
    | inr j =>
      cases q with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 (IsCostBounded.liftBind_iff.mp hq).1)
      | succ q' =>
        simp only [toQueryTreePMF, decodeTraceLaw, PMF.map_comp]
        rw [← ih (y j) q' ((IsCostBounded.liftBind_iff.mp hq).2 (y j)), PMF.map_comp,
          ← pi_map_eval (fun b : B => toQueryTreePMF q' (cont b)
            ((IsCostBounded.liftBind_iff.mp hq).2 b)) (y j), PMF.map_comp]
        rfl

/-- Evaluating the compiled query-tree distribution on `y` reproduces `decodeLaw prog y`. -/
theorem map_eval_toQueryTreePMF {P B α : Type} [Finite P] [Fintype B] [Finite α] (q : ℕ)
    (prog : ProbOracleComp (fun _ : P => B) α) (hq : prog.IsQueryBounded q) (y : P → B) :
    (toQueryTreePMF q prog hq).map (·.eval y) = decodeLaw prog y := by
  rw [← map_snd_decodeTraceLaw, ← map_queryList_eval_toQueryTreePMF q prog hq y, PMF.map_comp]
  rfl

/-- The expected number of reads of position `j` against `y` equals the `toQueryTreePMF`-average
of the query multiplicity `(t.queryList y).count j`. -/
theorem expectedReads_eq_tsum_toQueryTreePMF {P B α : Type} [Finite P] [DecidableEq P]
    [Fintype B] [Finite α] (q : ℕ) (prog : ProbOracleComp (fun _ : P => B) α)
    (hq : prog.IsQueryBounded q) (y : P → B) (j : P) :
    expectedReads prog y j =
      ∑' t, toQueryTreePMF q prog hq t * ((t.queryList y).count j : ℝ≥0∞) := by
  rw [expectedReads_eq_tsum_decodeTraceLaw, ← map_queryList_eval_toQueryTreePMF q prog hq y,
    tsum_map_mul]

/-- Any `IsAdaptiveRelaxedTargetDecoder` induces an `IsAdaptiveTreeTargetDecoder`. -/
theorem IsAdaptiveRelaxedTargetDecoder.toTreeTargetDecoder [Fintype P] [Fintype B]
    [DecidableEq B] [Finite A] [DecidableEq A] {X : Type} {C : X → P → B} {target : X → ι → A}
    {q : ℕ} {δ ε_c s : ℝ} {D : RelaxedLocalDecoder ι P B A}
    (hD : IsAdaptiveRelaxedTargetDecoder C target q δ ε_c s D) :
    IsAdaptiveTreeTargetDecoder C target δ ε_c s
      (fun i => toQueryTreePMF q (D i) (hD.isQueryBounded i)) where
  completeness x i := by
    rw [map_eval_toQueryTreePMF]
    exact hD.completeness x i
  soundness x i w hw := by
    rw [map_eval_toQueryTreePMF]
    exact hD.soundness x i w hw

/-- Every `IsAdaptiveRelaxedLDC` embeds as an `IsAdaptiveTreeLDC` with identical parameters. -/
theorem IsAdaptiveRelaxedLDC.toAdaptiveTreeLDC [Fintype P] [Finite B]
    [DecidableEq B] [Finite A] [DecidableEq A] {C : (ι → A) → P → B} {q : ℕ} {δ ε_c s : ℝ}
    (hC : IsAdaptiveRelaxedLDC C q δ ε_c s) :
    IsAdaptiveTreeLDC C q δ ε_c s := by
  let := Fintype.ofFinite B
  exact let ⟨_, hD⟩ := hC; ⟨_, hD.toTreeTargetDecoder⟩

/-- Compiling a coin-free `q`-query-bounded oracle program with `toQueryTreePMF` recovers its
deterministic query tree `Cslib.QueryTree.ofOracleComp` as a point mass. -/
theorem toQueryTreePMF_interpret_query {P B α : Type} [Finite P] [Fintype B] [Finite α]
    (q : ℕ) (p : OracleComp (fun _ : P => B) α) (hq : p.IsQueryBounded q) :
    toQueryTreePMF q (OracleComp.interpret ProbOracleComp.query p)
        (ProbOracleComp.isCostBounded_interpret_query hq) =
      PMF.pure (QueryTree.ofOracleComp p hq) := by
  induction p generalizing q with
  | pure a => cases q <;> rfl
  | liftBind j cont ih =>
    cases q with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 (IsCostBounded.liftBind_iff.mp hq).1)
    | succ q' =>
      -- `interpret ProbOracleComp.query` reduces definitionally on `.liftBind` under `hq`.
      change (Cslib.Probability.PMF.pi fun b : B =>
          toQueryTreePMF q' (OracleComp.interpret ProbOracleComp.query (cont b)) _).map
            (QueryTree.query j) =
        PMF.pure (QueryTree.query j fun b => QueryTree.ofOracleComp (cont b) _)
      rw [show (fun b : B =>
          toQueryTreePMF q' (OracleComp.interpret ProbOracleComp.query (cont b)) _) =
        (fun b : B => PMF.pure (QueryTree.ofOracleComp (cont b) _)) from
          funext fun b => ih b q' _,
        Cslib.Probability.PMF.pi_pure, PMF.pure_map]

end Decoders

end

end Cslib.Code
