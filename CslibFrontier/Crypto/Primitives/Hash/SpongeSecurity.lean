/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Nat.Choose.Basic

/-!
# Ideal-permutation collision resistance of the sponge construction

This module establishes ideal-permutation collision resistance for the sponge construction of
`CslibFrontier/Crypto/Primitives/Hash/Sponge.lean` ([BertoniDaemenPeetersVanAssche2008];
[KatzLindell2020], Section 7.3.3, Construction 7.6, Theorem 7.7, and Claims 7.8–7.9) against
adaptive adversaries making **both forward (`P`) and inverse (`P⁻¹`)** queries to a uniformly
random permutation `π : Equiv.Perm (R × C)`.

## Proof overview

1. **Direction-tagged lazy bidirectional permutation (`HistEntry`, `histAnswer`)**: wrapping
   `Cslib.RandomPermutation.answer`, each fresh (cache-miss) query records whether `(x, y)` was
   first discovered by a forward query (`isFwd = true`) or an inverse query (`isFwd = false`).
   Projecting to `Hist.toCache` recovers `RandomPermutation.answer` identically, so
   `RandomPermutation.run_interpret_answer_complete` gives exact joint `(result, π)` equivalence
   with eager uniform `π ← PMF.uniformOfFintype (Equiv.Perm (R × C))`.
2. **Post-evaluating collision coverage (`absorbQuery`, `withAbsorbEval`, `withHashAbsorbEval`)**:
   evaluating `absorb` via `.forward` queries after the adversary outputs `(ms₁, ms₂)` does not
   change the distribution under `evalPerm π` (`interpret_evalPerm_withAbsorbEval`), while
   ensuring that every `Sponge.IsInput` of both messages is present in the lazy history. Query
   bounds `Q` count total permutation queries including evaluating both output messages, matching
   the standard query-complete model of [KatzLindell2020], Section 7.3.3.
3. **Bidirectional Claim 7.8 (`not_isGoodHist_of_out_eq`)**: a fresh forward miss is flagged bad
   (`stepBad`) if its output hits zero capacity, an earlier output capacity, an earlier input
   capacity, or an earlier output image under `out`; a fresh inverse miss is flagged bad if its
   input hits zero capacity or an earlier output capacity. Whenever `isGoodHist out h = true`,
   induction along any absorbed message proves that every `Sponge.IsInput` was first queried in
   the **forward** direction in strictly increasing chronological order
   (`isInput_mem_fwd_of_isGoodHist`). Applying `Cslib.Crypto.Sponge.badEvent_of_out_eq` then rules
   out any collision.
4. **Claim 7.9 and Theorem 7.7 (`toOuterMeasure_not_isGoodHist_le`,
   `succProbability_spongeBlockCollisionExp_le_exact`, `succProbability_spongeBlockCollisionExp_le`,
   `succProbability_spongeHashCollisionExp_prefixBits_le`)**: summing the per-step
   without-replacement bad-event probability yields the exact denominator bound
   `(Q ^ 2 * |R| + Q.choose 2 * fiberBound) / (|R| * |C| - Q)` for `Q < |R| * |C|`, and the
   unconditional bound `2 * Q ^ 2 / |C| + 2 * Q.choose 2 * fiberBound / (|R| * |C|)` for all
   `Q : ℕ` (with `2 * Q ^ 2 / 2 ^ c + 2 * Q.choose 2 / 2 ^ v` for `v`-bit prefix outputs
   `prefixBits`). All bounds are information-theoretic in the ideal-permutation model (no
   computational hardness assumption).

## Main definitions

* `Cslib.Crypto.Sponge.HistEntry`, `Cslib.Crypto.Sponge.Hist`, `Cslib.Crypto.Sponge.Hist.toCache`:
  direction-tagged reverse-chronological history of fresh bidirectional permutation queries.
* `Cslib.Crypto.Sponge.stepBad`, `Cslib.Crypto.Sponge.isGoodHist`: chronological bad-event
  predicate for forward and inverse sponge queries.
* `Cslib.Crypto.Sponge.histAnswer`: exact without-replacement lazy bidirectional permutation
  handler recording `Hist`.
* `Cslib.Crypto.Sponge.absorbQueryFrom`, `Cslib.Crypto.Sponge.absorbQuery`,
  `Cslib.Crypto.Sponge.withAbsorbEval`, `Cslib.Crypto.Sponge.withHashAbsorbEval`: oracle-level
  sponge absorption and post-evaluating adversary wrappers.
* `Cslib.Crypto.Sponge.spongeBlockCollisionExp`, `Cslib.Crypto.Sponge.spongeHashCollisionExp`:
  adaptive bidirectional ideal-permutation collision games on block sequences and bit-string
  messages.
* `Cslib.Crypto.Sponge.prefixBits`: `v`-bit output projection of an `(r + c)`-bit sponge state
  (Construction 7.6).

## Main results

* `Cslib.Crypto.Sponge.not_isGoodHist_of_out_eq`: **Claim 7.8 (forward + inverse queries)**:
  no collision between distinct nonempty block sequences can occur on a good bidirectional history.
* `Cslib.Crypto.Sponge.toOuterMeasure_not_isGoodHist_le`: **Claim 7.9**: exact without-replacement
  union bound on triggering `stepBad` across `Q` adaptive bidirectional queries.
* `Cslib.Crypto.Sponge.succProbability_spongeBlockCollisionExp_le_exact`,
  `Cslib.Crypto.Sponge.succProbability_spongeBlockCollisionExp_le`: exact and unconditional
  ideal-permutation collision bounds for block-level sponges over any finite `(R, C, O)`.
* `Cslib.Crypto.Sponge.succProbability_spongeHashCollisionExp_le`,
  `Cslib.Crypto.Sponge.succProbability_spongeHashCollisionExp_prefixBits_le`: **Theorem 7.7** for
  padded bit-string sponge hashing with `v`-bit prefix outputs
  (`2 * Q ^ 2 / 2 ^ c + 2 * Q.choose 2 / 2 ^ v`).
* `Cslib.Crypto.Sponge.negligible_spongeHashCollisionExp_prefixBits`,
  `Cslib.Crypto.Sponge.negligible_spongeHashCollisionExp_prefixBits_of_linear`: asymptotic
  `Negligible` collision probability for polynomially query-bounded adversaries.

## References

* [G. Bertoni, J. Daemen, M. Peeters, G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 7.3.3 (Construction 7.6, Theorem 7.7, Claims 7.8–7.9; section and theorem numbering
  follows `CslibFrontier/Crypto/Primitives/Hash/Sponge.lean`; page numbers not independently
  verified).
-/

@[expose] public section

namespace Cslib.Crypto.Sponge

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.RandomPermutation
open scoped ENNReal NNReal BigOperators

/-! ### Direction-tagged bidirectional permutation history -/

/-- One fresh (cache-miss) bidirectional permutation query recorded in reverse chronological order:
`isFwd = true` for `.forward input ↦ output`, and `isFwd = false` for `.inverse output ↦ input`. -/
structure HistEntry (R C : Type) where
  /-- `true` if first discovered by a forward query `P(input) = output`, `false` if by an inverse
  query `P⁻¹(output) = input`. -/
  isFwd : Bool
  /-- Permutation input `(rate, capacity)`. -/
  input : R × C
  /-- Permutation output `(rate, capacity)`. -/
  output : R × C
  deriving DecidableEq

/-- Reverse-chronological history of fresh bidirectional permutation queries. -/
abbrev Hist (R C : Type) := List (HistEntry R C)

/-- Forget query directions to obtain a `RandomPermutation.Cache`. -/
def Hist.toCache {R C : Type} (h : Hist R C) : Cache (R × C) :=
  h.map fun e => (e.input, e.output)

@[simp] theorem Hist.toCache_nil {R C : Type} : Hist.toCache ([] : Hist R C) = [] := rfl

@[simp] theorem Hist.toCache_cons {R C : Type} (e : HistEntry R C) (h : Hist R C) :
    Hist.toCache (e :: h) = (e.input, e.output) :: Hist.toCache h := rfl

@[simp] theorem Hist.length_toCache {R C : Type} (h : Hist R C) :
    (Hist.toCache h).length = h.length :=
  List.length_map _

/-- Whether inserting fresh entry `e` after history `h` triggers a Claim 7.8 bad event:
* forward miss (`e.isFwd = true`): output capacity is `0`, matches an earlier output or input
  capacity, or `out e.output` collides with an earlier output image;
* inverse miss (`e.isFwd = false`): input capacity is `0` or matches an earlier output capacity. -/
def stepBad {R C O : Type} [Zero C] [DecidableEq C] [DecidableEq O]
    (out : R × C → O) (h : Hist R C) (e : HistEntry R C) : Bool :=
  if e.isFwd then
    decide (e.output.2 = 0) ||
      h.any fun prev =>
        decide (e.output.2 = prev.output.2) ||
        decide (e.output.2 = prev.input.2) ||
        decide (out e.output = out prev.output)
  else
    decide (e.input.2 = 0) ||
      h.any fun prev => decide (e.input.2 = prev.output.2)

/-- A history `h` is good when no fresh entry triggered `stepBad` against its predecessors. -/
def isGoodHist {R C O : Type} [Zero C] [DecidableEq C] [DecidableEq O]
    (out : R × C → O) : Hist R C → Bool
  | [] => true
  | e :: h => !stepBad out h e && isGoodHist out h

@[simp] theorem isGoodHist_nil {R C O : Type} [Zero C] [DecidableEq C] [DecidableEq O]
    (out : R × C → O) : isGoodHist out ([] : Hist R C) = true := rfl

@[simp] theorem isGoodHist_cons {R C O : Type} [Zero C] [DecidableEq C] [DecidableEq O]
    (out : R × C → O) (e : HistEntry R C) (h : Hist R C) :
    isGoodHist out (e :: h) = (!stepBad out h e && isGoodHist out h) := rfl

/-! ### Exact lazy bidirectional handler recording query direction -/

section LazyHist

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [Nonempty R] [Nonempty C]

/-- Exact without-replacement lazy bidirectional permutation handler on `R × C` that records each
fresh miss together with its direction in `Hist R C`. -/
noncomputable def histAnswer (q : PermQuery (R × C)) :
    StateT (Hist R C) PMF (R × C) := fun h =>
  match q with
  | .forward x =>
    match (Hist.toCache h).lookup x with
    | some y => PMF.pure (y, h)
    | none =>
      if hne : (unusedRange (Hist.toCache h)).Nonempty then
        (PMF.uniformOfFinset (unusedRange (Hist.toCache h)) hne).map fun y =>
          (y, ⟨true, x, y⟩ :: h)
      else
        (PMF.uniformOfFintype (R × C)).map fun y => (y, ⟨true, x, y⟩ :: h)
  | .inverse y =>
    match invLookup (Hist.toCache h) y with
    | some x => PMF.pure (x, h)
    | none =>
      if hne : (unusedDomain (Hist.toCache h)).Nonempty then
        (PMF.uniformOfFinset (unusedDomain (Hist.toCache h)) hne).map fun x =>
          (x, ⟨false, x, y⟩ :: h)
      else
        (PMF.uniformOfFintype (R × C)).map fun x => (x, ⟨false, x, y⟩ :: h)

private lemma map_histAnswer_eq_answer (q : PermQuery (R × C)) (h : Hist R C) :
    (histAnswer q h).map (fun p => (p.1, Hist.toCache p.2)) =
      RandomPermutation.answer q (Hist.toCache h) := by
  cases q with
  | forward x =>
    simp only [histAnswer, RandomPermutation.answer]
    cases (Hist.toCache h).lookup x with
    | some y => simp
    | none =>
      split_ifs <;> simp [PMF.map_comp, Function.comp_def]
  | inverse y =>
    simp only [histAnswer, RandomPermutation.answer]
    cases invLookup (Hist.toCache h) y with
    | some x => simp
    | none =>
      split_ifs <;> simp [PMF.map_comp, Function.comp_def]

private lemma map_run_interpret_histAnswer_eq_answer {β : Type}
    (program : OracleComp (PermOracleSpec (R × C)) β) (h : Hist R C) :
    ((OracleComp.interpret histAnswer program).run h).map (fun p => (p.1, Hist.toCache p.2)) =
      (OracleComp.interpret RandomPermutation.answer program).run (Hist.toCache h) := by
  induction program using OracleComp.induction generalizing h with
  | pure b => simp
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, run_interpret_bind, run_interpret_query,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    rw [← map_histAnswer_eq_answer q h, PMF.bind_map]
    exact congrArg ((histAnswer q h).bind) (funext fun ⟨a, h₁⟩ => ih a h₁)

/-- Joint eager/lazy equivalence for `histAnswer`: running an adaptive program against `histAnswer`
from `[]` and completing `Hist.toCache h'` to a full permutation gives the exact same joint
distribution on `(result, π)` as sampling `π ← uniformOfFintype (Equiv.Perm (R × C))` eagerly. -/
theorem run_interpret_histAnswer_complete {β : Type}
    (program : OracleComp (PermOracleSpec (R × C)) β) :
    ((OracleComp.interpret histAnswer program).run []).bind
      (fun (result, h') => (complete (Hist.toCache h')).map (result, ·)) =
    (PMF.uniformOfFintype (Equiv.Perm (R × C))).bind fun π =>
      (OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program).map (·, π) := by
  have hsim := map_run_interpret_histAnswer_eq_answer program ([] : Hist R C)
  simp only [Hist.toCache_nil] at hsim
  have hcomp := run_interpret_answer_complete program ([] : Cache (R × C)) isPartialBijection_nil
  simp only [complete_nil, PMF.monad_bind_eq_bind] at hcomp
  rw [← hcomp, ← hsim, PMF.bind_map]
  rfl

private lemma mem_support_histAnswer_inv (q : PermQuery (R × C)) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h))
    (hp : h.Pairwise (fun a b => a.input ≠ b.input))
    {a : R × C} {h' : Hist R C} (hmem : (a, h') ∈ (histAnswer q h).support) :
    IsPartialBijection (Hist.toCache h') ∧
      h'.Pairwise (fun u v => u.input ≠ v.input) ∧
      h'.length ≤ h.length + 1 ∧
      (∀ e ∈ Hist.toCache h, e ∈ Hist.toCache h') := by
  cases q with
  | forward x =>
    simp only [histAnswer] at hmem
    cases hx : (Hist.toCache h).lookup x with
    | some y =>
      rw [hx] at hmem
      supp_cases hmem
      exact ⟨hb, hp, Nat.le_succ _, fun _ he => he⟩
    | none =>
      have hne := hb.unusedRange_nonempty hx
      simp only [hx, hne, ↓reduceDIte] at hmem
      supp_cases hmem [PMF.mem_support_uniformOfFinset_iff]
      rename_i y hy
      refine ⟨hb.cons_of_lookup_eq_none hx (mem_unusedRange_iff.mp hy), ?_, le_rfl,
        fun _ he => List.mem_cons_of_mem _ he⟩
      refine List.pairwise_cons.mpr ⟨fun e he hEq => ?_, hp⟩
      exact lookup_eq_none_iff.mp hx (e.input, e.output)
        (List.mem_map.mpr ⟨e, he, rfl⟩) hEq.symm
  | inverse y =>
    simp only [histAnswer] at hmem
    cases hy : invLookup (Hist.toCache h) y with
    | some x =>
      rw [hy] at hmem
      supp_cases hmem
      exact ⟨hb, hp, Nat.le_succ _, fun _ he => he⟩
    | none =>
      have hne := hb.unusedDomain_nonempty hy
      simp only [hy, hne, ↓reduceDIte] at hmem
      supp_cases hmem [PMF.mem_support_uniformOfFinset_iff]
      rename_i x hx
      have hx' := mem_unusedDomain_iff.mp hx
      refine ⟨hb.cons_of_lookup_eq_none hx' hy, ?_, le_rfl,
        fun _ he => List.mem_cons_of_mem _ he⟩
      refine List.pairwise_cons.mpr ⟨fun e he hEq => ?_, hp⟩
      exact lookup_eq_none_iff.mp hx' (e.input, e.output)
        (List.mem_map.mpr ⟨e, he, rfl⟩) hEq.symm

private lemma run_interpret_histAnswer_inv {β : Type}
    (program : OracleComp (PermOracleSpec (R × C)) β) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h))
    (hp : h.Pairwise (fun a b => a.input ≠ b.input))
    {res : β} {h' : Hist R C}
    (hmem : (res, h') ∈ ((OracleComp.interpret histAnswer program).run h).support) :
    IsPartialBijection (Hist.toCache h') ∧
      h'.Pairwise (fun u v => u.input ≠ v.input) ∧
      (∀ e ∈ Hist.toCache h, e ∈ Hist.toCache h') := by
  induction program using OracleComp.induction generalizing h with
  | pure b =>
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact ⟨hb, hp, fun _ he => he⟩
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, run_interpret_bind, run_interpret_query,
      Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨a, h₁⟩, hstep, hcont⟩
    obtain ⟨hb₁, hp₁, _, hsub₁⟩ := mem_support_histAnswer_inv q h hb hp hstep
    obtain ⟨hb₂, hp₂, hsub₂⟩ := ih a h₁ hb₁ hp₁ hcont
    exact ⟨hb₂, hp₂, fun e he => hsub₂ e (hsub₁ e he)⟩

private lemma histAnswer_forward_mem_cache (x : R × C) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h))
    {y : R × C} {h' : Hist R C} (hmem : (y, h') ∈ (histAnswer (.forward x) h).support) :
    (x, y) ∈ Hist.toCache h' := by
  simp only [histAnswer] at hmem
  cases hx : (Hist.toCache h).lookup x with
  | some y₀ =>
    rw [hx] at hmem
    supp_cases hmem
    exact mem_of_lookup_eq_some hx
  | none =>
    have hne := hb.unusedRange_nonempty hx
    simp only [hx, hne, ↓reduceDIte] at hmem
    supp_cases hmem [PMF.mem_support_uniformOfFinset_iff]
    exact List.mem_cons_self

end LazyHist

/-! ### Oracle-level sponge absorption and post-evaluating wrapper -/

section AbsorbOracle

variable {R C : Type} [AddGroup R]

/-- Evaluate `ms.foldl (absorbStep P) y` using forward queries to `PermOracleSpec (R × C)`. -/
def absorbQueryFrom (y : R × C) : List R → OracleComp (PermOracleSpec (R × C)) (R × C)
  | [] => pure y
  | m :: ms => do
    let y' ← OracleComp.query (spec := PermOracleSpec (R × C)) (.forward (y.1 + m, y.2))
    absorbQueryFrom y' ms

theorem isQueryBounded_absorbQueryFrom (y : R × C) (ms : List R) :
    IsQueryBounded (absorbQueryFrom y ms) ms.length := by
  induction ms generalizing y with
  | nil => exact IsCostBounded.pure y 0
  | cons m ms ih =>
    change IsQueryBounded
      (OracleComp.query (spec := PermOracleSpec (R × C)) (.forward (y.1 + m, y.2)) >>=
        fun y' => absorbQueryFrom y' ms) (ms.length + 1)
    simpa [Nat.add_comm] using
      (IsCostBounded.query (spec := PermOracleSpec (R × C)) (.forward (y.1 + m, y.2))).bind ih

theorem interpret_evalPerm_absorbQueryFrom (π : Equiv.Perm (R × C)) (y : R × C) (ms : List R) :
    OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) (absorbQueryFrom y ms) =
      PMF.pure (ms.foldl (absorbStep π) y) := by
  induction ms generalizing y with
  | nil => simp [absorbQueryFrom]
  | cons m ms ih =>
    change ((PMF.pure (π (y.1 + m, y.2))).bind fun y' =>
      OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) (absorbQueryFrom y' ms)) = _
    rw [PMF.pure_bind, ih]
    rfl

variable [Zero C]

/-- Evaluate `absorb P ms` using forward queries to `PermOracleSpec (R × C)`. -/
def absorbQuery (ms : List R) : OracleComp (PermOracleSpec (R × C)) (R × C) :=
  absorbQueryFrom 0 ms

/-- Run a block-collision adversary `A` and then evaluate `absorb` on both output block sequences
via forward queries, returning the original pair `(ms₁, ms₂)`. -/
def withAbsorbEval (A : OracleComp (PermOracleSpec (R × C)) (List R × List R)) :
    OracleComp (PermOracleSpec (R × C)) (List R × List R) := do
  let (ms₁, ms₂) ← A
  let _ ← absorbQuery ms₁
  let _ ← absorbQuery ms₂
  return (ms₁, ms₂)

/-- `absorbQuery ms` makes at most `ms.length` oracle queries. -/
theorem isQueryBounded_absorbQuery (ms : List R) :
    IsQueryBounded (absorbQuery (C := C) ms) ms.length :=
  isQueryBounded_absorbQueryFrom (C := C) 0 ms

/-- If `A` makes at most `qA` queries and every output pair `(ms₁, ms₂)` in `A` has total block
length `ms₁.length + ms₂.length ≤ L`, then `withAbsorbEval A` makes at most `qA + L` queries. -/
theorem isQueryBounded_withAbsorbEval_of_length_le
    {A : OracleComp (PermOracleSpec (R × C)) (List R × List R)} {qA L : ℕ}
    (hA : IsQueryBounded A qA)
    (hL : ∀ ms₁ ms₂ : List R, ms₁.length + ms₂.length ≤ L) :
    IsQueryBounded (withAbsorbEval A) (qA + L) := by
  unfold withAbsorbEval
  refine hA.bind fun ⟨ms₁, ms₂⟩ => ?_
  have h1 := isQueryBounded_absorbQuery (C := C) ms₁
  have h2 := isQueryBounded_absorbQuery (C := C) ms₂
  exact (h1.bind fun _ => h2.bind fun _ => IsCostBounded.pure (ms₁, ms₂) 0).mono (hL ms₁ ms₂)

/-- Evaluating `withAbsorbEval A` against any fixed permutation `π` has the exact same output
distribution as evaluating `A` directly. -/
theorem interpret_evalPerm_withAbsorbEval (π : Equiv.Perm (R × C))
    (A : OracleComp (PermOracleSpec (R × C)) (List R × List R)) :
    OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) (withAbsorbEval A) =
      OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) A := by
  unfold withAbsorbEval
  simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, absorbQuery,
    interpret_evalPerm_absorbQueryFrom, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.pure_bind, Prod.mk.eta, PMF.bind_pure]

variable [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [Nonempty R] [Nonempty C]

omit [Zero C] in
private lemma absorbQueryFrom_mem_cache (y : R × C) (ms : List R) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h))
    (hp : h.Pairwise (fun a b => a.input ≠ b.input))
    {yEnd : R × C} {h' : Hist R C}
    (hmem : (yEnd, h') ∈ ((OracleComp.interpret histAnswer (absorbQueryFrom y ms)).run h).support) :
    ∀ π : Equiv.Perm (R × C), AgreesWith (Hist.toCache h') π →
      yEnd = ms.foldl (absorbStep π) y ∧
      ∀ a m b, ms = a ++ m :: b →
        ∃ y', (((a.foldl (absorbStep π) y).1 + m, (a.foldl (absorbStep π) y).2), y') ∈
          Hist.toCache h' := by
  induction ms generalizing y h with
  | nil =>
    simp only [absorbQueryFrom, run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    intro π _
    exact ⟨rfl, fun a m b hnil => absurd hnil (by simp)⟩
  | cons m₀ ms ih =>
    change (yEnd, h') ∈
      ((histAnswer (.forward (y.1 + m₀, y.2)) h).bind fun p =>
        (OracleComp.interpret histAnswer (absorbQueryFrom p.1 ms)).run p.2).support at hmem
    supp_cases hmem with ⟨⟨y₁, h₁⟩, hstep, hcont⟩
    obtain ⟨hb₁, hp₁, _, _⟩ := mem_support_histAnswer_inv (.forward (y.1 + m₀, y.2)) h hb hp hstep
    obtain ⟨_, _, hsub⟩ := run_interpret_histAnswer_inv (absorbQueryFrom y₁ ms) h₁ hb₁ hp₁ hcont
    have hmem₁ := hsub _ (histAnswer_forward_mem_cache (y.1 + m₀, y.2) h hb hstep)
    intro π hπ
    have hy₁ : y₁ = π (y.1 + m₀, y.2) := (hπ _ hmem₁).symm
    obtain ⟨hyEnd, hcov⟩ := ih y₁ h₁ hb₁ hp₁ hcont π hπ
    refine ⟨by simpa [List.foldl_cons, absorbStep, hy₁] using hyEnd, fun a m b heq => ?_⟩
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      exact ⟨y₁, hmem₁⟩
    | cons m' a' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      simpa [List.foldl_cons, absorbStep, hy₁] using hcov a' m b htail

private lemma withAbsorbEval_mem_cache
    (A : OracleComp (PermOracleSpec (R × C)) (List R × List R))
    {ms₁ ms₂ : List R} {h' : Hist R C}
    (hmem : ((ms₁, ms₂), h') ∈
      ((OracleComp.interpret histAnswer (withAbsorbEval A)).run []).support)
    {π : Equiv.Perm (R × C)} (hπ : AgreesWith (Hist.toCache h') π) :
    (∀ x, IsInput π ms₁ x → ∃ y, (x, y) ∈ Hist.toCache h') ∧
      (∀ x, IsInput π ms₂ x → ∃ y, (x, y) ∈ Hist.toCache h') := by
  unfold withAbsorbEval at hmem
  simp only [run_interpret_bind, Probability.PMF.monad_bind_eq_bind,
    PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨⟨ms₁', ms₂'⟩, hA⟩, hmA, ⟨_, h₁⟩, hm₁, ⟨_, h₂⟩, hm₂, hret⟩
  simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hret
  rcases hret with ⟨⟨rfl, rfl⟩, rfl⟩
  obtain ⟨hbA, hpA, _⟩ :=
    run_interpret_histAnswer_inv A [] isPartialBijection_nil List.Pairwise.nil hmA
  obtain ⟨hb₁, hp₁, _⟩ := run_interpret_histAnswer_inv (absorbQuery ms₁) hA hbA hpA hm₁
  obtain ⟨_, _, hsub₂⟩ := run_interpret_histAnswer_inv (absorbQuery ms₂) h₁ hb₁ hp₁ hm₂
  have hπ₁ : AgreesWith (Hist.toCache h₁) π := fun e he => hπ e (hsub₂ e he)
  have hc₁ := (absorbQueryFrom_mem_cache 0 ms₁ hA hbA hpA hm₁ π hπ₁).2
  have hc₂ := (absorbQueryFrom_mem_cache 0 ms₂ h₁ hb₁ hp₁ hm₂ π hπ).2
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with ⟨a, m, b, rfl, rfl⟩
    obtain ⟨y, hy⟩ := hc₁ a m b rfl
    exact ⟨y, hsub₂ _ hy⟩
  · rcases hx with ⟨a, m, b, rfl, rfl⟩
    exact hc₂ a m b rfl

end AbsorbOracle

/-! ### Deterministic Claim 7.8 for bidirectional (forward + inverse) queries -/

section Claim78

variable {R C O : Type}

private lemma exists_split_of_mem_of_ne {α : Type*} {l : List α} {p : α → α → Prop}
    (hp : l.Pairwise p) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    (∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ b ∈ l₂) ∨ (∃ l₁ l₂, l = l₁ ++ b :: l₂ ∧ a ∈ l₂) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hp with ⟨_, hxs⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl ⟨[], xs, rfl, hb'⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr ⟨[], xs, rfl, ha'⟩
      · rcases ih hxs ha' hb' with ⟨l₁, l₂, rfl, hmem⟩ | ⟨l₁, l₂, rfl, hmem⟩
        · exact Or.inl ⟨x :: l₁, l₂, rfl, hmem⟩
        · exact Or.inr ⟨x :: l₁, l₂, rfl, hmem⟩

private lemma mem_hist_of_mem_toCache {h : Hist R C} {π : Equiv.Perm (R × C)}
    (hπ : AgreesWith (Hist.toCache h) π) {x y : R × C} (hmem : (x, y) ∈ Hist.toCache h) :
    ∃ isFwd : Bool, HistEntry.mk isFwd x (π x) ∈ h := by
  rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
  have hxe : e.input = x := congrArg Prod.fst heq
  have hye : e.output = π x := by
    have := hπ (e.input, e.output) (List.mem_map.mpr ⟨e, he, rfl⟩)
    rw [hxe] at this
    exact this.symm
  exact ⟨e.isFwd, by cases e; simp_all⟩

variable [Zero C] [DecidableEq C] [DecidableEq O]

private lemma stepBad_eq_false_of_isGoodHist_split (out : R × C → O) {h h₁ h₂ : Hist R C}
    {e : HistEntry R C} (hgood : isGoodHist out h = true) (hsplit : h = h₁ ++ e :: h₂) :
    stepBad out h₂ e = false := by
  subst hsplit
  induction h₁ with
  | nil =>
    simp only [List.nil_append, isGoodHist_cons, Bool.and_eq_true, Bool.not_eq_true'] at hgood
    exact hgood.1
  | cons x xs ih =>
    simp only [List.cons_append, isGoodHist_cons, Bool.and_eq_true] at hgood
    exact ih hgood.2

private lemma stepBad_fwd_false_facts {out : R × C → O} {h₂ : Hist R C} {x y : R × C}
    (hb : stepBad out h₂ ⟨true, x, y⟩ = false) :
    y.2 ≠ 0 ∧ ∀ prev ∈ h₂, y.2 ≠ prev.output.2 ∧ y.2 ≠ prev.input.2 ∧ out y ≠ out prev.output := by
  simp only [stepBad, ↓reduceIte, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_false] at hb
  refine ⟨hb.1, fun prev hprev => ?_⟩
  have hp := hb.2 prev hprev
  simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

private lemma stepBad_inv_false_facts {out : R × C → O} {h₂ : Hist R C} {x y : R × C}
    (hb : stepBad out h₂ ⟨false, x, y⟩ = false) :
    x.2 ≠ 0 ∧ ∀ prev ∈ h₂, x.2 ≠ prev.output.2 := by
  simp only [stepBad, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, List.any_eq_false] at hb
  refine ⟨hb.1, fun prev hprev => ?_⟩
  simpa only [decide_eq_true_eq] using hb.2 prev hprev

variable [AddGroup R]

private lemma step_input_ne_prev_of_isGoodHist (out : R × C → O) {h : Hist R C}
    {π : Equiv.Perm (R × C)} (hgood : isGoodHist out h = true) {a₀ : List R} {m₀ m : R}
    (he₀Mem : HistEntry.mk true ((absorb π a₀).1 + m₀, (absorb π a₀).2)
      (π ((absorb π a₀).1 + m₀, (absorb π a₀).2)) ∈ h)
    (he₀Prev : ∀ a₀₀ m₀₀, a₀ = a₀₀ ++ [m₀₀] →
      let x₀ := ((absorb π a₀).1 + m₀, (absorb π a₀).2)
      let x₀₀ := ((absorb π a₀₀).1 + m₀₀, (absorb π a₀₀).2)
      ∃ h₁ h₂, h = h₁ ++ HistEntry.mk true x₀ (π x₀) :: h₂ ∧
        HistEntry.mk true x₀₀ (π x₀₀) ∈ h₂) :
    ((absorb π (a₀ ++ [m₀])).1 + m, (absorb π (a₀ ++ [m₀])).2) ≠
      ((absorb π a₀).1 + m₀, (absorb π a₀).2) := by
  intro hxEq
  set x₀ : R × C := ((absorb π a₀).1 + m₀, (absorb π a₀).2)
  have hx_cap : ((absorb π (a₀ ++ [m₀])).1 + m, (absorb π (a₀ ++ [m₀])).2).2 = (π x₀).2 := by
    simp [x₀, absorb_concat]
  rcases List.append_of_mem he₀Mem with ⟨h₁, h₂, hsp⟩
  have hfacts := stepBad_fwd_false_facts (stepBad_eq_false_of_isGoodHist_split out hgood hsp)
  obtain rfl | ⟨a₀₀, m₀₀, rfl⟩ := List.eq_nil_or_concat a₀
  · exact hfacts.1 (by rw [← hx_cap, hxEq]; rfl)
  · rw [List.concat_eq_append] at *
    obtain ⟨h₁', h₂', hsp', hmem₀₀⟩ := he₀Prev a₀₀ m₀₀ rfl
    have hfacts' := stepBad_fwd_false_facts (stepBad_eq_false_of_isGoodHist_split out hgood hsp')
    have hcap₀ : x₀.2 = (π ((absorb π a₀₀).1 + m₀₀, (absorb π a₀₀).2)).2 := by
      simp [x₀, absorb_concat]
    exact (hfacts'.2 _ hmem₀₀).1 (by rw [← hx_cap, hxEq, hcap₀])

private lemma isInput_mem_fwd_of_isGoodHist (out : R × C → O) {h : Hist R C}
    {π : Equiv.Perm (R × C)} (hπ : AgreesWith (Hist.toCache h) π)
    (hp : h.Pairwise (fun a b => a.input ≠ b.input))
    (hgood : isGoodHist out h = true) :
    ∀ ms : List R, (∀ x, IsInput π ms x → ∃ y, (x, y) ∈ Hist.toCache h) →
      ∀ a m, ms = a ++ [m] →
        let x := ((absorb π a).1 + m, (absorb π a).2)
        HistEntry.mk true x (π x) ∈ h ∧
        ∀ a₀ m₀, a = a₀ ++ [m₀] →
          let x₀ := ((absorb π a₀).1 + m₀, (absorb π a₀).2)
          ∃ h₁ h₂, h = h₁ ++ HistEntry.mk true x (π x) :: h₂ ∧
            HistEntry.mk true x₀ (π x₀) ∈ h₂ := by
  intro ms
  induction ms using List.reverseRecOn with
  | nil => intro _ a m heq; exact absurd heq (by simp)
  | append_singleton a m ih =>
    intro hcov a' m' heq
    rcases List.append_inj_left' heq rfl with rfl
    have hmeq : m = m' := by simpa using List.append_inj_right' heq rfl
    subst hmeq
    dsimp only
    set x : R × C := ((absorb π a).1 + m, (absorb π a).2)
    obtain ⟨y, hy⟩ := hcov x (isInput_concat π a m)
    obtain ⟨isFwd, heMem⟩ := mem_hist_of_mem_toCache hπ hy
    obtain rfl | ⟨a₀, m₀, rfl⟩ := List.eq_nil_or_concat a
    · rcases List.append_of_mem heMem with ⟨h₁, h₂, hsp⟩
      have hbad := stepBad_eq_false_of_isGoodHist_split out hgood hsp
      cases isFwd with
      | true => exact ⟨heMem, fun a₀ m₀ hnil => absurd hnil (by simp)⟩
      | false =>
        have hx0 : x.2 = 0 := rfl
        exact absurd hx0 (stepBad_inv_false_facts hbad).1
    · rw [List.concat_eq_append] at *
      have hcov_a : ∀ z, IsInput π (a₀ ++ [m₀]) z → ∃ y', (z, y') ∈ Hist.toCache h :=
        fun z hz => hcov z (hz.append_right [m])
      obtain ⟨he₀Mem, he₀Prev⟩ := ih hcov_a a₀ m₀ rfl
      set x₀ : R × C := ((absorb π a₀).1 + m₀, (absorb π a₀).2)
      have hx_cap : x.2 = (π x₀).2 := by simp [x, x₀, absorb_concat]
      have hxne : x ≠ x₀ := by
        simpa only [x, x₀, List.concat_eq_append] using
          step_input_ne_prev_of_isGoodHist out hgood he₀Mem he₀Prev (m := m)
      have hneEntry : HistEntry.mk isFwd x (π x) ≠ HistEntry.mk true x₀ (π x₀) :=
        fun hEq => hxne (congrArg HistEntry.input hEq)
      rcases exists_split_of_mem_of_ne hp heMem he₀Mem hneEntry with
        ⟨h₁, h₂, hsp, hmem₂⟩ | ⟨h₁, h₂, hsp, hmem₂⟩
      · have hbad := stepBad_eq_false_of_isGoodHist_split out hgood hsp
        cases isFwd with
        | false => exact absurd hx_cap ((stepBad_inv_false_facts hbad).2 _ hmem₂)
        | true =>
          refine ⟨heMem, fun a₀' m₀' hEq => ?_⟩
          rcases List.append_inj_left' hEq rfl with rfl
          have hm' : m₀ = m₀' := by simpa using List.append_inj_right' hEq rfl
          subst hm'
          exact ⟨h₁, h₂, hsp, hmem₂⟩
      · have hfacts := stepBad_fwd_false_facts (stepBad_eq_false_of_isGoodHist_split out hgood hsp)
        exact absurd hx_cap.symm (hfacts.2 _ hmem₂).2.1

private lemma isInput_mem_fwd_all (out : R × C → O) {h : Hist R C}
    {π : Equiv.Perm (R × C)} (hπ : AgreesWith (Hist.toCache h) π)
    (hp : h.Pairwise (fun a b => a.input ≠ b.input))
    (hgood : isGoodHist out h = true) {ms : List R}
    (hcov : ∀ x, IsInput π ms x → ∃ y, (x, y) ∈ Hist.toCache h)
    {x : R × C} (hx : IsInput π ms x) :
    HistEntry.mk true x (π x) ∈ h := by
  rcases hx with ⟨a, m, b, rfl, rfl⟩
  have hcov' : ∀ z, IsInput π (a ++ [m]) z → ∃ y, (z, y) ∈ Hist.toCache h := by
    intro z hz
    have hmem : IsInput π (a ++ m :: b) z := by
      simpa [List.append_assoc] using hz.append_right b
    exact hcov z hmem
  exact (isInput_mem_fwd_of_isGoodHist out hπ hp hgood (a ++ [m]) hcov' a m rfl).1

/-- **Claim 7.8 for bidirectional (forward + inverse) queries** ([KatzLindell2020], Section 7.3.3):
if a partial-bijection history `h` agrees with `π`, has pairwise-distinct inputs, and covers all
`Sponge.IsInput` queries of two distinct nonempty block sequences `ms₁ ≠ ms₂` with
`out (absorb π ms₁) = out (absorb π ms₂)`, then `isGoodHist out h = false`. -/
theorem not_isGoodHist_of_out_eq (out : R × C → O) {h : Hist R C}
    {π : Equiv.Perm (R × C)} (hπ : AgreesWith (Hist.toCache h) π)
    (hp : h.Pairwise (fun a b => a.input ≠ b.input))
    {ms₁ ms₂ : List R} (hms₁ : ms₁ ≠ []) (hms₂ : ms₂ ≠ []) (hne : ms₁ ≠ ms₂)
    (hcov₁ : ∀ x, IsInput π ms₁ x → ∃ y, (x, y) ∈ Hist.toCache h)
    (hcov₂ : ∀ x, IsInput π ms₂ x → ∃ y, (x, y) ∈ Hist.toCache h)
    (hout : out (absorb π ms₁) = out (absorb π ms₂)) :
    isGoodHist out h = false := by
  by_contra hgood
  have hg : isGoodHist out h = true := by simpa using hgood
  have hfwd : ∀ x, (IsInput π ms₁ x ∨ IsInput π ms₂ x) → HistEntry.mk true x (π x) ∈ h :=
    fun x hx => hx.elim (isInput_mem_fwd_all out hπ hp hg hcov₁)
      (isInput_mem_fwd_all out hπ hp hg hcov₂)
  have hpair : ∀ x x' : R × C, HistEntry.mk true x (π x) ∈ h → HistEntry.mk true x' (π x') ∈ h →
      x ≠ x' → (π x).2 ≠ (π x').2 ∧ out (π x) ≠ out (π x') := by
    intro x x' hx hx' hxx'
    have hneE : HistEntry.mk true x (π x) ≠ HistEntry.mk true x' (π x') :=
      fun hE => hxx' (congrArg HistEntry.input hE)
    rcases exists_split_of_mem_of_ne hp hx hx' hneE with ⟨_, _, hsp, hm⟩ | ⟨_, _, hsp, hm⟩
    · have hf := (stepBad_fwd_false_facts (stepBad_eq_false_of_isGoodHist_split out hg hsp)).2 _ hm
      exact ⟨hf.1, hf.2.2⟩
    · have hf := (stepBad_fwd_false_facts (stepBad_eq_false_of_isGoodHist_split out hg hsp)).2 _ hm
      exact ⟨hf.1.symm, hf.2.2.symm⟩
  rcases badEvent_of_out_eq π out hms₁ hms₂ hne hout with
    ⟨x, x', hx, hx', hxx', heq⟩ | ⟨x, hx, h0⟩ | ⟨x, x', hx, hx', hxx', heq⟩
  · exact (hpair x x' (hfwd x hx) (hfwd x' hx') hxx').2 heq
  · rcases List.append_of_mem (hfwd x hx) with ⟨_, _, hsp⟩
    exact (stepBad_fwd_false_facts (stepBad_eq_false_of_isGoodHist_split out hg hsp)).1 h0
  · exact (hpair x x' (hfwd x hx) (hfwd x' hx') hxx').1 heq

end Claim78

/-! ### Probabilistic Claim 7.9 and Theorem 7.7 on finite groups -/

section Claim79

private lemma card_filter_snd_eq {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] (c₀ : C) :
    (Finset.univ.filter fun y : R × C => y.2 = c₀).card = Fintype.card R := by
  classical
  have heq : (Finset.univ.filter fun y : R × C => y.2 = c₀) =
      Finset.univ.image (fun r : R => (r, c₀)) := by
    ext ⟨r, c⟩
    simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]

private lemma card_filter_or_le {α : Type*} [Fintype α] (p q : α → Bool) :
    (Finset.univ.filter fun x : α => (p x || q x) = true).card ≤
      (Finset.univ.filter fun x : α => p x = true).card +
      (Finset.univ.filter fun x : α => q x = true).card := by
  classical
  have hsub : (Finset.univ.filter fun x : α => (p x || q x) = true) ⊆
      (Finset.univ.filter fun x : α => p x = true) ∪
      (Finset.univ.filter fun x : α => q x = true) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
      Finset.mem_union] at hx ⊢
    exact hx
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma card_stepBad_fwd_le {R C O : Type} [Zero C] [Fintype R] [Fintype C]
    [DecidableEq C] [DecidableEq O] (out : R × C → O) {fiberBound : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    (h : Hist R C) (x : R × C) :
    (Finset.univ.filter fun y : R × C => stepBad out h ⟨true, x, y⟩ = true).card ≤
      h.length * (2 * Fintype.card R + fiberBound) + Fintype.card R := by
  have hany : ∀ l : Hist R C,
      (Finset.univ.filter fun y : R × C =>
        (l.any fun prev =>
          decide (y.2 = prev.output.2) || decide (y.2 = prev.input.2) ||
          decide (out y = out prev.output)) = true).card ≤
      l.length * (2 * Fintype.card R + fiberBound) := by
    intro l
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.any_cons, List.length_cons]
      refine (card_filter_or_le _ _).trans ?_
      have he1 := card_filter_or_le
        (fun y : R × C => decide (y.2 = e.output.2) || decide (y.2 = e.input.2))
        (fun y : R × C => decide (out y = out e.output))
      have he2 := card_filter_or_le
        (fun y : R × C => decide (y.2 = e.output.2))
        (fun y : R × C => decide (y.2 = e.input.2))
      have hc1 : (Finset.univ.filter fun y : R × C => decide (y.2 = e.output.2) = true).card =
          Fintype.card R := by simpa only [decide_eq_true_eq] using card_filter_snd_eq e.output.2
      have hc2 : (Finset.univ.filter fun y : R × C => decide (y.2 = e.input.2) = true).card =
          Fintype.card R := by simpa only [decide_eq_true_eq] using card_filter_snd_eq e.input.2
      have hc3 : (Finset.univ.filter fun y : R × C => decide (out y = out e.output) = true).card ≤
          fiberBound := by simpa only [decide_eq_true_eq] using hfiber (out e.output)
      have he : (Finset.univ.filter fun y : R × C =>
          (decide (y.2 = e.output.2) || decide (y.2 = e.input.2) ||
            decide (out y = out e.output)) = true).card ≤
          2 * Fintype.card R + fiberBound := by omega
      rw [Nat.add_mul, one_mul]
      omega
  unfold stepBad
  simp only [↓reduceIte]
  refine (card_filter_or_le _ _).trans ?_
  have h0 : (Finset.univ.filter fun y : R × C => decide (y.2 = 0) = true).card =
      Fintype.card R := by
    simpa only [decide_eq_true_eq] using card_filter_snd_eq (0 : C)
  have h1 := hany h
  omega

private lemma card_stepBad_inv_le {R C O : Type} [Zero C] [Fintype R] [Fintype C]
    [DecidableEq C] [DecidableEq O] (out : R × C → O) (h : Hist R C) (y : R × C) :
    (Finset.univ.filter fun x : R × C => stepBad out h ⟨false, x, y⟩ = true).card ≤
      h.length * Fintype.card R + Fintype.card R := by
  have hany : ∀ l : Hist R C,
      (Finset.univ.filter fun x : R × C =>
        (l.any fun prev => decide (x.2 = prev.output.2)) = true).card ≤
      l.length * Fintype.card R := by
    intro l
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.any_cons, List.length_cons]
      refine (card_filter_or_le _ _).trans ?_
      have hc : (Finset.univ.filter fun x : R × C => decide (x.2 = e.output.2) = true).card =
          Fintype.card R := by simpa only [decide_eq_true_eq] using card_filter_snd_eq e.output.2
      rw [Nat.add_mul, one_mul]
      omega
  unfold stepBad
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (card_filter_or_le _ _).trans ?_
  have h0 : (Finset.univ.filter fun x : R × C => decide (x.2 = 0) = true).card =
      Fintype.card R := by
    simpa only [decide_eq_true_eq] using card_filter_snd_eq (0 : C)
  have h1 := hany h
  omega

private lemma toOuterMeasure_uniformOfFinset_filter_le {α : Type*} [Fintype α]
    (s : Finset α) (hs : s.Nonempty) (p : α → Bool) {M D : ℕ}
    (hM : (Finset.univ.filter fun a : α => p a = true).card ≤ M)
    (hcard : D ≤ s.card) :
    (PMF.uniformOfFinset s hs).toOuterMeasure {a | p a = true} ≤ (M : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹ := by
  classical
  rw [Probability.PMF.toOuterMeasure_uniformOfFinset]
  have hsub : (s.filter fun a => a ∈ {x | p x = true}).card ≤ M :=
    (Finset.card_le_card fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at ha ⊢
      exact ha.2).trans hM
  have hinv : (s.card : ℝ≥0∞)⁻¹ ≤ (D : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hcard)
  exact mul_le_mul' (Nat.cast_le.mpr hsub) hinv

private lemma toOuterMeasure_uniformMiss_bad_le {R C O : Type} [Zero C] [Fintype R] [Fintype C]
    [DecidableEq C] [DecidableEq O] (out : R × C → O) (h : Hist R C)
    (hgood : isGoodHist out h = true) {s : Finset (R × C)} (hs : s.Nonempty)
    (mkEntry : R × C → HistEntry R C) {M Q : ℕ}
    (hM : (Finset.univ.filter fun z : R × C => stepBad out h (mkEntry z) = true).card ≤ M)
    (hge : Fintype.card (R × C) - (Hist.toCache h).length ≤ s.card) (hlen : h.length ≤ Q) :
    ((PMF.uniformOfFinset s hs).map fun z => (z, mkEntry z :: h)).toOuterMeasure
        {p | isGoodHist out p.2 = false} ≤
      (M : ℝ≥0∞) * ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_map_apply]
  have hset : (fun z => (z, mkEntry z :: h)) ⁻¹' {p | isGoodHist out p.2 = false} =
      {z | stepBad out h (mkEntry z) = true} := by
    ext z; simp [hgood]
  rw [hset]
  have hcard : Fintype.card R * Fintype.card C - Q ≤ s.card := by
    rw [Fintype.card_prod, Hist.length_toCache] at hge
    omega
  exact toOuterMeasure_uniformOfFinset_filter_le s hs _ hM hcard

variable {R C O : Type} [AddGroup R] [Zero C] [Fintype R] [Fintype C] [DecidableEq R]
  [DecidableEq C] [Nonempty C] [DecidableEq O]

private lemma toOuterMeasure_histAnswer_bad_le (out : R × C → O) {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    (q : PermQuery (R × C)) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h)) (hgood : isGoodHist out h = true)
    (hlen : h.length ≤ Q) :
    (histAnswer q h).toOuterMeasure {p | isGoodHist out p.2 = false} ≤
      ((h.length * (2 * Fintype.card R + fiberBound) + Fintype.card R : ℕ) : ℝ≥0∞) *
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  cases q with
  | forward x =>
    simp only [histAnswer]
    cases hx : (Hist.toCache h).lookup x with
    | some y =>
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hgood, Bool.true_eq_false,
        ↓reduceIte]
      exact zero_le
    | none =>
      have hne := hb.unusedRange_nonempty hx
      simp only [hne, ↓reduceDIte]
      exact toOuterMeasure_uniformMiss_bad_le out h hgood hne (fun y => ⟨true, x, y⟩)
        (card_stepBad_fwd_le out hfiber h x) (card_unusedRange_ge _) hlen
  | inverse y =>
    simp only [histAnswer]
    cases hy : invLookup (Hist.toCache h) y with
    | some x =>
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hgood, Bool.true_eq_false,
        ↓reduceIte]
      exact zero_le
    | none =>
      have hne := hb.unusedDomain_nonempty hy
      simp only [hne, ↓reduceDIte]
      have hM : (Finset.univ.filter fun x : R × C => stepBad out h ⟨false, x, y⟩ = true).card ≤
          h.length * (2 * Fintype.card R + fiberBound) + Fintype.card R := by
        have hinv := card_stepBad_inv_le out h y
        have : h.length * Fintype.card R ≤ h.length * (2 * Fintype.card R + fiberBound) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact toOuterMeasure_uniformMiss_bad_le out h hgood hne (fun x => ⟨false, x, y⟩)
        hM (card_unusedDomain_ge _) hlen

private lemma toOuterMeasure_not_isGoodHist_aux {β : Type} (out : R × C → O)
    {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    {program : OracleComp (PermOracleSpec (R × C)) β} {n : ℕ}
    (hn : IsQueryBounded program n) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h)) (hp : h.Pairwise (fun a b => a.input ≠ b.input))
    (hgood : isGoodHist out h = true) (hlen : h.length + n ≤ Q) :
    ((OracleComp.interpret histAnswer program).run h).toOuterMeasure
        {x | isGoodHist out x.2 = false} ≤
      (((n * h.length + n.choose 2) * (2 * Fintype.card R + fiberBound) +
          n * Fintype.card R : ℕ) : ℝ≥0∞) *
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  induction hn generalizing h with
  | pure b n =>
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hgood, Bool.true_eq_false, ↓reduceIte]
    exact zero_le
  | liftBind q cont a _ ih =>
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    set A := 2 * Fintype.card R + fiberBound
    set D : ℝ≥0∞ := ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹
    set K : ℝ≥0∞ := (((a * (h.length + 1) + a.choose 2) * A + a * Fintype.card R : ℕ) : ℝ≥0∞) * D
    have hstep := toOuterMeasure_histAnswer_bad_le (Q := Q) out hfiber q h hb hgood (by omega)
    have hbind : ((histAnswer q h).bind fun y =>
        (OracleComp.interpret histAnswer (cont y.1)).run y.2).toOuterMeasure
          {x | isGoodHist out x.2 = false} ≤
        (histAnswer q h).toOuterMeasure {y | isGoodHist out y.2 = false} + K := by
      refine Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ K fun y hmem hy => ?_
      have hygood : isGoodHist out y.2 = true := by simpa using hy
      obtain ⟨hb', hp', hlen', _⟩ := mem_support_histAnswer_inv q h hb hp hmem
      refine (ih y.1 y.2 hb' hp' hygood (by omega)).trans ?_
      dsimp only [K, A, D]
      gcongr
    have hchoose : (a + 1).choose 2 = a.choose 2 + a := by
      rw [Nat.choose_succ_succ' a 1, Nat.choose_one_right, add_comm]
    have hnat : (h.length * A + Fintype.card R) +
        ((a * (h.length + 1) + a.choose 2) * A + a * Fintype.card R) =
        ((a + 1) * h.length + (a + 1).choose 2) * A + (a + 1) * Fintype.card R := by
      rw [hchoose]; ring
    calc _ ≤ _ := hbind
      _ ≤ ((h.length * A + Fintype.card R : ℕ) : ℝ≥0∞) * D + K := add_le_add hstep le_rfl
      _ = (((a + 1) * h.length + (a + 1).choose 2) * A + (a + 1) * Fintype.card R : ℕ) * D := by
        dsimp only [K]
        rw [← add_mul, ← Nat.cast_add, hnat]

/-- **Claim 7.9 (exact without-replacement bad-event bound)** ([KatzLindell2020], Section 7.3.3):
starting from an empty history, any `Q`-query adaptive bidirectional program triggers
`isGoodHist out h' = false` with probability at most
`(Q ^ 2 * |R| + Q.choose 2 * fiberBound) * (|R| * |C| - Q)⁻¹` in `ℝ≥0∞`. -/
theorem toOuterMeasure_not_isGoodHist_le {β : Type} (out : R × C → O)
    {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    {program : OracleComp (PermOracleSpec (R × C)) β} (hb : IsQueryBounded program Q) :
    ((OracleComp.interpret histAnswer program).run []).toOuterMeasure
        {x | isGoodHist out x.2 = false} ≤
      ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0∞) *
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := toOuterMeasure_not_isGoodHist_aux (Q := Q) out hfiber hb [] isPartialBijection_nil
    List.Pairwise.nil rfl (by simp)
  have hsq : 2 * Q.choose 2 + Q = Q ^ 2 := by
    rw [Nat.choose_two_right, sq]
    cases Q with
    | zero => simp
    | succ k =>
      have heven : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * m, by ring⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      have hdiv : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' heven
      rw [Nat.add_sub_cancel, hdiv]
      ring
  have hnat : Q.choose 2 * (2 * Fintype.card R + fiberBound) + Q * Fintype.card R =
      Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound := by
    calc Q.choose 2 * (2 * Fintype.card R + fiberBound) + Q * Fintype.card R
        = (2 * Q.choose 2 + Q) * Fintype.card R + Q.choose 2 * fiberBound := by ring
      _ = Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound := by rw [hsq]
  simpa only [List.length_nil, mul_zero, zero_add, hnat] using h

/-- Adaptive bidirectional ideal-permutation block-collision experiment: sample a uniform
permutation `π : Equiv.Perm (R × C)`, run `A` with forward and inverse oracle access `evalPerm π`,
and win iff `A` outputs distinct nonempty block sequences with equal `out (absorb π ·)`. -/
noncomputable def spongeBlockCollisionExp (out : R × C → O)
    (A : OracleComp (PermOracleSpec (R × C)) (List R × List R)) : Game :=
  (PMF.uniformOfFintype (Equiv.Perm (R × C))).bind fun π =>
    (OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) A).map fun (ms₁, ms₂) =>
      decide (ms₁ ≠ [] ∧ ms₂ ≠ [] ∧ ms₁ ≠ ms₂ ∧ out (absorb π ms₁) = out (absorb π ms₂))

private lemma spongeBlockCollisionExp_true_le_not_isGoodHist (out : R × C → O)
    (A : OracleComp (PermOracleSpec (R × C)) (List R × List R)) :
    spongeBlockCollisionExp out A true ≤
      ((OracleComp.interpret histAnswer (withAbsorbEval A)).run []).toOuterMeasure
        {x | isGoodHist out x.2 = false} := by
  let win : (List R × List R) × Equiv.Perm (R × C) → Bool := fun ((ms₁, ms₂), π) =>
    decide (ms₁ ≠ [] ∧ ms₂ ≠ [] ∧ ms₁ ≠ ms₂ ∧ out (absorb π ms₁) = out (absorb π ms₂))
  have hjoint : spongeBlockCollisionExp out A =
      (((OracleComp.interpret histAnswer (withAbsorbEval A)).run []).bind fun (res, h') =>
        (complete (Hist.toCache h')).map (res, ·)).map win := by
    rw [run_interpret_histAnswer_complete]
    unfold spongeBlockCollisionExp
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, interpret_evalPerm_withAbsorbEval]
    rfl
  rw [hjoint, PMF.map_bind, PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun ⟨⟨ms₁, ms₂⟩, h'⟩ => ?_
  by_cases hmem : ((ms₁, ms₂), h') ∈
      ((OracleComp.interpret histAnswer (withAbsorbEval A)).run []).support
  · by_cases hg : isGoodHist out h' = false
    · rw [Set.indicator_of_mem (show ((ms₁, ms₂), h') ∈ {x | isGoodHist out x.2 = false} from hg)]
      exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
    · have hzero : (((complete (Hist.toCache h')).map ((ms₁, ms₂), ·)).map win) true = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro htrue
        simp only [PMF.mem_support_map_iff] at htrue
        rcases htrue with ⟨⟨_, π⟩, ⟨π', hπmem, hEq⟩, hwin⟩
        rcases Prod.mk.inj hEq with ⟨hresEq, hπEq⟩
        subst hresEq hπEq
        obtain ⟨hb', hp', _⟩ := run_interpret_histAnswer_inv (withAbsorbEval A) []
          isPartialBijection_nil List.Pairwise.nil hmem
        have hne : (extPerms (Hist.toCache h')).Nonempty := extPerms_nonempty_iff.mpr hb'
        have hπext : π' ∈ extPerms (Hist.toCache h') := by
          simpa [complete, hne, PMF.mem_support_uniformOfFinset_iff] using hπmem
        have hπag : AgreesWith (Hist.toCache h') π' := mem_extPerms_iff.mp hπext
        obtain ⟨hc₁, hc₂⟩ := withAbsorbEval_mem_cache A hmem hπag
        simp only [win, decide_eq_true_eq] at hwin
        exact hg (not_isGoodHist_of_out_eq out hπag hp' hwin.1 hwin.2.1 hwin.2.2.1 hc₁ hc₂
          hwin.2.2.2)
      rw [hzero, mul_zero]
      exact zero_le
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul]
    exact zero_le

/-- **Exact without-replacement block-level Theorem 7.7** ([KatzLindell2020], Section 7.3.3):
when `withAbsorbEval A` makes at most `Q < |R| * |C|` bidirectional queries, the collision
probability is at most `(Q ^ 2 * |R| + Q.choose 2 * fiberBound) / (|R| * |C| - Q)`. -/
theorem succProbability_spongeBlockCollisionExp_le_exact (out : R × C → O)
    {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    (hQ : Q < Fintype.card R * Fintype.card C)
    {A : OracleComp (PermOracleSpec (R × C)) (List R × List R)}
    (hbound : IsQueryBounded (withAbsorbEval A) Q) :
    Game.succProbability (spongeBlockCollisionExp out A) ≤
      ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0) /
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0) := by
  have hle := (spongeBlockCollisionExp_true_le_not_isGoodHist out A).trans
    (toOuterMeasure_not_isGoodHist_le out hfiber hbound)
  have hDpos : 0 < Fintype.card R * Fintype.card C - Q := Nat.sub_pos_of_lt hQ
  have htop : ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0∞) *
      ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hDpos.ne'))
  have hnn := ENNReal.toNNReal_mono htop hle
  rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast, ← div_eq_mul_inv] at hnn
  exact hnn

/-- **Unconditional block-level Theorem 7.7** ([KatzLindell2020], Section 7.3.3): for every
`Q : ℕ` (with no side condition on `Q` vs `|R| * |C|`), any adversary whose post-evaluated
execution `withAbsorbEval A` makes at most `Q` bidirectional queries finds a collision with
probability at most `2 * Q ^ 2 / |C| + 2 * Q.choose 2 * fiberBound / (|R| * |C|)`. -/
theorem succProbability_spongeBlockCollisionExp_le (out : R × C → O)
    {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    {A : OracleComp (PermOracleSpec (R × C)) (List R × List R)}
    (hbound : IsQueryBounded (withAbsorbEval A) Q) :
    Game.succProbability (spongeBlockCollisionExp out A) ≤
      (2 * (Q ^ 2 : ℝ≥0)) / (Fintype.card C : ℝ≥0) +
        (2 * (Q.choose 2 : ℝ≥0) * (fiberBound : ℝ≥0)) /
          ((Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0)) := by
  have hRpos : (0 : ℝ≥0) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hCpos : (0 : ℝ≥0) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hNpos : (0 : ℝ≥0) < (Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0) := mul_pos hRpos hCpos
  by_cases h2Q : 2 * Q ≤ Fintype.card R * Fintype.card C
  · have hQ : Q < Fintype.card R * Fintype.card C := by
      have : 0 < Fintype.card R * Fintype.card C := Nat.mul_pos Fintype.card_pos Fintype.card_pos
      omega
    have hexact := succProbability_spongeBlockCollisionExp_le_exact out hfiber hQ hbound
    refine hexact.trans ?_
    have hD_ge : ((Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0)) / 2 ≤
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
      exact_mod_cast (by omega : Fintype.card R * Fintype.card C ≤
        (Fintype.card R * Fintype.card C - Q) * 2)
    have hstep : ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0) /
          ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0) ≤
        ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0) /
          (((Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0)) / 2) :=
      div_le_div_of_nonneg_left zero_le (div_pos hNpos (by norm_num)) hD_ge
    refine hstep.trans_eq ?_
    push_cast
    rw [div_div_eq_mul_div, add_mul, add_div]
    congr 1
    · have hrew : (Q : ℝ≥0) ^ 2 * (Fintype.card R : ℝ≥0) * 2 /
          ((Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0)) =
          (2 * (Q : ℝ≥0) ^ 2 * (Fintype.card R : ℝ≥0)) /
          ((Fintype.card C : ℝ≥0) * (Fintype.card R : ℝ≥0)) := by ring
      rw [hrew, mul_div_mul_right _ _ hRpos.ne']
    · ring
  · have hQpos : 1 ≤ Q := by
      have : 0 < Fintype.card R * Fintype.card C := Nat.mul_pos Fintype.card_pos Fintype.card_pos
      omega
    have hCle : Fintype.card C ≤ 2 * Q ^ 2 := by
      have h1 : Fintype.card C ≤ Fintype.card R * Fintype.card C :=
        Nat.le_mul_of_pos_left _ Fintype.card_pos
      have h2 : Q ≤ Q ^ 2 := by nlinarith
      omega
    have hone : (1 : ℝ≥0) ≤ (2 * (Q ^ 2 : ℝ≥0)) / (Fintype.card C : ℝ≥0) := by
      rw [le_div_iff₀ hCpos, one_mul]
      exact_mod_cast hCle
    exact (Game.succProbability_le_one _).trans (hone.trans le_self_add)

end Claim79

/-! ### Bit-string Construction 7.6 and asymptotic `Negligible` collision resistance -/

section BitStringSponge

open BitString

/-- Output projection extracting the first `v` bits of an `(r + c)`-bit sponge state
`(rate, capacity) : BitString r × BitString c` ([KatzLindell2020], Construction 7.6). -/
def prefixBits {r c : ℕ} (v : ℕ) (hv : v ≤ r + c)
    (y : BitString r × BitString c) : BitString v :=
  fun i => if h : i.val < r then y.1 ⟨i.val, h⟩ else y.2 ⟨i.val - r, by omega⟩

private def splitStateEquiv {r c v : ℕ} (hv : v ≤ r + c) :
    (BitString r × BitString c) ≃ BitString v × BitString (r + c - v) where
  toFun y :=
    (prefixBits v hv y,
      fun j => if h : v + j.val < r then y.1 ⟨v + j.val, h⟩ else y.2 ⟨v + j.val - r, by omega⟩)
  invFun p :=
    (fun i => if h : i.val < v then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - v, by omega⟩,
     fun j => if h : r + j.val < v then p.1 ⟨r + j.val, h⟩ else p.2 ⟨r + j.val - v, by omega⟩)
  left_inv y := by
    ext i
    · dsimp only [prefixBits]
      split_ifs <;> first | rfl | omega | exact congrArg y.1 (Fin.ext (by dsimp; omega))
    · dsimp only [prefixBits]
      split_ifs <;> first | omega | exact congrArg y.2 (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext i
    · dsimp only [prefixBits]
      split_ifs <;> first | rfl | omega | exact congrArg p.1 (Fin.ext (by dsimp; omega))
    · dsimp only [prefixBits]
      split_ifs <;> first | omega | exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- Every `v`-bit output `o : BitString v` has exactly `2 ^ (r + c - v)` preimages under
`prefixBits v hv`. -/
theorem card_filter_prefixBits {r c v : ℕ} (hv : v ≤ r + c) (o : BitString v) :
    (Finset.univ.filter fun y : BitString r × BitString c => prefixBits v hv y = o).card =
      2 ^ (r + c - v) := by
  let e := splitStateEquiv hv
  have hbij : (Finset.univ.filter fun y : BitString r × BitString c => prefixBits v hv y = o) =
      Finset.univ.image (fun z : BitString (r + c - v) => e.symm (o, z)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨(e y).2, ?_⟩
      have heq : (o, (e y).2) = e y := Prod.ext hy.symm rfl
      rw [heq, e.symm_apply_apply]
    · rintro ⟨z, rfl⟩
      exact congrArg Prod.fst (e.apply_symm_apply (o, z))
  rw [hbij, Finset.card_image_of_injective _ (fun z₁ z₂ h => (Prod.mk.inj (e.symm.injective h)).2),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Adaptive bidirectional ideal-permutation collision experiment for Construction 7.6
(`Sponge.hash` with `k + 1` squeezing outputs): sample a uniform permutation `π` on
`BitString r × BitString c`, run `A` with forward and inverse oracle access `evalPerm π`, and win
iff `A` outputs distinct bit-string messages `m₁ ≠ m₂` with
`hash π out (k + 1) m₁ = hash π out (k + 1) m₂`. -/
noncomputable def spongeHashCollisionExp (r c : ℕ) {O : Type} [DecidableEq O]
    (out : BitString r × BitString c → O) (k : ℕ)
    (A : OracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)) : Game :=
  (PMF.uniformOfFintype (Equiv.Perm (BitString r × BitString c))).bind fun π =>
    (OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) A).map fun (m₁, m₂) =>
      decide (m₁ ≠ m₂ ∧ hash π out (k + 1) m₁ = hash π out (k + 1) m₂)

/-- Wrap a bit-string collision adversary `A` to pad its outputs into `r`-bit block sequences and
evaluate `absorb` on both via forward queries. -/
def withHashAbsorbEval (r c : ℕ)
    (A : OracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)) :
    OracleComp (PermOracleSpec (BitString r × BitString c))
      (List (BitString r) × List (BitString r)) :=
  withAbsorbEval (do
    let (m₁, m₂) ← A
    pure (toBlocks r (pad10star r m₁), toBlocks r (pad10star r m₂)))

/-- If `A` makes at most `qA` queries and every output pair `(m₁, m₂)` has total padded block count
at most `L`, then `withHashAbsorbEval r c A` makes at most `qA + L` queries. -/
theorem isQueryBounded_withHashAbsorbEval_of_length_le {r c qA L : ℕ}
    {A : OracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)}
    (hA : IsQueryBounded A qA)
    (hL : ∀ m₁ m₂,
      (toBlocks r (pad10star r m₁)).length + (toBlocks r (pad10star r m₂)).length ≤ L) :
    IsQueryBounded (withHashAbsorbEval r c A) (qA + L) := by
  unfold withHashAbsorbEval withAbsorbEval
  rw [bind_assoc]
  refine hA.bind fun ⟨m₁, m₂⟩ => ?_
  rw [pure_bind]
  have h1 := isQueryBounded_absorbQuery (R := BitString r) (C := BitString c)
    (toBlocks r (pad10star r m₁))
  have h2 := isQueryBounded_absorbQuery (R := BitString r) (C := BitString c)
    (toBlocks r (pad10star r m₂))
  exact (h1.bind fun _ => h2.bind fun _ => IsCostBounded.pure _ 0).mono (hL m₁ m₂)

private lemma succProbability_spongeHashCollisionExp_le_block {r c : ℕ} (hr : 0 < r)
    {O : Type} [DecidableEq O] (out : BitString r × BitString c → O) (k : ℕ)
    (A : OracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)) :
    Game.succProbability (spongeHashCollisionExp r c out k A) ≤
      Game.succProbability (spongeBlockCollisionExp out (do
        let (m₁, m₂) ← A
        pure (toBlocks r (pad10star r m₁), toBlocks r (pad10star r m₂)))) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  unfold spongeHashCollisionExp spongeBlockCollisionExp
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
    Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.map_bind]
  simp only [PMF.map, PMF.pure_bind, Function.comp_apply, PMF.bind_apply, PMF.pure_apply]
  refine tsum_le_tsum fun ⟨m₁, m₂⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hwin : m₁ ≠ m₂ ∧ hash π out (k + 1) m₁ = hash π out (k + 1) m₂
  · have hblk : toBlocks r (pad10star r m₁) ≠ [] ∧ toBlocks r (pad10star r m₂) ≠ [] ∧
        toBlocks r (pad10star r m₁) ≠ toBlocks r (pad10star r m₂) ∧
        out (absorb π (toBlocks r (pad10star r m₁))) =
          out (absorb π (toBlocks r (pad10star r m₂))) := by
      refine ⟨toBlocks_pad10star_ne_nil hr m₁, toBlocks_pad10star_ne_nil hr m₂,
        (toBlocks_pad10star_injective hr).ne hwin.1, ?_⟩
      simpa [hash, hashBlocks_succ] using congrArg List.head? hwin.2
    simp [hwin, hblk]
  · simp [hwin]

/-- **General Theorem 7.7 for padded bit-string sponge hashing**: for any output projection `out`
with fiber cardinality at most `fiberBound` and any adversary `A` whose post-evaluated execution
`withHashAbsorbEval r c A` makes at most `Q` bidirectional queries, the collision probability is at
most `2 * Q ^ 2 / 2 ^ c + 2 * Q.choose 2 * fiberBound / 2 ^ (r + c)`. -/
theorem succProbability_spongeHashCollisionExp_le {r c : ℕ} (hr : 0 < r)
    {O : Type} [DecidableEq O] (out : BitString r × BitString c → O)
    {fiberBound Q : ℕ} (k : ℕ)
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : BitString r × BitString c => out y = o).card ≤
      fiberBound)
    {A : OracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)}
    (hbound : IsQueryBounded (withHashAbsorbEval r c A) Q) :
    Game.succProbability (spongeHashCollisionExp r c out k A) ≤
      (2 * (Q ^ 2 : ℝ≥0)) / (2 ^ c : ℝ≥0) +
        (2 * (Q.choose 2 : ℝ≥0) * (fiberBound : ℝ≥0)) / (2 ^ (r + c) : ℝ≥0) := by
  have hle := (succProbability_spongeHashCollisionExp_le_block hr out k A).trans
    (succProbability_spongeBlockCollisionExp_le out hfiber hbound)
  refine hle.trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    pow_add]

/-- **Theorem 7.7 for Construction 7.6 (`v`-bit prefix outputs)** ([KatzLindell2020],
Section 7.3.3): for `0 < r`, `v ≤ r + c`, any `k : ℕ`, and any adaptive adversary `A` making
forward and inverse queries to a uniformly random permutation on `BitString r × BitString c`
whose post-evaluated execution `withHashAbsorbEval r c A` uses at most `Q` queries, the collision
probability is at most `2 * Q ^ 2 / 2 ^ c + 2 * Q.choose 2 / 2 ^ v`. -/
theorem succProbability_spongeHashCollisionExp_prefixBits_le {r c v : ℕ} (hr : 0 < r)
    (hv : v ≤ r + c) {Q : ℕ} (k : ℕ)
    {A : OracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)}
    (hbound : IsQueryBounded (withHashAbsorbEval r c A) Q) :
    Game.succProbability (spongeHashCollisionExp r c (prefixBits v hv) k A) ≤
      (2 * (Q ^ 2 : ℝ≥0)) / (2 ^ c : ℝ≥0) + (2 * (Q.choose 2 : ℝ≥0)) / (2 ^ v : ℝ≥0) := by
  have hle := succProbability_spongeHashCollisionExp_le hr (prefixBits v hv) k
    (fiberBound := 2 ^ (r + c - v)) (fun o => (card_filter_prefixBits hv o).le) hbound
  refine hle.trans_eq ?_
  congr 1
  have hpow : (2 ^ (r + c) : ℝ≥0) = (2 ^ v : ℝ≥0) * (2 ^ (r + c - v) : ℝ≥0) := by
    rw [← pow_add, Nat.add_sub_of_le hv]
  have hne : (2 ^ (r + c - v) : ℝ≥0) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_right _ _ hne]

/-- **Asymptotic ideal-permutation collision resistance of the sponge construction**: when the
query budget `Q n` is polynomially bounded and both `1 / 2 ^ c n` and `1 / 2 ^ v n` are
`Negligible`, the collision probability of any adaptive bidirectional adversary family is
`Negligible`. -/
theorem negligible_spongeHashCollisionExp_prefixBits
    {r c v k Q : ℕ → ℕ} (hr : ∀ n, 0 < r n) (hv : ∀ n, v n ≤ r n + c n)
    (hQ : PolynomiallyBounded Q)
    (hc : Negligible fun n => (1 / 2 ^ c n : ℝ≥0))
    (hvn : Negligible fun n => (1 / 2 ^ v n : ℝ≥0))
    (A : ∀ n, OracleComp (PermOracleSpec (BitString (r n) × BitString (c n)))
      (List Bool × List Bool))
    (hbound : ∀ n, IsQueryBounded (withHashAbsorbEval (r n) (c n) (A n)) (Q n)) :
    Negligible fun n =>
      Game.succProbability (spongeHashCollisionExp (r n) (c n) (prefixBits (v n) (hv n))
        (k n) (A n)) := by
  have hle : ∀ n, Game.succProbability
      (spongeHashCollisionExp (r n) (c n) (prefixBits (v n) (hv n)) (k n) (A n)) ≤
      (2 * ((Q n) ^ 2 : ℝ≥0)) * (1 / 2 ^ c n : ℝ≥0) +
        (2 * ((Q n) ^ 2 : ℝ≥0)) * (1 / 2 ^ v n : ℝ≥0) := by
    intro n
    refine (succProbability_spongeHashCollisionExp_prefixBits_le (hr n) (hv n) (k n)
      (hbound n)).trans ?_
    have hch : (Q n).choose 2 ≤ (Q n) ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [div_eq_mul_inv, div_eq_mul_inv, one_div, one_div]
    gcongr
    exact_mod_cast hch
  have hpoly : PolynomiallyBounded (fun n => 2 * (Q n) ^ 2) := by fun_prop
  have hc' : Negligible fun n => (2 * ((Q n) ^ 2 : ℝ≥0)) * (1 / 2 ^ c n : ℝ≥0) := by
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc.polynomiallyBounded_mul hpoly
  have hv' : Negligible fun n => (2 * ((Q n) ^ 2 : ℝ≥0)) * (1 / 2 ^ v n : ℝ≥0) := by
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hvn.polynomiallyBounded_mul hpoly
  negligible using hle

/-- **Linear-parameter asymptotic corollary**: whenever `n ≤ c n` and `n ≤ v n` (with `0 < r n`
and `v n ≤ r n + c n`), any polynomially query-bounded adaptive bidirectional adversary has
`Negligible` sponge collision probability. -/
theorem negligible_spongeHashCollisionExp_prefixBits_of_linear
    {r c v k Q : ℕ → ℕ} (hr : ∀ n, 0 < r n) (hv : ∀ n, v n ≤ r n + c n)
    (hc : ∀ n, n ≤ c n) (hvl : ∀ n, n ≤ v n) (hQ : PolynomiallyBounded Q)
    (A : ∀ n, OracleComp (PermOracleSpec (BitString (r n) × BitString (c n)))
      (List Bool × List Bool))
    (hbound : ∀ n, IsQueryBounded (withHashAbsorbEval (r n) (c n) (A n)) (Q n)) :
    Negligible fun n =>
      Game.succProbability (spongeHashCollisionExp (r n) (c n) (prefixBits (v n) (hv n))
        (k n) (A n)) := by
  have hgeo : Negligible fun n => ((1 / 2 : ℝ≥0) ^ n) :=
    negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hneg_of : ∀ f : ℕ → ℕ, (∀ n, n ≤ f n) → Negligible fun n => (1 / 2 ^ f n : ℝ≥0) := by
    intro f hf
    have hle : ∀ n, (1 / 2 ^ f n : ℝ≥0) ≤ (1 / 2 : ℝ≥0) ^ n := fun n => by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) (hf n))
    negligible using hle
  exact negligible_spongeHashCollisionExp_prefixBits hr hv hQ (hneg_of c hc) (hneg_of v hvl)
    A hbound

end BitStringSponge

end Cslib.Crypto.Sponge
