/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CircularCorrelationRobust
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHotObliviousness
public import CslibFrontier.Crypto.Primitives.Garbling.LabelWord
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Asymptotic obliviousness for logarithmic-width binary-to-one-hot garbling

This file lifts the per-instance circular correlation robustness (CCR) reduction of
`CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHotObliviousness` ([Heath2024], §4.1, p. 14;
[HeathKolesnikovNg2024], Theorem 3) to an asymptotic word-level obliviousness theorem under
`Cslib.Crypto.CircularCorrelationRobust`.

Because `bin-to-hot` hashes all `2 ^ (n + 1)` positions across `n` doubling steps, a uniform
strict PPT reduction requires a logarithmic width schedule `width : ℕ → ℕ` whose label budget
`fun k => 2 ^ width k` is polynomially bounded (with `width` computable in polynomial time in
unary, matching the `logrow` regime). For any such schedule and any uniform strict PPT two-stage
adversary choosing a public index `x` of `width k + 1` bits and distinguishing a serialized view
word `oneHotViewWord`, real views are indistinguishable from the uniform word simulator
`oneHotSimWord` ([BellareHoangRogaway2012], obliviousness).

The certified word reduction `oneHotReduction` checks `x.length = width k + 1 ∧ width k ≤ 2 ^ k`,
samples `(width k + 1) * (k + 2)` coins for the evaluator's input labels, runs an adaptive
`OracleComp.iterate` loop over `t < width k` with step tweak `BitString.lowBits k t`, and feeds the
serialized view word to the adversary's guess stage. Because `width k ≤ 2 ^ k` holds eventually when
`2 ^ width k` is polynomially bounded, `oneHotReduction` is tweak-unique at every level `k` and
certifies `BinaryToOneHot.reduction` via `eval_run_oneHotReduction`.

## Main definitions

* `Cslib.Crypto.Garbling.BinaryToOneHot.OneHotAdversary`: two-stage word distinguisher.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotViewWord`: serialization of `OneHotView`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.stepTweak`: `k`-bit tweak encoding step `t`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotSimWord`: uniform `(2 * n + 1) * (k + 2)`-bit view.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotRealExperiment`, `.oneHotSimExperiment`,
  `.oneHotObvAdvantage`, `.OneHotObvSecure`: asymptotic obliviousness experiments and notion.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotReduction`: uniform strict oracle-PPT CCR word
  reduction.

## Main results

* `Cslib.Crypto.Garbling.BinaryToOneHot.isPPTOn_oneHotSimWord`: uniform strict PPT simulator.
* `Cslib.Crypto.Garbling.BinaryToOneHot.isTweakUnique_oneHotReduction`: tweak uniqueness at every
  security parameter `k`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.isOraclePPT_oneHotReduction`: uniform strict oracle-PPT
  efficiency certificate for `oneHotReduction`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotObvAdvantage_eq`: exact identity equating the
  obliviousness advantage to `CCR.advantage` once `width k ≤ 2 ^ k`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.CircularCorrelationRobust.negligible_oneHotObvAdvantage`,
  `.oneHotObvSecure`: asymptotic obliviousness from `CircularCorrelationRobust`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [D. Heath, *Efficient Arithmetic in Garbled Circuits*][Heath2024]
* [D. Heath, V. Kolesnikov, L. K. L. Ng, *Garbled Circuit Lookup Tables with Logarithmic Number
  of Ciphertexts*][HeathKolesnikovNg2024]
-/

public section

namespace Cslib.Crypto.Garbling.BinaryToOneHot

open Probability Turing.MultiTapeTM

/-! ### Views, tweaks, and experiments -/

/-- A two-stage adversary choosing an input bit list `x` and distinguishing a serialized view word
(or `none` when `x` has the wrong length). -/
abbrev OneHotAdversary (σ : Type) : Type :=
  TwoStage Unit (List Bool) (Option (List Bool)) Bool σ

/-- Word serialization of a typed `OneHotView`: the `(n + 1)` input labels followed by the `n`
ciphertexts, each encoded as `k + 2` bits via `labelBits`. -/
@[expose] def oneHotViewWord {k n : ℕ}
    (view : OneHotView (BitString (k + 1) × Bool) n) : List Bool :=
  (List.ofFn fun i => labelBits (view.1 i)).flatten ++
    (List.ofFn fun i => labelBits (view.2 i)).flatten

/-- The step-indexed `k`-bit tweak `lowBits k t`, independent of position `j`. -/
@[expose] def stepTweak (k t : ℕ) (_ : Fin (t + 1) → Bool) : BitString k :=
  BitString.ofList k (BitString.lowBits k t)

/-- Different doubling steps below `2 ^ k` use different tweaks. -/
theorem stepTweak_injective {k n : ℕ} (hn : n ≤ 2 ^ k) {t t' : ℕ}
    {j : Fin (t + 1) → Bool} {j' : Fin (t' + 1) → Bool}
    (ht : t < n) (ht' : t' < n) (heq : stepTweak k t j = stepTweak k t' j') : t = t' := by
  have hfn := congrArg List.ofFn heq
  have hbits : BitString.lowBits k t = BitString.lowBits k t' := by
    simpa only [stepTweak, BitString.ofFn_ofList (BitString.length_lowBits k _)] using hfn
  exact BitString.lowBits_injective_of_lt (ht.trans_le hn) (ht'.trans_le hn) hbits

/-- The oblivious simulator: sample `(2 * n + 1) * (k + 2)` uniform bits directly on words. -/
@[expose] noncomputable def oneHotSimWord (k n : ℕ) : ProbComp (List Bool) :=
  BitString.sampleList ((2 * n + 1) * (k + 2))

/-- The word simulator `oneHotSimWord` runs in uniform strict PPT in unary `(1^k, 1^n)`. -/
theorem isPPTOn_oneHotSimWord :
    IsPPTOn (encProd encUnary encUnary) encBits (fun (k, n) => oneHotSimWord k n) := by
  ppt [oneHotSimWord]

/-- Real obliviousness experiment at parameter `k`: run `B.choose ()` to obtain `(x, st)`; if
`x.length = width k + 1`, play `BinaryToOneHot.realGame` with `CCR.atLevel hash k` and
`stepTweak k` and pass `oneHotViewWord` to `B.guess`; otherwise feed `none`. -/
@[expose] noncomputable def oneHotRealExperiment {σ : Type}
    (hash : List Bool → List Bool → List Bool) (width : ℕ → ℕ)
    (B : ℕ → OneHotAdversary σ) (k : ℕ) : Game :=
  (ProbComp.eval ((B k).choose ())).bind fun (x, st) =>
    if x.length = width k + 1 then
      BinaryToOneHot.realGame (CCR.atLevel hash k) (stepTweak k) CCR.offset (width k)
        (BitString.ofList (width k + 1) x)
        (fun view => (B k).guess st (some (oneHotViewWord view)))
    else ProbComp.eval ((B k).guess st none)

/-- Ideal simulated obliviousness experiment at parameter `k`: replace the real view by a uniform
`(2 * width k + 1) * (k + 2)`-bit word from `oneHotSimWord`. -/
@[expose] noncomputable def oneHotSimExperiment {σ : Type} (width : ℕ → ℕ)
    (B : ℕ → OneHotAdversary σ) (k : ℕ) : Game :=
  (ProbComp.eval ((B k).choose ())).bind fun (x, st) =>
    if x.length = width k + 1 then
      (ProbComp.eval (oneHotSimWord k (width k))).bind fun view =>
        ProbComp.eval ((B k).guess st (some view))
    else ProbComp.eval ((B k).guess st none)

/-- Advantage of `B` at parameter `k` in distinguishing real `bin-to-hot` views from uniform
simulated view words. -/
@[expose] noncomputable def oneHotObvAdvantage {σ : Type}
    (hash : List Bool → List Bool → List Bool) (width : ℕ → ℕ)
    (B : ℕ → OneHotAdversary σ) (k : ℕ) : NNReal :=
  Game.advantage (oneHotRealExperiment hash width B k) (oneHotSimExperiment width B k)

/-- Asymptotic obliviousness of the `bin-to-hot` gadget at width schedule `width`: every uniform
strict PPT two-stage adversary has negligible advantage. -/
@[expose] def OneHotObvSecure (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) : Prop :=
  ∀ (σ : Type) (encσ : σ ↪ List Bool) (B : ℕ → OneHotAdversary σ),
    TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encσ B →
      Negligible fun k => oneHotObvAdvantage hash width B k

/-! ### Word-level reduction -/

section Reduction

private abbrev StepInput : Type := (ℕ × List Bool) × List Bool
private abbrev StepState : Type := (ℕ × ℕ) × (List (List Bool) × List (List Bool))

private def encStepInput : StepInput ↪ List Bool :=
  encProd (encProd encUnary encBits) encBits

private def encStepState : StepState ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encProd (encList encBits) (encList encBits))

private def stepCts (st : StepState) : List (List Bool) := st.2.2

private def wordInit (p : StepInput) : StepState :=
  let a0 := BitString.listRow (p.1.1 + 2) 0 p.2
  ((0, if p.1.2.getD 0 false then 1 else 0), ([a0, a0], []))

private def stepReq (p : StepInput) (st : StepState) : List Bool :=
  let k := p.1.1
  let t := st.1.1
  let hot := st.1.2
  let evalLabels := st.2.1
  let zero := List.replicate (k + 2) false
  let hotLabel := (evalLabels.getD hot [] ++ zero).take (k + 2)
  hotLabel ++ (BitString.lowBits k t ++ [p.1.2.getD (t + 1) false])

private def stepYsMasked (hash : List Bool → List Bool → List Bool)
    (k t hot : ℕ) (evalLabels : List (List Bool)) : List (List Bool) :=
  let zero := List.replicate (k + 2) false
  let tw := BitString.lowBits k t
  (List.range evalLabels.length).map fun idx =>
    if idx = hot then zero else (hash (evalLabels.getD idx []) tw ++ zero).take (k + 2)

private def stepYs (r : List Bool) (hot : ℕ) (evalLabels ysMasked : List (List Bool)) :
    List (List Bool) :=
  (List.range evalLabels.length).map fun idx =>
    if idx = hot then r else ysMasked.getD idx []

private def stepNextEval (k : ℕ) (evalLabels ys : List (List Bool)) : List (List Bool) :=
  (List.range evalLabels.length).flatMap fun idx =>
    [BitString.listXor (k + 2) [evalLabels.getD idx [], ys.getD idx []], ys.getD idx []]

private def stepCont (hash : List Bool → List Bool → List Bool)
    (p : StepInput) (st : StepState) (rShort : List Bool) : StepState :=
  let k := p.1.1
  let zero := List.replicate (k + 2) false
  let aNew := BitString.listRow (k + 2) (st.1.1 + 1) p.2
  let r := (rShort ++ zero).take (k + 2)
  let ysMasked := stepYsMasked hash k st.1.1 st.1.2 st.2.1
  let otherSum := BitString.listXor (k + 2) ysMasked
  let ct := BitString.listXor (k + 2) [aNew, r, otherSum]
  let ys := stepYs r st.1.2 st.2.1 ysMasked
  let nextEval := stepNextEval k st.2.1 ys
  let nextHot := 2 * st.1.2 + if p.1.2.getD (st.1.1 + 1) false then 1 else 0
  ((st.1.1 + 1, nextHot), (nextEval, st.2.2 ++ [ct]))

private def wordStep (hash : List Bool → List Bool → List Bool)
    (p : StepInput) (st : StepState) : WordOracleComp Unit StepState := do
  let rShort ← List.take (p.1.1 + 2) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), stepReq p st)
  pure (stepCont hash p st rShort)

/-- **The word-level CCR reduction** for a `OneHotAdversary`: run `B.choose ()`; when the chosen
index has length `width k + 1` and `width k ≤ 2 ^ k`, sample `(width k + 1) * (k + 2)` uniform
bits for `A`, run `width k` adaptive doubling steps via the oracle, and call `B.guess` on the
serialized view; otherwise query nothing and call `B.guess` on `none`. -/
noncomputable def oneHotReduction {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) : OracleDistinguisher :=
  fun k _ => do
    let (x, st) ← ProbOracleComp.sample ((B k).choose ())
    if x.length = width k + 1 ∧ width k ≤ 2 ^ k then do
      let A ← ProbOracleComp.sample (BitString.sampleList ((width k + 1) * (k + 2)))
      let finalState ← OracleComp.iterate (width k) (wordStep hash ((k, x), A))
        (wordInit ((k, x), A))
      ProbOracleComp.sample ((B k).guess st (some (A ++ (stepCts finalState).flatten)))
    else ProbOracleComp.sample ((B k).guess st none)

end Reduction

/-! ### Legality -/

section Legality

private theorem length_stepReq_drop_take (k : ℕ) (x A : List Bool) (st : StepState) :
    (stepReq ((k, x), A) st).length = 2 * k + 3 ∧
      ((stepReq ((k, x), A) st).drop (k + 2)).take k = BitString.lowBits k st.1.1 := by
  simp only [stepReq, List.length_append, List.length_cons, List.length_nil, List.length_take,
    List.length_replicate, BitString.length_lowBits]
  have hprefix : ((st.2.1.getD st.1.2 [] ++ List.replicate (k + 2) false).take (k + 2)).length =
      k + 2 := by
    simp [List.length_take]
  refine ⟨by omega, ?_⟩
  rw [List.drop_left' hprefix, List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

private theorem isCostBounded_wordStep (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (x A : List Bool) (τ : BitString k) (st : StepState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (CCR.tweakCost k τ))
      (wordStep hash ((k, x), A) st)
      (if BitString.lowBits k st.1.1 = List.ofFn τ then 1 else 0) := by
  have ⟨hlen, hdrop⟩ := length_stepReq_drop_take k x A st
  refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (CCR.tweakCost k τ) ((), stepReq ((k, x), A) st))).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp only [CCR.tweakCost, hlen, hdrop, true_and, Nat.add_zero, le_refl]

private theorem isCostBounded_iterate_wordStep (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (x A : List Bool) (τ : BitString k) (c : ℕ) (hc : c ≤ 2 ^ k) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (CCR.tweakCost k τ))
      (OracleComp.iterate c (wordStep hash ((k, x), A)) (wordInit ((k, x), A)))
      (if ∃ j < c, BitString.lowBits k j = List.ofFn τ then 1 else 0) ∧
    ∀ st ∈ (OracleComp.iterate c (wordStep hash ((k, x), A)) (wordInit ((k, x), A))).support,
      st.1.1 = c := by
  induction c with
  | zero =>
    refine ⟨OracleComp.IsCostBounded.pure _ _, fun st hst => ?_⟩
    supp_cases hst [OracleComp.iterate_zero]
    rfl
  | succ c ih =>
    obtain ⟨hcost, hstep⟩ := ih (by omega)
    rw [OracleComp.iterate_succ]
    refine ⟨(hcost.bind_on_support (m := if BitString.lowBits k c = List.ofFn τ then 1 else 0)
      fun st hst => ?_).mono ?_, fun st hst => ?_⟩
    · simpa only [hstep st hst] using isCostBounded_wordStep hash k x A τ st
    · by_cases hB : ∃ j < c + 1, BitString.lowBits k j = List.ofFn τ
      · have hB' := hB
        obtain ⟨j, hj, hjt⟩ := hB'
        have huniq {m : ℕ} (hm : m < c + 1) (hmt : BitString.lowBits k m = List.ofFn τ) :
            m = j := BitString.lowBits_injective_of_lt (hm.trans_le hc) (hj.trans_le hc)
              (hmt.trans hjt.symm)
        have hA : (∃ i < c, BitString.lowBits k i = List.ofFn τ) ↔ j < c :=
          ⟨fun ⟨i, hi, hit⟩ => huniq (by omega) hit ▸ hi, fun hj' => ⟨j, hj', hjt⟩⟩
        have hc' : BitString.lowBits k c = List.ofFn τ ↔ c = j :=
          ⟨huniq (by omega), fun h => h ▸ hjt⟩
        simp only [hB, hA, hc']
        split_ifs <;> omega
      · have hA : ¬∃ j < c, BitString.lowBits k j = List.ofFn τ :=
          fun ⟨j, hj, h⟩ => hB ⟨j, by omega, h⟩
        have hc' : ¬BitString.lowBits k c = List.ofFn τ := fun h => hB ⟨c, by omega, h⟩
        simp only [hB, hA, hc', ↓reduceIte, le_rfl]
    · supp_cases hst with ⟨st', hst', hnext⟩
      supp_cases hnext [wordStep]
      simp [stepCont, hstep st' hst']

/-- **The word reduction is tweak-unique at every level.** On every execution at security
parameter `k`, `oneHotReduction` makes at most one query with each `k`-bit tweak: it queries only
when `width k ≤ 2 ^ k`, and then once per step `t < width k` with tweak `lowBits k t`. -/
theorem isTweakUnique_oneHotReduction {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) (k : ℕ) :
    CCR.IsTweakUnique ((CCR.codec k).adapt (oneHotReduction hash width B k [])) := by
  intro τ
  refine (CCR.codec k).isCostBounded_adapt (wordCost := CCR.tweakCost k τ)
    (CCR.tweakCost_encodeQuery k τ) ?_
  refine ((ProbOracleComp.isCostBounded_sample _ _).bind (m := 1) fun ⟨x, st⟩ => ?_).mono
    (by omega)
  dsimp only
  split_ifs with hguard
  · refine ((ProbOracleComp.isCostBounded_sample _ _).bind fun A =>
      ((isCostBounded_iterate_wordStep hash k x A τ (width k) hguard.2).1.bind
        fun _ => ProbOracleComp.isCostBounded_sample _ _)).mono ?_
    split_ifs <;> omega
  · exact (ProbOracleComp.isCostBounded_sample _ _).mono (by omega)

end Legality

/-! ### Efficiency certificate -/

section Efficiency

variable {hash : List Bool → List Bool → List Bool} {width : ℕ → ℕ}
  (hh : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)
  (hw : ComputableInPolyTime width encUnary encUnary)
  (hpow : PolynomiallyBounded (fun k => 2 ^ width k))

private def StepInv (p : StepInput) (i : ℕ) (st : StepState) : Prop :=
  st.1.1 = i ∧ st.1.2 < 2 ^ (i + 1) ∧ st.2.1.length = 2 ^ (i + 1) ∧
    (∀ w ∈ st.2.1, w.length = p.1.1 + 2) ∧ st.2.2.length = i ∧
    (∀ w ∈ st.2.2, w.length = p.1.1 + 2)

private theorem stepInv_init (p : StepInput) : StepInv p 0 (wordInit p) := by
  refine ⟨rfl, ?_, by simp [wordInit], ?_, rfl, by simp [wordInit]⟩
  · dsimp only [wordInit]
    split_ifs <;> omega
  · intro w hw
    simp only [wordInit, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp

private theorem stepInv_step (hash : List Bool → List Bool → List Bool)
    (p : StepInput) (i : ℕ) (st : StepState) (hst : StepInv p i st)
    (next : StepState) (hnext : next ∈ (wordStep hash p st).support) :
    StepInv p (i + 1) next := by
  supp_cases hnext [wordStep] with ⟨rRaw, -, hnext⟩
  rcases hnext with rfl
  rcases hst with ⟨ht, hhot, hlen, hmem, hcts, hctsMem⟩
  have hysMem : ∀ (r : List Bool) (idx : ℕ), idx < st.2.1.length →
      ((stepYs ((r ++ List.replicate (p.1.1 + 2) false).take (p.1.1 + 2))
        st.1.2 st.2.1 (stepYsMasked hash p.1.1 st.1.1 st.1.2 st.2.1)).getD idx []).length =
        p.1.1 + 2 := by
    intro r idx hidx
    rw [stepYs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    split_ifs with h0
    · simp [List.length_take]
    · rw [stepYsMasked, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx]),
        Option.getD_some, List.getElem_map, List.getElem_range]
      simp [h0, List.length_take]
  refine ⟨by simp [stepCont, ht], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stepCont, pow_succ']
    cases p.1.2.getD (st.1.1 + 1) false <;> simp <;> omega
  · simp only [stepCont, stepNextEval, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, hlen, pow_succ',
      Nat.mul_comm]
  · intro w hw
    simp only [stepCont, stepNextEval, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    obtain ⟨idx, hidx, rfl | rfl⟩ := hw
    · simp [BitString.length_listXor]
    · exact hysMem _ idx hidx
  · simp [stepCont, hcts]
  · intro w hw
    simp only [stepCont, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hctsMem w hw
    · simp [BitString.length_listXor]

private theorem length_encStepState_le (width : ℕ → ℕ) (p : StepInput) (i : ℕ)
    (hi : i ≤ width p.1.1) (st : StepState) (hst : StepInv p i st) :
    (encStepState st).length ≤
      4 * width p.1.1 + 4 * 2 ^ width p.1.1 +
        6 * (2 * 2 ^ width p.1.1 * (2 * (p.1.1 + 2) + 1)) + 9 := by
  rcases hst with ⟨ht, hhot, hlen, hmem, hcts, hctsMem⟩
  have h1 : st.1.1 ≤ width p.1.1 := by omega
  have hpow2 : 2 ^ (i + 1) ≤ 2 * 2 ^ width p.1.1 := by
    simpa [pow_succ'] using Nat.pow_le_pow_right two_pos (by omega : i + 1 ≤ width p.1.1 + 1)
  have h2 : st.1.2 ≤ 2 * 2 ^ width p.1.1 := by omega
  have h3 : (encList encBits st.2.1).length ≤ 2 * 2 ^ width p.1.1 * (2 * (p.1.1 + 2) + 1) :=
    length_encList_le_mul encBits (by omega) fun w hw => by rw [encBits_apply, hmem w hw]
  have h4 : (encList encBits st.2.2).length ≤ 2 * 2 ^ width p.1.1 * (2 * (p.1.1 + 2) + 1) := by
    refine length_encList_le_mul encBits ?_ fun w hw => by rw [encBits_apply, hctsMem w hw]
    have hpow1 : width p.1.1 < 2 ^ width p.1.1 := Nat.lt_two_pow_self
    omega
  enc_len [encStepState]

include hh in
private theorem stepReq_polyTime :
    ComputableInPolyTime (fun pair : StepInput × StepState => stepReq pair.1 pair.2)
      (encProd encStepInput encStepState) encBits := by
  unfold stepReq
  have _ := hh
  have hk : ComputableInPolyTime (fun pair : StepInput × StepState => pair.1.1.1)
      (encProd encStepInput encStepState) encUnary := by polytime [encStepInput]
  have ht : ComputableInPolyTime (fun pair : StepInput × StepState => pair.2.1.1)
      (encProd encStepInput encStepState) encUnary := by polytime [encStepState]
  have htw : ComputableInPolyTime
      (fun pair : StepInput × StepState => BitString.lowBits pair.1.1.1 pair.2.1.1)
      (encProd encStepInput encStepState) encBits :=
    ComputableInPolyTime.bitsLow hk (ComputableInPolyTime.unary_to_binary.comp ht)
  polytime [encStepInput, encStepState]

include hh in
@[local fun_prop]
private theorem stepYsMasked_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k t hot : γ → ℕ} {evalLabels : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary)
    (hhot : ComputableInPolyTime hot encIn encUnary)
    (hev : ComputableInPolyTime evalLabels encIn (encList encBits)) :
    ComputableInPolyTime (fun x => stepYsMasked hash (k x) (t x) (hot x) (evalLabels x))
      encIn (encList encBits) := by
  have htw : ComputableInPolyTime (fun x => BitString.lowBits (k x) (t x)) encIn encBits :=
    ComputableInPolyTime.bitsLow hk (ComputableInPolyTime.unary_to_binary.comp ht)
  have hhash : ComputableInPolyTime
      (fun q : γ × ℕ => hash ((evalLabels q.1).getD q.2 []) (BitString.lowBits (k q.1) (t q.1)))
      (encProd encIn encUnary) encBits :=
    hh.comp ((by polytime : ComputableInPolyTime
      (fun q : γ × ℕ => (evalLabels q.1).getD q.2 []) _ _).prod (htw.comp (by polytime)))
  unfold stepYsMasked
  exact ComputableInPolyTime.mapWithInput (by polytime)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (encB := encUnary) (by polytime) (hhot.comp (by polytime)))
      (by polytime) (by polytime))

@[local fun_prop]
private theorem stepYs_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → List Bool} {hot : γ → ℕ} {evalLabels ysMasked : γ → List (List Bool)}
    (hr : ComputableInPolyTime r encIn encBits) (hhot : ComputableInPolyTime hot encIn encUnary)
    (hev : ComputableInPolyTime evalLabels encIn (encList encBits))
    (hysM : ComputableInPolyTime ysMasked encIn (encList encBits)) :
    ComputableInPolyTime (fun x => stepYs (r x) (hot x) (evalLabels x) (ysMasked x))
      encIn (encList encBits) := by
  unfold stepYs
  exact ComputableInPolyTime.mapWithInput (by polytime)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (encB := encUnary) (by polytime) (hhot.comp (by polytime)))
      (hr.comp (by polytime)) (by polytime))

@[local fun_prop]
private theorem stepNextEval_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {evalLabels ys : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hev : ComputableInPolyTime evalLabels encIn (encList encBits))
    (hys : ComputableInPolyTime ys encIn (encList encBits)) :
    ComputableInPolyTime (fun x => stepNextEval (k x) (evalLabels x) (ys x))
      encIn (encList encBits) := by
  unfold stepNextEval
  exact ComputableInPolyTime.flatMapWithInput (by polytime) (by polytime)

include hh in
private theorem stepCont_polyTime :
    ComputableInPolyTime (fun q : (StepInput × StepState) × List Bool =>
      stepCont hash q.1.1 q.1.2 q.2)
      (encProd (encProd encStepInput encStepState) encBits) encStepState := by
  unfold stepCont
  polytime [encStepInput, encStepState, BitString.listRow]

include hh hw hpow in
private theorem isOraclePPTOn_iterateWordStep :
    IsOraclePPTOn encStepInput encStepState
      (fun p => OracleComp.iterate (width p.1.1) (wordStep hash p) (wordInit p)) := by
  have hcount : ComputableInPolyTime (fun p : StepInput => width p.1.1) encStepInput encUnary :=
    hw.comp (by polytime [encStepInput])
  have hinit : ComputableInPolyTime wordInit encStepInput encStepState := by
    unfold wordInit
    polytime [encStepInput, encStepState, BitString.listRow]
  have hstep : IsOraclePPTOn (encProd encStepInput encStepState) encStepState
      (fun pair => wordStep hash pair.1 pair.2) := by
    unfold wordStep
    exact IsOraclePPTOn.bind_with
      (IsOraclePPTOn.query_take () (stepReq_polyTime hh) (by polytime [encStepInput]))
      (stepCont_polyTime hh).isOraclePPTOn
  have hk_poly : PolyBounded (fun p : StepInput => (encStepInput p).length) (fun p => p.1.1) :=
    PolyBounded.self.mono fun p => by enc_len [encStepInput]
  have h2w : PolyBounded (fun p : StepInput => (encStepInput p).length)
      (fun p => 2 ^ width p.1.1) :=
    PolyBounded.of_polynomiallyBounded_comp (p := fun k => 2 ^ width k) hpow hk_poly
  have hw_poly : PolyBounded (fun p : StepInput => (encStepInput p).length)
      (fun p => width p.1.1) := h2w.mono fun p => Nat.lt_two_pow_self.le
  have hsize : PolyBounded (fun p : StepInput => (encStepInput p).length) (fun p =>
      4 * width p.1.1 + 4 * 2 ^ width p.1.1 +
        6 * (2 * 2 ^ width p.1.1 * (2 * (p.1.1 + 2) + 1)) + 9) := by
    growth_poly [h2w, hw_poly, hk_poly]
  exact (IsOraclePPTOn.iterateWith_spec hcount hinit hstep StepInv
    stepInv_init (fun p i st _ hst next hnext => stepInv_step hash p i st hst next hnext)
    hsize (fun p i st hi hst => length_encStepState_le width p i hi st hst)).1

include hh hw hpow in
/-- **Uniform strict oracle-PPT efficiency of `oneHotReduction`.** Whenever `hash` is
polynomial-time, `width` is computable in unary polynomial time with `2 ^ width k` polynomially
bounded, and `B` is uniform strict PPT, `oneHotReduction hash width B` is uniform strict oracle
PPT. -/
theorem isOraclePPT_oneHotReduction {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → OneHotAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encσ B) :
    IsOraclePPT encBool (oneHotReduction hash width B) := by
  have hchoose : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) (encProd encBits encσ)
      (fun p => ProbOracleComp.sample ((B p.1).choose ())) :=
    (hB.choose.preprocess (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, ())) (encProd encUnary encBits)
      (encProd encUnary encUnit))).isOraclePPTOn
  have hk : ComputableInPolyTime (fun p : (ℕ × List Bool) × (List Bool × σ) => p.1.1)
      (encProd (encProd encUnary encBits) (encProd encBits encσ)) encUnary := by polytime
  have hw_k : ComputableInPolyTime (fun p : (ℕ × List Bool) × (List Bool × σ) => width p.1.1)
      (encProd (encProd encUnary encBits) (encProd encBits encσ)) encUnary := hw.comp hk
  have hguard : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × σ) =>
        decide (p.2.1.length = width p.1.1 + 1 ∧ width p.1.1 ≤ 2 ^ p.1.1))
      (encProd (encProd encUnary encBits) (encProd encBits encσ)) encBool :=
    ComputableInPolyTime.decide_and
      (ComputableInPolyTime.decide_eq' (encB := encUnary) (by polytime) (by polytime))
      (ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.unary_to_binary.comp hw_k)
        (ComputableInPolyTime.binary_two_pow.comp hk))
  have hsample : IsPPTOn encUnary encBits BitString.sampleList := by ppt
  have hcoins : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) (encProd encBits encσ)) encBits
      (fun p => ProbOracleComp.sample (BitString.sampleList ((width p.1.1 + 1) * (p.1.1 + 2)))) :=
    (hsample.preprocess (by polytime : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × σ) => (width p.1.1 + 1) * (p.1.1 + 2))
      (encProd (encProd encUnary encBits) (encProd encBits encσ)) encUnary)).isOraclePPTOn
  have hloop : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encσ)) encBits) encStepState
      (fun q => OracleComp.iterate (width q.1.1.1) (wordStep hash ((q.1.1.1, q.1.2.1), q.2))
        (wordInit ((q.1.1.1, q.1.2.1), q.2))) :=
    (isOraclePPTOn_iterateWordStep hh hw hpow).preprocess (by polytime [encStepInput] :
      ComputableInPolyTime (fun q : ((ℕ × List Bool) × (List Bool × σ)) × List Bool =>
        ((q.1.1.1, q.1.2.1), q.2)) _ encStepInput)
  have hguessSome : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd (encProd encUnary encBits) (encProd encBits encσ)) encBits)
        encStepState) encBool
      (fun r => ProbOracleComp.sample
        ((B r.1.1.1.1).guess r.1.1.2.2 (some (r.1.2 ++ (stepCts r.2).flatten)))) :=
    (hB.guess.preprocess (by polytime [encStepState, stepCts] : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × σ)) × List Bool) × StepState =>
        (r.1.1.1.1, (r.1.1.2.2, some (r.1.2 ++ (stepCts r.2).flatten))))
      _ (encProd encUnary (encProd encσ (encSilentOption encBits))))).isOraclePPTOn
  have hguessNone : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) (encProd encBits encσ))
      encBool (fun p => ProbOracleComp.sample ((B p.1.1).guess p.2.2 none)) :=
    (hB.guess.preprocess (by polytime : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × σ) => (p.1.1, (p.2.2, none)))
      _ (encProd encUnary (encProd encσ (encSilentOption encBits))))).isOraclePPTOn
  exact hchoose.bind_with (IsOraclePPTOn.ite hguard
    (hcoins.bind_with (hloop.bind_with hguessSome)) hguessNone)

end Efficiency

/-! ### Fixed-oracle correspondence -/

section Correspondence

private theorem flatten_ofFn_listRow (m w : ℕ) (l : List Bool) (hl : l.length = m * w) :
    (List.ofFn fun i : Fin m => BitString.listRow w i l).flatten = l := by
  induction m generalizing l with
  | zero =>
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hl
    simp [hl]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    have hrow0 : BitString.listRow w (0 : Fin (m + 1)).val l = l.take w := by
      simp only [Fin.val_zero, BitString.listRow, Nat.zero_mul, List.drop_zero]
      exact List.take_append_of_le_length (by rw [hl, Nat.succ_mul]; omega)
    have htail : (fun i : Fin m => BitString.listRow w i.succ l) =
        fun i : Fin m => BitString.listRow w i (l.drop w) := by
      funext i
      simp only [BitString.listRow, Fin.val_succ, List.drop_drop, Nat.add_mul, Nat.one_mul,
        Nat.add_comm]
    rw [hrow0, htail, ih (l.drop w) (by simp [hl, Nat.succ_mul])]
    exact List.take_append_drop w l

private theorem labelBits_zero (k : ℕ) :
    labelBits (0 : BitString (k + 1) × Bool) = List.replicate (k + 2) false := by
  rw [labelBits_apply]
  have hz : List.ofFn (0 : BitString (k + 1) × Bool).1 = List.replicate (k + 1) false := by
    simp [Pi.zero_def, Bool.zero_eq_false, List.replicate_succ]
  rw [hz, show (0 : BitString (k + 1) × Bool).2 = false from rfl, ← List.replicate_succ']

private theorem ofList_labelBits_zero (k : ℕ) :
    BitString.ofList (k + 2) (labelBits (0 : BitString (k + 1) × Bool)) = 0 := by
  rw [labelBits_zero]
  ext i
  simp [BitString.ofList, List.getD_eq_getElem?_getD, Bool.zero_eq_false]

private theorem ofList_labelBits_add {k : ℕ} (u v : BitString (k + 1) × Bool) :
    BitString.ofList (k + 2) (labelBits (u + v)) =
      BitString.ofList (k + 2) (labelBits u) + BitString.ofList (k + 2) (labelBits v) := by
  ext i
  have h1 : (labelBits u).length = k + 2 := length_labelBits u
  have h2 : (labelBits v).length = k + 2 := length_labelBits v
  simp [BitString.ofList, labelBits_add, List.getD_eq_getElem?_getD, h1, h2, Bool.add_eq_xor]

private theorem ofList_labelBits_sum {k m : ℕ} (f : Fin m → BitString (k + 1) × Bool) :
    BitString.ofList (k + 2) (labelBits (∑ i, f i)) =
      ∑ i, BitString.ofList (k + 2) (labelBits (f i)) := by
  induction m with
  | zero => simp [ofList_labelBits_zero]
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ofList_labelBits_add, ih]

private theorem labelBits_sum {k m : ℕ} (f : Fin m → BitString (k + 1) × Bool) :
    labelBits (∑ i, f i) = BitString.listXor (k + 2) (List.ofFn fun i => labelBits (f i)) := by
  rw [BitString.listXor_eq_ofFn_sum, ← ofList_labelBits_sum,
    BitString.ofFn_ofList (length_labelBits _)]

private theorem labelBits_labelOfWord_eq_take (k : ℕ) (w : List Bool) :
    labelBits (labelOfWord k w) = (w ++ List.replicate (k + 2) false).take (k + 2) := by
  have hwlen : ((w ++ List.replicate (k + 2) false).take (k + 2)).length = k + 2 := by
    simp [List.length_take]
  rw [← labelBits_labelOfWord hwlen]
  congr 1
  simp only [labelOfWord]
  congr 1
  ext i
  have hlt : i.val - w.length < k + 2 := by omega
  simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take,
    List.getElem?_append]
  split_ifs with hi hw
  · simp [hw]
  · simp [hw, hlt]
  · exact absurd i.isLt hi

private theorem getD_flatMap_two {n : ℕ} (f : ℕ → List Bool × List Bool)
    {idx : ℕ} (hidx : idx < n) (b : Bool) :
    ((List.range n).flatMap fun j => [(f j).1, (f j).2]).getD (2 * idx + b.toNat) [] =
      if b then (f idx).2 else (f idx).1 := by
  induction n generalizing idx with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlen : ((List.range n).flatMap fun j => [(f j).1, (f j).2]).length = 2 * n := by
      simp [List.length_flatMap, Nat.mul_comm]
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt : idx < n
    · rw [List.getElem?_append_left (by rw [hlen]; cases b <;> simp <;> omega),
        ← List.getD_eq_getElem?_getD]
      exact ih hlt
    · obtain rfl : idx = n := by omega
      rw [List.getElem?_append_right (by rw [hlen]; cases b <;> simp), hlen]
      cases b <;> simp

private def finIdx {m : ℕ} (j : Fin m → Bool) : ℕ :=
  BitString.binaryValue (List.ofFn j)

private theorem finIdx_lt {m : ℕ} (j : Fin m → Bool) : finIdx j < 2 ^ m := by
  simpa only [finIdx, List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn j)

private theorem finIdx_injective {m : ℕ} : Function.Injective (@finIdx m) := by
  intro j j' h
  have hlen : (List.ofFn j).length = (List.ofFn j').length := by simp
  have hlist := BitString.binaryValue_injective_of_length_eq hlen h
  funext i
  simpa using congrArg (fun l => l.getD i.val false) hlist

private theorem finIdx_snoc {t : ℕ} (j : Fin (t + 2) → Bool) :
    finIdx j = 2 * finIdx (Fin.init j) + (j (Fin.last (t + 1))).toNat := by
  have hj : List.ofFn j = List.ofFn (Fin.init j) ++ [j (Fin.last (t + 1))] := by
    conv_lhs => rw [← Fin.snoc_init_self j]
    rw [List.ofFn_succ' (Fin.snoc (Fin.init j) (j (Fin.last (t + 1)))), List.concat_eq_append]
    simp
  rw [finIdx, hj, BitString.binaryValue_snoc]
  rfl

private noncomputable def finIdxEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Equiv.ofBijective (fun j => ⟨finIdx j, finIdx_lt j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => finIdx_injective (congrArg Fin.val h), by simp⟩)

private theorem stepYsMasked_otherSum (hash : List Bool → List Bool → List Bool)
    (k t : ℕ) (x_t : Fin (t + 1) → Bool)
    (E : (Fin (t + 1) → Bool) → BitString (k + 1) × Bool) (evalLabels : List (List Bool))
    (hlen : evalLabels.length = 2 ^ (t + 1))
    (hmap : ∀ j : Fin (t + 1) → Bool, evalLabels.getD (finIdx j) [] = labelBits (E j)) :
    (∀ j : Fin (t + 1) → Bool,
      (stepYsMasked hash k t (finIdx x_t) evalLabels).getD (finIdx j) [] =
        labelBits (if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j))) ∧
    BitString.listXor (k + 2) (stepYsMasked hash k t (finIdx x_t) evalLabels) =
      labelBits (∑ j ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E j) (stepTweak k t j)) := by
  have hysM : ∀ j : Fin (t + 1) → Bool,
      (stepYsMasked hash k t (finIdx x_t) evalLabels).getD (finIdx j) [] =
        labelBits (if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j)) := by
    intro j
    have hj : finIdx j < evalLabels.length := by rw [hlen]; exact finIdx_lt j
    rw [stepYsMasked, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    have hidx : finIdx j = finIdx x_t ↔ j = x_t := ⟨fun h => finIdx_injective h, fun h => h ▸ rfl⟩
    by_cases hjx : j = x_t
    · simp only [hjx, ↓reduceIte, labelBits_zero]
    · simp only [hidx, hjx, ↓reduceIte]
      rw [hmap j, CCR.atLevel, labelBits_labelOfWord_eq_take,
        show List.ofFn (stepTweak k t j) = BitString.lowBits k t from by
          simp [stepTweak, BitString.ofFn_ofList (BitString.length_lowBits k t)]]
  refine ⟨hysM, ?_⟩
  have hlenM : (stepYsMasked hash k t (finIdx x_t) evalLabels).length = 2 ^ (t + 1) := by
    simp [stepYsMasked, hlen]
  have hlist : stepYsMasked hash k t (finIdx x_t) evalLabels =
      List.ofFn fun idx : Fin (2 ^ (t + 1)) =>
        labelBits (let j := (finIdxEquiv (t + 1)).symm idx
          if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j)) := by
    refine List.ext_getElem (by simp [hlenM]) fun idx h1 _ => ?_
    have hidx : idx < 2 ^ (t + 1) := by omega
    have hget := hysM ((finIdxEquiv (t + 1)).symm ⟨idx, hidx⟩)
    have hval : finIdx ((finIdxEquiv (t + 1)).symm ⟨idx, hidx⟩) = idx :=
      congrArg Fin.val ((finIdxEquiv (t + 1)).apply_symm_apply ⟨idx, hidx⟩)
    rw [hval] at hget
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem_ofFn] using hget
  rw [hlist, ← labelBits_sum]
  congr 1
  let g : (Fin (t + 1) → Bool) → BitString (k + 1) × Bool :=
    fun j => if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j)
  change (∑ idx, g ((finIdxEquiv (t + 1)).symm idx)) = _
  rw [Equiv.sum_comp (finIdxEquiv (t + 1)).symm g, ← Finset.add_sum_erase _ _ (Finset.mem_univ x_t)]
  simp only [g, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

private theorem listXor_two_labelBits (k : ℕ) (u v : BitString (k + 1) × Bool) :
    BitString.listXor (k + 2) [labelBits u, labelBits v] = labelBits (u + v) := by
  let _ : Module (ZMod 2) Bool := Module.compHom Bool BitString.bitEquiv.toRingHom
  have h2 : [labelBits u, labelBits v] = List.ofFn ![labelBits u, labelBits v] := by
    simp [List.ofFn_succ]
  rw [h2]
  change BitString.listXor (k + 2) (List.ofFn fun i : Fin 2 => labelBits (![u, v] i)) = _
  rw [← labelBits_sum, Fin.sum_univ_two]
  rfl

private theorem labelBits_evalStep (hash : List Bool → List Bool → List Bool)
    (k t : ℕ) (x_t : Fin (t + 1) → Bool)
    (aNew rVal : BitString (k + 1) × Bool)
    (E : (Fin (t + 1) → Bool) → BitString (k + 1) × Bool)
    (evalLabels ysMasked ys : List (List Bool))
    (hlen : evalLabels.length = 2 ^ (t + 1))
    (hmap : ∀ j : Fin (t + 1) → Bool, evalLabels.getD (finIdx j) [] = labelBits (E j))
    (hysM : ∀ j : Fin (t + 1) → Bool, ysMasked.getD (finIdx j) [] =
      labelBits (if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j)))
    (hys_eq : ys = stepYs (labelBits rVal) (finIdx x_t) evalLabels ysMasked) :
    let sumOther := ∑ j ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E j) (stepTweak k t j)
    let ct := aNew + rVal + sumOther
    let nextE := evalStep (hashAt (CCR.atLevel hash k) (stepTweak k) t) x_t aNew ct E
    ∀ j' : Fin (t + 2) → Bool,
      (stepNextEval k evalLabels ys).getD (finIdx j') [] = labelBits (nextE j') := by
  let _ : Module (ZMod 2) Bool := Module.compHom Bool BitString.bitEquiv.toRingHom
  dsimp only
  intro j'
  let j := Fin.init j'
  let b := j' (Fin.last (t + 1))
  have hj : finIdx j < evalLabels.length := by rw [hlen]; exact finIdx_lt j
  have hy : ∀ j' : Fin (t + 1) → Bool, j' = x_t → ys.getD (finIdx j') [] = labelBits rVal := by
    intro j' hj'
    have hjlt : finIdx j' < evalLabels.length := by rw [hlen]; exact finIdx_lt j'
    rw [hys_eq, stepYs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjlt]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    subst hj'; simp
  have hy_ne : ∀ j' : Fin (t + 1) → Bool, j' ≠ x_t →
      ys.getD (finIdx j') [] = labelBits (CCR.atLevel hash k (E j') (stepTweak k t j')) := by
    intro j' hj'
    have hjlt : finIdx j' < evalLabels.length := by rw [hlen]; exact finIdx_lt j'
    rw [hys_eq, stepYs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjlt]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    split_ifs with heq
    · exact absurd (finIdx_injective heq) hj'
    · rw [hysM j']
      split_ifs
      · contradiction
      · rfl
  have hsum : aNew + (aNew + rVal +
      ∑ i ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E i) (stepTweak k t i)) +
      ∑ i ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E i) (stepTweak k t i) = rVal := by
    calc _ = (aNew + aNew) + rVal +
        ((∑ i ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E i) (stepTweak k t i)) +
         (∑ i ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E i) (stepTweak k t i))) := by abel
      _ = rVal := by rw [ZModModule.add_self, ZModModule.add_self, zero_add, add_zero]
  have hget := getD_flatMap_two (fun idx =>
    (BitString.listXor (k + 2) [evalLabels.getD idx [], ys.getD idx []], ys.getD idx [])) hj b
  rw [finIdx_snoc, stepNextEval, hget]
  dsimp only [evalStep, hashAt]
  by_cases hjx : j = x_t <;> cases hb : b
  · have hb' : j' (Fin.last (t + 1)) = false := hb
    have hjx' : Fin.init j' = x_t := hjx
    simp only [hb', Bool.false_eq_true, ↓reduceIte, hjx', hsum, hmap j, hy j hjx]
    rw [hjx, listXor_two_labelBits]
  · have hb' : j' (Fin.last (t + 1)) = true := hb
    have hjx' : Fin.init j' = x_t := hjx
    simp only [hb', ↓reduceIte, hjx', hsum, hy j hjx]
  · have hb' : j' (Fin.last (t + 1)) = false := hb
    have hjx' : Fin.init j' ≠ x_t := hjx
    simp only [hb', Bool.false_eq_true, ↓reduceIte, hjx', hmap j, hy_ne j hjx,
      listXor_two_labelBits]
    rfl
  · have hb' : j' (Fin.last (t + 1)) = true := hb
    have hjx' : Fin.init j' ≠ x_t := hjx
    simp only [hb', ↓reduceIte, hjx', hy_ne j hjx]
    rfl

private theorem run_wordStep_step (hash : List Bool → List Bool → List Bool)
    (k t : ℕ) (x A : List Bool)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool)
    (st : StepState)
    (prev : (Fin t → BitString (k + 1) × Bool) ×
      ((Fin (t + 1) → Bool) → BitString (k + 1) × Bool))
    (hst1 : st.1.1 = t)
    (hstHot : st.1.2 = finIdx (BitString.ofList (t + 1) x))
    (hstLen : st.2.1.length = 2 ^ (t + 1))
    (hstMap : ∀ j : Fin (t + 1) → Bool, st.2.1.getD (finIdx j) [] = labelBits (prev.2 j))
    (hstCts : st.2.2 = List.ofFn fun i : Fin t => labelBits (prev.1 i)) :
    let x_t : Fin (t + 1) → Bool := BitString.ofList (t + 1) x
    let aNew := labelOfWord k (BitString.listRow (k + 2) (t + 1) A)
    let xNew := x.getD (t + 1) false
    let q : CCR.Query (BitString (k + 1) × Bool) (BitString k) :=
      ⟨prev.2 x_t, stepTweak k t x_t, xNew⟩
    let ct := aNew + O q + ∑ j ∈ Finset.univ.erase x_t,
      CCR.atLevel hash k (prev.2 j) (stepTweak k t j)
    let nextE := evalStep (hashAt (CCR.atLevel hash k) (stepTweak k) t) x_t aNew ct prev.2
    let nextLabels := (stepCont hash ((k, x), A) st (labelBits (O q))).2.1
    ProbOracleComp.run (wordStep hash ((k, x), A) st)
        ((CCR.codec k).wordOracle fun q => pure (O q)) =
      pure ((t + 1, finIdx (BitString.ofList (t + 2) x)),
        (nextLabels, List.ofFn fun i : Fin (t + 1) =>
          labelBits ((Fin.snoc (α := fun _ => _) prev.1 ct) i))) ∧
    nextLabels.length = 2 ^ (t + 2) ∧
    (∀ j' : Fin (t + 2) → Bool, nextLabels.getD (finIdx j') [] = labelBits (nextE j')) := by
  dsimp only
  set x_t : Fin (t + 1) → Bool := BitString.ofList (t + 1) x
  set aNew := labelOfWord k (BitString.listRow (k + 2) (t + 1) A)
  set xNew := x.getD (t + 1) false
  set q : CCR.Query (BitString (k + 1) × Bool) (BitString k) :=
    ⟨prev.2 x_t, stepTweak k t x_t, xNew⟩
  set ct := aNew + O q + ∑ j ∈ Finset.univ.erase x_t,
    CCR.atLevel hash k (prev.2 j) (stepTweak k t j)
  have hreq : ((), stepReq ((k, x), A) st) = (CCR.codec k).encodeQuery q := by
    refine Prod.ext rfl ?_
    simp only [stepReq, hst1, hstHot, hstMap x_t, CCR.codec]
    congr 1
    · rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [show List.ofFn q.tweak = BitString.lowBits k t from by
        simp [q, stepTweak, BitString.ofFn_ofList (BitString.length_lowBits k t)]]
  have hrun : ProbOracleComp.run (wordStep hash ((k, x), A) st)
      ((CCR.codec k).wordOracle fun q => pure (O q)) =
      pure (stepCont hash ((k, x), A) st (labelBits (O q))) := by
    simp only [wordStep, ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
      ProbOracleComp.run_pure]
    rw [hreq, CCR.wordOracle_codec_encodeQuery, map_pure, pure_bind,
      List.take_of_length_le (length_labelBits _).le]
  obtain ⟨hysM, hotherSum⟩ := stepYsMasked_otherSum hash k t x_t prev.2 st.2.1 hstLen hstMap
  have hr : ((labelBits (O q) ++ List.replicate (k + 2) false).take (k + 2)) = labelBits (O q) := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hctWord : BitString.listXor (k + 2)
      [BitString.listRow (k + 2) (t + 1) A, labelBits (O q),
        BitString.listXor (k + 2) (stepYsMasked hash k t (finIdx x_t) st.2.1)] = labelBits ct := by
    rw [← labelBits_labelOfWord (BitString.length_listRow (k + 2) (t + 1) A), hotherSum]
    change BitString.listXor (k + 2) (List.ofFn fun i : Fin 3 =>
      labelBits (![aNew, O q, _] i)) = _
    rw [← labelBits_sum, Fin.sum_univ_three]
    rfl
  have hhot : 2 * st.1.2 + (if xNew then 1 else 0) = finIdx (BitString.ofList (t + 2) x) := by
    rw [hstHot, finIdx_snoc]
    have hinit : Fin.init (BitString.ofList (t + 2) x) = x_t := by
      ext i; simp [x_t, Fin.init, BitString.ofList]
    have hlast : (BitString.ofList (t + 2) x) (Fin.last (t + 1)) = xNew := by
      simp [xNew, BitString.ofList]
    rw [hinit, hlast]
    cases xNew <;> simp
  have hcts' : st.2.2 ++ [labelBits ct] =
      List.ofFn fun i : Fin (t + 1) =>
        labelBits ((Fin.snoc (α := fun _ => _) prev.1 ct) i) := by
    rw [hstCts, ← List.concat_eq_append, List.ofFn_succ' (fun i : Fin (t + 1) =>
      labelBits ((Fin.snoc (α := fun _ => _) prev.1 ct) i))]
    simp [Fin.snoc_last]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun]
    refine congrArg pure (Prod.ext (Prod.ext (by simp [stepCont, hst1]) ?_) (Prod.ext rfl ?_))
    · simpa only [stepCont, hst1] using hhot
    · dsimp only [stepCont]
      rw [hst1, hstHot, hr, hctWord, hcts']
  · simp [stepCont, stepNextEval, hstLen, pow_succ', Nat.mul_comm]
  · simpa only [stepCont, hst1, hstHot, hr] using
      labelBits_evalStep hash k t x_t aNew (O q) prev.2 st.2.1
        (stepYsMasked hash k t (finIdx x_t) st.2.1) _ hstLen hstMap hysM rfl

private def typedSteps (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) :
    (c : ℕ) → (Fin (c + 1) → Bool) → (Fin (c + 1) → BitString (k + 1) × Bool) →
      (Fin c → BitString (k + 1) × Bool) ×
        ((Fin (c + 1) → Bool) → BitString (k + 1) × Bool)
  | 0, _, A => (Fin.elim0, fun _ => A 0)
  | c + 1, x, A =>
    let prev := typedSteps hash k O c (Fin.init x) (Fin.init A)
    let ct := A (Fin.last (c + 1)) + O ⟨prev.2 (Fin.init x), stepTweak k c (Fin.init x),
      x (Fin.last (c + 1))⟩ + ∑ j ∈ Finset.univ.erase (Fin.init x),
        CCR.atLevel hash k (prev.2 j) (stepTweak k c j)
    (Fin.snoc prev.1 ct,
      evalStep (hashAt (CCR.atLevel hash k) (stepTweak k) c) (Fin.init x)
        (A (Fin.last (c + 1))) ct prev.2)

private theorem run_oracleSteps (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) (c : ℕ)
    (x : Fin (c + 1) → Bool) (A : Fin (c + 1) → BitString (k + 1) × Bool) :
    ProbOracleComp.run (oracleSteps (CCR.atLevel hash k) (stepTweak k) c x A)
        (fun q => pure (O q)) =
      pure (typedSteps hash k O c x A) := by
  induction c with
  | zero => simp [oracleSteps, typedSteps, ProbOracleComp.run_pure]
  | succ c ih =>
    simp [oracleSteps, typedSteps, ProbOracleComp.run_bind, ProbOracleComp.run_query, ih]

private theorem ofList_init (c : ℕ) (x : List Bool) :
    Fin.init (BitString.ofList (c + 2) x) = BitString.ofList (c + 1) x := by
  ext i; simp [Fin.init, BitString.ofList]

private theorem run_iterate_wordStep (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (x A : List Bool)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) (c : ℕ) :
    let typed := typedSteps hash k O c (BitString.ofList (c + 1) x)
      (fun i => labelOfWord k (BitString.listRow (k + 2) i A))
    ∃ evalLabels : List (List Bool),
      ProbOracleComp.run (OracleComp.iterate c (wordStep hash ((k, x), A)) (wordInit ((k, x), A)))
          ((CCR.codec k).wordOracle fun q => pure (O q)) =
        pure ((c, finIdx (BitString.ofList (c + 1) x)),
          (evalLabels, List.ofFn fun i : Fin c => labelBits (typed.1 i))) ∧
      evalLabels.length = 2 ^ (c + 1) ∧
      (∀ j : Fin (c + 1) → Bool, evalLabels.getD (finIdx j) [] = labelBits (typed.2 j)) := by
  induction c with
  | zero =>
    let a0 := BitString.listRow (k + 2) 0 A
    refine ⟨[a0, a0], ?_, by simp, ?_⟩
    · simp only [OracleComp.iterate_zero, ProbOracleComp.run_pure, wordInit, List.ofFn_zero]
      congr 2
      simp only [finIdx, BitString.binaryValue, BitString.ofList, List.ofFn_succ, List.ofFn_zero,
        List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add, Fin.val_cast, Fin.val_zero,
        List.getD_eq_getElem?_getD]
      cases x[0]?.getD false <;> rfl
    · intro j
      have hj : finIdx j = (j 0).toNat := by
        simp [finIdx, BitString.binaryValue, List.ofFn_succ, List.ofFn_zero]
      simp only [typedSteps, Fin.val_zero, hj,
        labelBits_labelOfWord (BitString.length_listRow (k + 2) 0 A)]
      cases j 0 <;> rfl
  | succ c ih =>
    obtain ⟨evalLabels, hrun, hlen, hmap⟩ := ih
    let prev := typedSteps hash k O c (BitString.ofList (c + 1) x)
      (fun i => labelOfWord k (BitString.listRow (k + 2) i A))
    obtain ⟨hstep, hlen', hmap'⟩ := run_wordStep_step hash k c x A O
      ((c, finIdx (BitString.ofList (c + 1) x)),
        (evalLabels, List.ofFn fun i : Fin c => labelBits (prev.1 i)))
      prev rfl rfl hlen hmap rfl
    have heq : typedSteps hash k O (c + 1) (BitString.ofList (c + 2) x)
        (fun i => labelOfWord k (BitString.listRow (k + 2) i A)) =
        (Fin.snoc prev.1 (labelOfWord k (BitString.listRow (k + 2) (c + 1) A) +
          O ⟨prev.2 (BitString.ofList (c + 1) x), stepTweak k c (BitString.ofList (c + 1) x),
            x.getD (c + 1) false⟩ + ∑ j ∈ Finset.univ.erase (BitString.ofList (c + 1) x),
              CCR.atLevel hash k (prev.2 j) (stepTweak k c j)),
          evalStep (hashAt (CCR.atLevel hash k) (stepTweak k) c) (BitString.ofList (c + 1) x)
            (labelOfWord k (BitString.listRow (k + 2) (c + 1) A))
            (labelOfWord k (BitString.listRow (k + 2) (c + 1) A) +
              O ⟨prev.2 (BitString.ofList (c + 1) x), stepTweak k c (BitString.ofList (c + 1) x),
                x.getD (c + 1) false⟩ + ∑ j ∈ Finset.univ.erase (BitString.ofList (c + 1) x),
                  CCR.atLevel hash k (prev.2 j) (stepTweak k c j))
            prev.2) := by
      simp only [typedSteps, ofList_init]
      rfl
    refine ⟨_, ?_, hlen', ?_⟩
    · rw [OracleComp.iterate_succ, ProbOracleComp.run_bind, hrun, pure_bind, heq]
      exact hstep
    · intro j'
      rw [heq]
      exact hmap' j'

private theorem uniformList_map_labelOfWord (k n : ℕ) :
    (BitString.uniformList (n * (k + 2))).map
        (fun word (i : Fin n) => labelOfWord k (BitString.listRow (k + 2) i word)) =
      PMF.uniformOfFintype (Fin n → BitString (k + 1) × Bool) := by
  have hcomp : (fun word (i : Fin n) => labelOfWord k (BitString.listRow (k + 2) i word)) =
      ((Equiv.arrowCongr (Equiv.refl (Fin n)) (labelEquiv k)) : _ → _) ∘
        fun word i => BitString.ofList (k + 2) (BitString.listRow (k + 2) (Equiv.refl (Fin n) i)
          word) := rfl
  rw [hcomp, ← PMF.map_comp, BitString.uniformList_map_listRow_equiv,
    PMF.uniformOfFintype_map_equiv]

/-- **Word-to-typed correspondence.** Against every fixed oracle `O`, running the word reduction
at parameter `k` through `CCR.codec k` runs `B.choose ()` and, when `x.length = width k + 1` and
`width k ≤ 2 ^ k`, runs `BinaryToOneHot.reduction` with `CCR.atLevel hash k` and `stepTweak k`
on `BitString.ofList (width k + 1) x` and `B`'s guess on `oneHotViewWord`; otherwise it runs `B`'s
guess on `none`. -/
private theorem eval_run_oneHotReduction {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) (k : ℕ)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) :
    ProbComp.eval (((CCR.codec k).adapt (oneHotReduction hash width B k [])).run
        fun q => pure (O q)) =
      (ProbComp.eval ((B k).choose ())).bind fun (x, st) =>
        if x.length = width k + 1 ∧ width k ≤ 2 ^ k then
          ProbComp.eval ((BinaryToOneHot.reduction (CCR.atLevel hash k) (stepTweak k) (width k)
            (BitString.ofList (width k + 1) x)
            (fun view => (B k).guess st (some (oneHotViewWord view)))).run fun q => pure (O q))
        else ProbComp.eval ((B k).guess st none) := by
  simp only [oneHotReduction, OracleCodec.run_adapt, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨x, st⟩ => ?_)
  dsimp only
  split_ifs with hguard
  · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, BinaryToOneHot.reduction, run_oracleSteps, pure_bind,
      BitString.eval_sampleList]
    rw [← uniformList_map_labelOfWord k (width k + 1), PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun A hA => ?_
    have hAlen : A.length = (width k + 1) * (k + 2) :=
      BitString.length_of_mem_support_uniformList hA
    obtain ⟨evalLabels, hrun, -, -⟩ := run_iterate_wordStep hash k x A O (width k)
    rw [hrun, ProbComp.eval_pure, PMF.pure_bind]
    congr 3
    have hleft : (List.ofFn fun i : Fin (width k + 1) =>
        labelBits (labelOfWord k (BitString.listRow (k + 2) i.val A))).flatten = A := by
      have hfn : (fun i : Fin (width k + 1) =>
          labelBits (labelOfWord k (BitString.listRow (k + 2) i.val A))) =
          fun i : Fin (width k + 1) => BitString.listRow (k + 2) i.val A := funext fun i =>
        labelBits_labelOfWord (BitString.length_listRow _ _ _)
      rw [hfn, flatten_ofFn_listRow (width k + 1) (k + 2) A hAlen]
    simp only [stepCts, oneHotViewWord, hleft]
  · simp only [ProbOracleComp.run_sample]

end Correspondence

/-! ### Asymptotic obliviousness -/

section Asymptotic

private theorem eval_oneHotSimWord (k n : ℕ) :
    ProbComp.eval (oneHotSimWord k n) =
      (ProbComp.eval (BinaryToOneHot.simulate (L := BitString (k + 1) × Bool) n)).map
        oneHotViewWord := by
  have hmul : (2 * n + 1) * (k + 2) = (n + 1) * (k + 2) + n * (k + 2) := by ring
  rw [oneHotSimWord, BitString.eval_sampleList, hmul, BitString.uniformList_add]
  simp only [BinaryToOneHot.simulate, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.map_bind, ← uniformList_map_labelOfWord k (n + 1), PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun wA hwA => ?_
  dsimp only [Function.comp_def]
  rw [PMF.map_bind, ← uniformList_map_labelOfWord k n, PMF.bind_map, ← PMF.bind_pure_comp]
  simp only [Function.comp_def, PMF.map, PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun wCt hwCt => ?_
  have hwA' : wA.length = (n + 1) * (k + 2) := BitString.length_of_mem_support_uniformList hwA
  have hwCt' : wCt.length = n * (k + 2) := BitString.length_of_mem_support_uniformList hwCt
  simp only [oneHotViewWord]
  have h1 : (List.ofFn fun i : Fin (n + 1) =>
      labelBits (labelOfWord k (BitString.listRow (k + 2) i.val wA))).flatten = wA := by
    have hfn : (fun i : Fin (n + 1) =>
        labelBits (labelOfWord k (BitString.listRow (k + 2) i.val wA))) =
        fun i : Fin (n + 1) => BitString.listRow (k + 2) i.val wA := funext fun i =>
      labelBits_labelOfWord (BitString.length_listRow _ _ _)
    rw [hfn, flatten_ofFn_listRow (n + 1) (k + 2) wA hwA']
  have h2 : (List.ofFn fun i : Fin n =>
      labelBits (labelOfWord k (BitString.listRow (k + 2) i.val wCt))).flatten = wCt := by
    have hfn : (fun i : Fin n =>
        labelBits (labelOfWord k (BitString.listRow (k + 2) i.val wCt))) =
        fun i : Fin n => BitString.listRow (k + 2) i.val wCt := funext fun i =>
      labelBits_labelOfWord (BitString.length_listRow _ _ _)
    rw [hfn, flatten_ofFn_listRow n (k + 2) wCt hwCt']
  rw [h1, h2]

/-- Whenever `width k ≤ 2 ^ k`, the word obliviousness advantage equals the finite CCR advantage
of `oneHotReduction` read through `CCR.codec k`. -/
theorem oneHotObvAdvantage_eq {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) {k : ℕ} (hw : width k ≤ 2 ^ k) :
    oneHotObvAdvantage hash width B k =
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (oneHotReduction hash width B k [])) := by
  let _ : Module (ZMod 2) Bool := Module.compHom Bool BitString.bitEquiv.toRingHom
  have hreal : ProbComp.eval (PRF.realExperiment
      (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
      ((CCR.codec k).adapt (oneHotReduction hash width B k []))) =
      oneHotRealExperiment hash width B k := by
    simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_run_oneHotReduction, hw, and_true]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ⟨x, st⟩ => ?_)
    dsimp only
    split_ifs
    · rw [← realGame_reduction (CCR.atLevel hash k) (stepTweak k) CCR.offset (width k)
        (BitString.ofList (width k + 1) x)]
      simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    · rw [PMF.bind_const]
  have hideal : ProbComp.eval (PRF.idealExperiment
      ((CCR.codec k).adapt (oneHotReduction hash width B k []))) =
      oneHotSimExperiment width B k := by
    simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_run_oneHotReduction, hw, and_true]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ⟨x, st⟩ => ?_)
    dsimp only
    split_ifs
    · have hid := idealGame_reduction (CCR.atLevel hash k) (stepTweak k) (width k)
        (fun _ _ _ _ ht ht' => stepTweak_injective hw ht ht')
        (BitString.ofList (width k + 1) x)
        (fun view => (B k).guess st (some (oneHotViewWord view)))
      simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform] at hid
      rw [hid]
      simp only [simGame, eval_oneHotSimWord, ProbComp.eval_bind, PMF.bind_map]
      rfl
    · rw [PMF.bind_const]
  rw [oneHotObvAdvantage, CCR.advantage, PRF.advantage, hreal, hideal]

private theorem eventually_width_le_two_pow {width : ℕ → ℕ}
    (hpow : PolynomiallyBounded fun k => 2 ^ width k) :
    ∀ᶠ k in Filter.atTop, width k ≤ 2 ^ k := by
  obtain ⟨d, hd⟩ := hpow
  have hlarge : ∀ᶠ k in Filter.atTop, 4 * (max d 1) ^ 2 ≤ k :=
    Filter.eventually_ge_atTop (4 * (max d 1) ^ 2)
  filter_upwards [hd, hlarge, Filter.eventually_ge_atTop 1] with k hk hbig hk1
  have h1 : width k ≤ 2 ^ width k := Nat.lt_two_pow_self.le
  have h2 : k ^ d ≤ k ^ max d 1 := Nat.pow_le_pow_right hk1 (le_max_left d 1)
  have h3 : k ^ max d 1 ≤ 2 ^ k := Nat.pow_le_two_pow (le_max_right d 1) hbig
  exact h1.trans (hk.trans (h2.trans h3))

/-- **Asymptotic obliviousness of logarithmic-width binary-to-one-hot garbling.** Under circular
correlation robustness of `hash`, for any unary-polytime width schedule `width` whose label budget
`fun k => 2 ^ width k` is polynomially bounded, no uniform strict PPT adversary distinguishes real
`bin-to-hot` views from uniform simulated view words with non-negligible advantage. -/
theorem CircularCorrelationRobust.negligible_oneHotObvAdvantage
    {hash : List Bool → List Bool → List Bool} (hccr : CircularCorrelationRobust hash)
    {width : ℕ → ℕ} (hw : ComputableInPolyTime width encUnary encUnary)
    (hpow : PolynomiallyBounded fun k => 2 ^ width k) {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → OneHotAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encσ B) :
    Negligible fun k => oneHotObvAdvantage hash width B k := by
  have hCCR := hccr.negligible_advantage (isOraclePPT_oneHotReduction hccr.polyTime hw hpow hB)
    (isTweakUnique_oneHotReduction hash width B)
  have hev : ∀ᶠ k in Filter.atTop, oneHotObvAdvantage hash width B k =
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (oneHotReduction hash width B k [])) := by
    filter_upwards [eventually_width_le_two_pow hpow] with k hk
    exact oneHotObvAdvantage_eq hash width B hk
  intro d
  refine (hCCR d).congr' ?_
  filter_upwards [hev] with k hk
  simp [hk]

/-- **Wrapped obliviousness statement:** logarithmic-width `bin-to-hot` satisfies `OneHotObvSecure`
under `CircularCorrelationRobust`. -/
theorem CircularCorrelationRobust.oneHotObvSecure {hash : List Bool → List Bool → List Bool}
    (hccr : CircularCorrelationRobust hash) {width : ℕ → ℕ}
    (hw : ComputableInPolyTime width encUnary encUnary)
    (hpow : PolynomiallyBounded fun k => 2 ^ width k) : OneHotObvSecure hash width :=
  fun _ _ _ hB => CircularCorrelationRobust.negligible_oneHotObvAdvantage hccr hw hpow hB

end Asymptotic

end Cslib.Crypto.Garbling.BinaryToOneHot
