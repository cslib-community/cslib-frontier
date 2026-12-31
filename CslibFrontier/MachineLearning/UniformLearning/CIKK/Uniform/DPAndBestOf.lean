/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Density
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.MachineLearning.UniformLearning.BestOf
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.Uniform.CircuitCompiler
public import CslibFrontier.MachineLearning.UniformLearning.MembershipOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Repeat
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Sampling.SubsetUnranking
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform direct-product reconstruction and empirical best-of-`R` confidence boosting

Provides two uniform `IsOraclePPTOn` components for the CIKK learning framework
[CarmosinoImpagliazzoKabanetsKolokolova2016]:

1. **Empirical best-of-`R` confidence boosting (`bestOfCircuitCode`)**: runs any membership-oracle
   `IsOraclePPTOn` circuit-code learner `R` independent times, evaluates every candidate on `S`
   fresh uniform membership queries, and outputs a candidate maximizing empirical agreement.
   Certifies `IsOraclePPTOn`, exact query budget `R * q + S`, output-support preservation, and
   Hoeffding confidence boosting.
2. **Uniform direct-product reconstruction (`dpReconstructCode`)**
   [ImpagliazzoJaiswalKabanetsWigderson2010, Theorem 1.2],
   [CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 4.1, p. 10:14]: given a `k`-output De
   Morgan circuit code `C'` agreeing with `f^k` on a `δ` fraction of tuples, samples a fixed
   `s`-subset indicator via `Cslib.Probability.sampleSubsetProgram`, a base tuple `b₀`, and `m`
   trials `v` via `Cslib.ProbComp.sampleModIndex`, and emits a compiled single-output De Morgan
   circuit code implementing `Cslib.Circuits.Boolean.DirectProduct.dpDecode`. Certifies
   `IsOraclePPTOn`, `0` queries, polynomial De Morgan circuit size, and learning probability at
   least `δ / 8 - (m + 1) * 2^(-attempts)`. Following `DirectProduct.Density`, this uses the
   library's uniform `k`-tuple formulation and library-derived constants (`64 / ε`, `16 / δ`,
   `δ / 8 - (m + 1) * 2^(-attempts)`) rather than IJKW's `k`-set formulation and constants.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.codeError`, `bestOfCircuitCode`: raw-code error and
  uniform empirical best-of-`R` oracle learner.
* `Cslib.MachineLearning.UniformLearning.DPReconstructInput`, `encDPReconstructInput`,
  `dpReconstructProb`, `dpReconstructCode`: uniform direct-product reconstructor.

## Main results

* `Cslib.MachineLearning.UniformLearning.isOraclePPTOn_bestOfCircuitCode`,
  `isQueryBounded_bestOfCircuitCode`, `mem_support_bestOfCircuitCode`,
  `exists_circuit_of_mem_support_bestOfCircuitCode_zero`, `bestOfCircuitCode_learns`,
  `bestOfCircuitCode_learns_of_success`, `bestOfCircuitCode_learns_of_weak`,
  `isQueryBounded_mapM_query_take`, `run_mapM_membership`.
* `Cslib.MachineLearning.UniformLearning.dpReconstructCode_eq`, `isPPTOn_dpReconstructProb`,
  `isOraclePPTOn_dpReconstructCode`, `isQueryBounded_dpReconstructCode`,
  `exists_size_dpReconstructCode_le`, `dpReconstructCode_learns` (CIKK Theorem 4.1).

## Notation

Registers scoped `grind` rules in `Cslib.MachineLearning.UniformLearning` for `codeError` and
`dpReconstructCode`. Activate them with `open scoped Cslib.MachineLearning.UniformLearning`.

## References

* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning Algorithms from Natural
  Proofs*, CCC 2016][CarmosinoImpagliazzoKabanetsKolokolova2016], Theorem 4.1 (p. 10:14).
* [R. Impagliazzo, R. Jaiswal, V. Kabanets, A. Wigderson, *Uniform Direct Product Theorems:
  Simplified, Optimized, and Derandomized*, SIAM J. Comput. 2010]
  [ImpagliazzoJaiswalKabanetsWigderson2010], Theorem 1.2.
* Builds on `CslibFrontier.MachineLearning.UniformLearning.MembershipOracle` (Olivia Daniels),
  `CslibFrontier.Computability.Probabilistic.Sampling.SubsetUnranking` (Edward Lockhart),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure`
  (Christian Reitwiessner), `CslibFrontier.Computability.Probabilistic.Oracle.Time` (Karn Seth),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`
  (Erik Demaine), and `CslibFrontier.Probability.PMF.{Bind,EventBind,Uniform}`
  (Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Renfei Zhou).
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Encoding
open Cslib.Probability Cslib.Circuits.Boolean.DirectProduct Finset
open Turing Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal Cslib.Probability.PMF

/-! ### Empirical agreement and uniform best-of-`R` confidence booster -/

/-- Uniform disagreement error of a raw single-output De Morgan circuit code against `f`. -/
noncomputable def codeError (n : ℕ) (f : BooleanFunction n) (code : CircuitCode) : ℝ :=
  uniformError f (fun x => evalSingleCode code (List.ofFn x))

/-- Unfolding lemma for `codeError` on arbitrary raw circuit codes. -/
theorem codeError_eq (n : ℕ) (f : BooleanFunction n) (code : CircuitCode) :
    codeError n f code = uniformError f (fun x => evalSingleCode code (List.ofFn x)) := by
  simp [codeError]

/-- On the code of a typed circuit `c`, `codeError` is the uniform error of `c`. -/
@[simp, scoped grind =]
theorem codeError_code {n : ℕ} (f : BooleanFunction n) (c : Circuit signature n 1) :
    codeError n f c.code = uniformError f (fun x => c.eval interpretation x 0) := by
  simp [codeError]

private def agreeCountCode (code : CircuitCode) (pts : List (List Bool)) (labels : List Bool) :
    ℕ :=
  (pts.zip labels).countP fun p => evalSingleCode code p.1 == p.2

@[local fun_prop]
private theorem computableInPolyTime_agreeCountCode {α : Type} {encIn : α ↪ List Bool}
    {code : α → CircuitCode} {pts : α → List (List Bool)} {labels : α → List Bool}
    (hcode : ComputableInPolyTime code encIn encCode)
    (hpts : ComputableInPolyTime pts encIn (encList encBits))
    (hlabels : ComputableInPolyTime labels encIn encBits) :
    ComputableInPolyTime (fun a => agreeCountCode (code a) (pts a) (labels a)) encIn encUnary := by
  have _ : ComputableInPolyTime labels encIn (encList encBool) := bitsToList.comp hlabels
  realize_ppt [agreeCountCode]

private def selectBestStep (pts : List (List Bool)) (labels : List Bool)
    (acc : CircuitCode × ℕ) (c : CircuitCode) : CircuitCode × ℕ :=
  let sc := agreeCountCode c pts labels
  if acc.2 < sc then (c, sc) else acc

private def defaultCircuitCode : CircuitCode := ([(Op.const false, [])], [0])

private def selectBestCode (cands : List CircuitCode) (pts : List (List Bool))
    (labels : List Bool) : CircuitCode :=
  match cands with
  | [] => defaultCircuitCode
  | c₀ :: cs => (cs.foldl (selectBestStep pts labels) (c₀, agreeCountCode c₀ pts labels)).1

private theorem foldl_selectBest_spec (pts : List (List Bool)) (labels : List Bool) :
    ∀ (cs : List CircuitCode) (acc : CircuitCode × ℕ),
      acc.2 = agreeCountCode acc.1 pts labels →
      let res := cs.foldl (selectBestStep pts labels) acc
      (res.1 = acc.1 ∨ res.1 ∈ cs) ∧ res.2 = agreeCountCode res.1 pts labels ∧
        acc.2 ≤ res.2 ∧ ∀ c ∈ cs, agreeCountCode c pts labels ≤ res.2
  | [], acc, hacc => ⟨Or.inl rfl, hacc, le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | c :: cs, acc, hacc => by
    dsimp only [List.foldl_cons, selectBestStep]
    split_ifs with hlt
    · obtain ⟨hm, hs, hg, ha⟩ := foldl_selectBest_spec pts labels cs
        (c, agreeCountCode c pts labels) rfl
      refine ⟨hm.elim (fun h => Or.inr (h ▸ List.mem_cons_self)) (Or.inr ∘ List.mem_cons_of_mem c),
        hs, ?_, fun x hx => (List.mem_cons.mp hx).elim (· ▸ hg) (ha x)⟩
      dsimp at hg
      omega
    · obtain ⟨hm, hs, hg, ha⟩ := foldl_selectBest_spec pts labels cs acc hacc
      refine ⟨hm.elim Or.inl (Or.inr ∘ List.mem_cons_of_mem c), hs, hg, fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => h ▸ by omega) (ha x)⟩

private theorem selectBestCode_mem {cands : List CircuitCode} (hne : cands ≠ [])
    (pts : List (List Bool)) (labels : List Bool) :
    selectBestCode cands pts labels ∈ cands := by
  cases cands with
  | nil => exact (hne rfl).elim
  | cons c₀ cs =>
    rcases (foldl_selectBest_spec pts labels cs (c₀, agreeCountCode c₀ pts labels) rfl).1 with
      h0 | hcs
    · rw [selectBestCode, h0]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem c₀ hcs

private theorem agreeCountCode_le_selectBestCode {cands : List CircuitCode} {c : CircuitCode}
    (hc : c ∈ cands) (pts : List (List Bool)) (labels : List Bool) :
    agreeCountCode c pts labels ≤ agreeCountCode (selectBestCode cands pts labels) pts labels := by
  cases cands with
  | nil => exact (List.not_mem_nil hc).elim
  | cons c₀ cs =>
    obtain ⟨_, hsc, hge, hall⟩ :=
      foldl_selectBest_spec pts labels cs (c₀, agreeCountCode c₀ pts labels) rfl
    dsimp only [selectBestCode]
    rw [← hsc]
    exact (List.mem_cons.mp hc).elim (· ▸ hge) (hall c)

private theorem selectBest_acc_length_le (cands : List CircuitCode) (pts : List (List Bool))
    (labels : List Bool) (i : ℕ) :
    let c0 := cands.headD defaultCircuitCode
    let acc := (cands.tail.take i).foldl (selectBestStep pts labels)
      (c0, agreeCountCode c0 pts labels)
    (encProd encCode encUnary acc).length ≤
      2 * ((encList encCode cands).length + (encCode defaultCircuitCode).length) + 1 +
        pts.length := by
  intro c0 acc
  obtain ⟨hmem, hsc, _, _⟩ := foldl_selectBest_spec pts labels (cands.tail.take i)
    (c0, agreeCountCode c0 pts labels) rfl
  have hsc_le : acc.2 ≤ pts.length := by
    rw [hsc, agreeCountCode]
    exact List.countP_le_length.trans (by simp)
  have hc_le : (encCode acc.1).length ≤
      (encList encCode cands).length + (encCode defaultCircuitCode).length := by
    rcases hmem with h0 | htake
    · rw [h0]
      cases hc : cands with
      | nil => simp [c0, hc]
      | cons x xs =>
        have hx := length_le_encList_of_mem encCode (a := x) (l := x :: xs) List.mem_cons_self
        simp only [c0, hc, List.headD_cons]
        omega
    · exact (length_le_encList_of_mem encCode
        (List.mem_of_mem_tail (List.mem_of_mem_take htake))).trans (Nat.le_add_right _ _)
  rw [Turing.MultiTapeTM.encProd_apply, List.length_append, length_delimit, encUnary_apply,
    List.length_replicate]
  omega

@[local fun_prop]
private theorem computableInPolyTime_selectBestCode {α : Type} {encIn : α ↪ List Bool}
    {cands : α → List CircuitCode} {pts : α → List (List Bool)} {labels : α → List Bool}
    (hcands : ComputableInPolyTime cands encIn (encList encCode))
    (hpts : ComputableInPolyTime pts encIn (encList encBits))
    (hlabels : ComputableInPolyTime labels encIn encBits) :
    ComputableInPolyTime (fun a => selectBestCode (cands a) (pts a) (labels a)) encIn encCode := by
  let encP := encProd (encList encBits) encBits
  let encS := encProd encCode encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × (CircuitCode × ℕ)) × CircuitCode =>
        selectBestStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd encP encS) encCode) encS := by
    realize_ppt [selectBestStep]
  have hB : PolyBounded (fun a => (encIn a).length)
      (fun a => 2 * ((encList encCode (cands a)).length + (encCode defaultCircuitCode).length) +
        1 + (pts a).length) := by
    have _ := hcands.polyBounded_length
    have _ := hpts.polyBounded_length.mono fun a => length_le_length_encList encBits (pts a)
    growth_poly
  have hfold := foldlWith (encIn := encIn) (encP := encP) (encA := encCode)
    (encB := encS) (encL := encList encCode) (par := fun a => (pts a, labels a))
    (list := fun a => (cands a).tail) (init := fun a =>
      ((cands a).headD defaultCircuitCode,
        agreeCountCode ((cands a).headD defaultCircuitCode) (pts a) (labels a)))
    (step := fun p acc c => selectBestStep p.1 p.2 acc c)
    (hpts.prod hlabels) (by polytime) (by realize_ppt) hstep hB fun a i _ =>
      selectBest_acc_length_le (cands a) (pts a) (labels a) i
  refine (ComputableInPolyTime.ite'
    (by polytime : ComputableInPolyTime (fun a => (cands a).isEmpty) encIn encBool)
    (const defaultCircuitCode) hfold.fst').of_enc_eq fun a => ?_
  cases cands a <;> simp [selectBestCode]

private noncomputable def bestOfValidate (cands : List CircuitCode) (pts : List (List Bool)) :
    FunctionOracleComp Unit CircuitCode := do
  let replies ← pts.mapM fun x => List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)
  pure (selectBestCode cands pts (replies.map fun r => r.getD 0 false))

/-- **Uniform empirical best-of-`R` booster**: runs `A a` independently `runs a` times, samples
`samples a` uniform `n a`-bit points, queries the membership oracle on each, and outputs a
candidate circuit code with maximum empirical agreement. -/
noncomputable def bestOfCircuitCode {α : Type} (A : α → FunctionOracleComp Unit CircuitCode)
    (n runs samples : α → ℕ) (a : α) : FunctionOracleComp Unit CircuitCode := do
  let cands ← OracleComp.replicate (runs a) (A a)
  let pts ← OracleComp.replicate (samples a) (ProbOracleComp.sample (BitString.sampleList (n a)))
  bestOfValidate cands pts

/-- **`IsOraclePPTOn` certification for `bestOfCircuitCode`**. -/
theorem isOraclePPTOn_bestOfCircuitCode {α : Type} {encIn : α ↪ List Bool}
    {A : α → FunctionOracleComp Unit CircuitCode} {n runs samples : α → ℕ}
    (hA : IsOraclePPTOn encIn encCode A)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hruns : ComputableInPolyTime runs encIn encUnary)
    (hsamples : ComputableInPolyTime samples encIn encUnary) :
    IsOraclePPTOn encIn encCode (bestOfCircuitCode A n runs samples) := by
  have hcands := hA.replicate hruns
  have hpt1 : IsOraclePPTOn (Operation := Unit) (encProd encIn (encList encCode)) encBits
      (fun p => ProbOracleComp.sample (BitString.sampleList (n p.1))) :=
    (isPPTOn_sampleList.preprocess (hn.comp (fst encIn (encList encCode)))).isOraclePPTOn
      (Operation := Unit)
  have hpts := hpt1.replicate (hsamples.comp (fst encIn (encList encCode)))
  have hq : IsOraclePPTOn (encProd (encProd encIn (encList encCode)) (encList encBits))
      (encList encBits)
      (fun p => p.2.mapM fun x => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)) :=
    IsOraclePPTOn.mapM_query_take (Operation := Unit) () (snd _ _) (const 1)
  let encAll := encProd (encProd (encProd encIn (encList encCode)) (encList encBits))
    (encList encBits)
  have hpost : ComputableInPolyTime
      (fun p : ((α × List CircuitCode) × List (List Bool)) × List (List Bool) =>
        selectBestCode p.1.1.2 p.1.2 (p.2.map fun r => r.getD 0 false)) encAll encCode := by
    realize_ppt
  exact hcands.bind_with (hpts.bind_with
    (hq.bind_with (hpost.isPPTOn.isOraclePPTOn (Operation := Unit))))

private theorem isQueryBounded_replicate_oracle {Query α : Type} {spec : Query → Type}
    {prog : ProbOracleComp spec α} {q : ℕ} (h : ProbOracleComp.IsQueryBounded prog q) :
    ∀ count : ℕ, ProbOracleComp.IsQueryBounded (OracleComp.replicate count prog) (count * q)
  | 0 => by
    rw [Nat.zero_mul]
    exact .pure [] 0
  | count + 1 => by
    rw [OracleComp.replicate_succ, Nat.succ_mul, Nat.add_comm]
    refine h.bind fun x => ?_
    rw [← bind_pure_comp]
    exact ((isQueryBounded_replicate_oracle h count).bind fun xs => .pure (x :: xs) 0).mono
      (by omega)

/-- Query bound for a batch of `List.take`-truncated membership oracle queries. -/
theorem isQueryBounded_mapM_query_take (limit : ℕ) :
    ∀ xs : List (List Bool),
      ProbOracleComp.IsQueryBounded
        (xs.mapM fun x => List.take limit <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))
        xs.length
  | [] => .pure [] 0
  | x :: xs => by
    rw [List.mapM_cons, List.length_cons, Nat.add_comm]
    have h1 : ProbOracleComp.IsQueryBounded
        (List.take limit <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)) 1 := by
      simpa only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff] using
        ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), x)
    exact h1.bind fun y =>
      ((isQueryBounded_mapM_query_take limit xs).bind fun ys => .pure (y :: ys) 0).mono
        (by omega)

private theorem run_replicate {Query α : Type} {spec : Query → Type}
    (count : ℕ) (prog : ProbOracleComp spec α) (O : (q : Query) → ProbComp (spec q)) :
    ProbOracleComp.run (OracleComp.replicate count prog) O =
      OracleComp.replicate count (ProbOracleComp.run prog O) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [OracleComp.replicate_succ, ProbOracleComp.run_bind, ProbOracleComp.run_map, ih]

/-- Running a batch of 1-bit truncated queries against `membershipOracle f` evaluates `f`
pointwise on `BitString.ofList n`. -/
theorem run_mapM_membership {n : ℕ} (f : BooleanFunction n) (pts : List (List Bool)) :
    ProbOracleComp.run
      (pts.mapM fun x => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))
      (membershipOracle f) = pure (pts.map fun x => [f (BitString.ofList n x)]) := by
  induction pts with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, membershipOracle, map_pure, pure_bind, ih, List.map_cons]
    rfl

private theorem isQueryBounded_bestOf_validate (cands : List CircuitCode) (n : ℕ) :
    ∀ (k : ℕ) (acc : List (List Bool)),
      ProbOracleComp.IsQueryBounded (spec := fun _ : Unit × List Bool => List Bool)
        (do
          let pts ← OracleComp.replicate k (ProbOracleComp.sample (BitString.sampleList n))
          bestOfValidate cands (acc ++ pts))
        (acc.length + k)
  | 0, acc => by
    simp only [OracleComp.replicate_zero, pure_bind, List.append_nil, Nat.add_zero, bestOfValidate]
    exact ((isQueryBounded_mapM_query_take 1 acc).bind fun _ => .pure _ 0).mono (by omega)
  | k + 1, acc => by
    rw [OracleComp.replicate_succ]
    simp only [bind_assoc, bind_map_left]
    refine ((ProbOracleComp.IsQueryBounded.sample
      (spec := fun _ : Unit × List Bool => List Bool) (BitString.sampleList n)).bind
        (m := acc.length + (k + 1)) fun x => ?_).mono (by omega)
    have hstep := isQueryBounded_bestOf_validate cands n k (acc ++ [x])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at hstep
    exact hstep.mono (by omega)

/-- **Exact query bound for `bestOfCircuitCode`**: at most `runs a * q + samples a` queries. -/
theorem isQueryBounded_bestOfCircuitCode {α : Type}
    {A : α → FunctionOracleComp Unit CircuitCode} {n runs samples : α → ℕ} {a : α} {q : ℕ}
    (hA : (A a).IsQueryBounded q) :
    (bestOfCircuitCode A n runs samples a).IsQueryBounded (runs a * q + samples a) := by
  refine ((isQueryBounded_replicate_oracle hA (runs a)).bind (m := samples a) fun cands =>
    ?_).mono (by omega)
  simpa using isQueryBounded_bestOf_validate cands (n a) (samples a) []

private theorem eval_run_bestOfCircuitCode {α : Type}
    (A : α → FunctionOracleComp Unit CircuitCode) (n runs samples : α → ℕ) (a : α)
    (f : BooleanFunction (n a)) :
    ProbComp.eval ((bestOfCircuitCode A n runs samples a).run (membershipOracle f)) =
      (PMF.iid (ProbComp.eval ((A a).run (membershipOracle f))) (runs a)).bind fun cands =>
        (PMF.uniformOfFintype (Fin (samples a) → BitString (n a))).map fun xs =>
          selectBestCode (List.ofFn cands) (List.ofFn fun i => List.ofFn (xs i))
            (List.ofFn fun i => f (xs i)) := by
  have hiid : PMF.iid (ProbComp.eval (BitString.sampleList (n a))) (samples a) =
      (PMF.uniformOfFintype (Fin (samples a) → BitString (n a))).map
        (fun xs i => List.ofFn (xs i)) := by
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.iid_map, PMF.iid_uniformOfFintype]
  simp only [bestOfCircuitCode, bestOfValidate, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
    run_replicate, ProbOracleComp.run_sample, run_mapM_membership, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_replicate_iid, ProbComp.eval_pure, hiid, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun cands => ?_)
  refine congrArg (PMF.bind _) (funext fun xs => ?_)
  congr 1
  simp only [List.map_ofFn, Function.comp_def, BitString.ofList_ofFn, List.getD_cons_zero]

/-- **Support preservation for `bestOfCircuitCode`**: whenever `0 < runs a`, every supported output
is a supported output of a single run of `A a` (inheriting validity and circuit-size bounds). -/
theorem mem_support_bestOfCircuitCode {α : Type}
    {A : α → FunctionOracleComp Unit CircuitCode} {n runs samples : α → ℕ} {a : α}
    (hruns : 0 < runs a) (f : BooleanFunction (n a)) {code : CircuitCode}
    (hmem : code ∈ (ProbComp.eval
      ((bestOfCircuitCode A n runs samples a).run (membershipOracle f))).support) :
    code ∈ (ProbComp.eval ((A a).run (membershipOracle f))).support := by
  rw [eval_run_bestOfCircuitCode, PMF.mem_support_bind_iff] at hmem
  obtain ⟨cands, hcands, hxs⟩ := hmem
  rw [PMF.mem_support_map_iff] at hxs
  obtain ⟨xs, -, rfl⟩ := hxs
  have hne : List.ofFn cands ≠ [] := List.ne_nil_of_length_pos (by simp [hruns])
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (selectBestCode_mem hne
    (List.ofFn fun i => List.ofFn (xs i)) (List.ofFn fun i => f (xs i)))
  rw [← hj]
  have h1 := (ProbComp.mem_support_replicate_iff (runs a)
    ((A a).run (membershipOracle f)) (List.ofFn cands)).mp
  rw [ProbComp.eval_replicate_iid] at h1
  exact (h1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨cands, hcands, rfl⟩)).2 (cands j)
    (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- **Zero-run fallback of `bestOfCircuitCode`**: when `runs a = 0`, every supported output is the
code of a valid 1-gate single-output De Morgan circuit on `n a` inputs. -/
theorem exists_circuit_of_mem_support_bestOfCircuitCode_zero {α : Type}
    {A : α → FunctionOracleComp Unit CircuitCode} {n runs samples : α → ℕ} {a : α}
    (hruns : runs a = 0) (f : BooleanFunction (n a)) {code : CircuitCode}
    (hmem : code ∈ (ProbComp.eval
      ((bestOfCircuitCode A n runs samples a).run (membershipOracle f))).support) :
    ∃ c : Circuit signature (n a) 1, code = c.code ∧ c.size = 1 := by
  rw [eval_run_bestOfCircuitCode, PMF.mem_support_bind_iff] at hmem
  obtain ⟨cands, -, hxs⟩ := hmem
  rw [PMF.mem_support_map_iff] at hxs
  obtain ⟨xs, -, rfl⟩ := hxs
  have hnil : List.ofFn cands = [] := List.eq_nil_of_length_eq_zero (by simp [hruns])
  rw [hnil, selectBestCode]
  refine ⟨⟨Program.gate .empty ⟨.const false, Fin.elim0⟩, fun _ => Wire.ofNat 0 (by omega)⟩,
    ?_, rfl⟩
  simp [defaultCircuitCode, Circuit.code, Program.code, Line.code]

private theorem agreeCountCode_ofFn_eq {n S : ℕ} (f : BooleanFunction n) (code : CircuitCode)
    (xs : Fin S → BitString n) :
    agreeCountCode code (List.ofFn fun i => List.ofFn (xs i)) (List.ofFn fun i => f (xs i)) =
      QueryLearner.agreeCount f (fun x => evalSingleCode code (List.ofFn x)) xs := by
  rw [agreeCountCode, QueryLearner.agreeCount_eq_card]
  have hzip : (List.ofFn fun i : Fin S => List.ofFn (xs i)).zip (List.ofFn fun i => f (xs i)) =
      List.ofFn fun i : Fin S => (List.ofFn (xs i), f (xs i)) :=
    List.ext_getElem (by simp) fun j _ _ => by simp
  rw [hzip, List.countP_eq_length_filter]
  have hcard : ((List.ofFn fun i : Fin S => (List.ofFn (xs i), f (xs i))).filter
        fun p => evalSingleCode code p.1 == p.2).length =
      ((List.finRange S).filter fun i =>
        evalSingleCode code (List.ofFn (xs i)) == f (xs i)).length := by
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]
    rfl
  rw [hcard, ← List.toFinset_card_of_nodup ((List.nodup_finRange S).filter _)]
  congr 1
  ext i
  simp

private theorem bestOfCircuitCode_step_le {n R S : ℕ} (hR : 0 < R) (f : BooleanFunction n)
    {ε θ : ℝ} (hθ : 0 ≤ θ) (cands : Fin R → CircuitCode) (j₀ : Fin R)
    (hj₀ : codeError n f (cands j₀) ≤ ε) :
    ((PMF.uniformOfFintype (Fin S → BitString n)).map fun xs =>
      selectBestCode (List.ofFn cands) (List.ofFn fun i => List.ofFn (xs i))
        (List.ofFn fun i => f (xs i))).toOuterMeasure
      {code | ε + 2 * θ < codeError n f code} ≤
      ENNReal.ofReal (2 * (R : ℝ) * Real.exp (-2 * (S : ℝ) * θ ^ 2)) := by
  let E (j : Fin R) : Set (Fin S → BitString n) :=
    {xs | (S : ℝ) * θ ≤
      |(QueryLearner.agreeCount f (fun x => evalSingleCode (cands j) (List.ofFn x)) xs : ℝ) -
        (S : ℝ) * (1 - codeError n f (cands j))|}
  have hsub : (fun xs : Fin S → BitString n =>
      selectBestCode (List.ofFn cands) (List.ofFn fun i => List.ofFn (xs i))
        (List.ofFn fun i => f (xs i))) ⁻¹' {code | ε + 2 * θ < codeError n f code} ⊆
      ⋃ j, E j := fun xs hxs => by
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, E, Set.mem_ofPred_eq, not_le] at hnot
    have hne : List.ofFn cands ≠ [] := List.ne_nil_of_length_pos (by simp [hR])
    obtain ⟨jstar, hjstar⟩ := List.mem_ofFn.mp (selectBestCode_mem hne
      (List.ofFn fun i => List.ofFn (xs i)) (List.ofFn fun i => f (xs i)))
    have h1 := abs_lt.1 (hnot jstar)
    have h2 := abs_lt.1 (hnot j₀)
    have hle_nat := agreeCountCode_le_selectBestCode (cands := List.ofFn cands) (c := cands j₀)
      (List.mem_ofFn.mpr ⟨j₀, rfl⟩)
      (List.ofFn fun i => List.ofFn (xs i)) (List.ofFn fun i => f (xs i))
    rw [← hjstar, agreeCountCode_ofFn_eq, agreeCountCode_ofFn_eq] at hle_nat
    have hle : (QueryLearner.agreeCount f
        (fun x => evalSingleCode (cands j₀) (List.ofFn x)) xs : ℝ) ≤
        QueryLearner.agreeCount f
          (fun x => evalSingleCode (cands jstar) (List.ofFn x)) xs := by exact_mod_cast hle_nat
    have hxs' : ε + 2 * θ < codeError n f (cands jstar) := hjstar ▸ hxs
    have ht : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    have h4 : (S : ℝ) * codeError n f (cands jstar) < (S : ℝ) * (ε + 2 * θ) := by
      linarith [mul_le_mul_of_nonneg_left hj₀ ht]
    linarith [lt_of_mul_lt_mul_left h4 ht]
  rw [PMF.toOuterMeasure_map_apply]
  have hle := (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun j _ =>
        QueryLearner.toOuterMeasure_agreeCount_dev_le f
          (fun x => evalSingleCode (cands j) (List.ofFn x)) hθ))
  ennreal_to_real at hle ⊢
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  linarith

/-- **Confidence boosting for `bestOfCircuitCode`** (Hoeffding + union bound, matching
`QueryLearner.learns_bestOf`). -/
theorem bestOfCircuitCode_learns {α : Type}
    {A : α → FunctionOracleComp Unit CircuitCode} {n runs samples : α → ℕ} {a : α}
    (f : BooleanFunction (n a)) {ε δ θ : ℝ}
    (hA : ((ProbComp.eval ((A a).run (membershipOracle f))).toOuterMeasure
      {code | ε < codeError (n a) f code}).toReal ≤ δ)
    (hθ : 0 ≤ θ) :
    ((ProbComp.eval
      ((bestOfCircuitCode A n runs samples a).run (membershipOracle f))).toOuterMeasure
      {code | ε + 2 * θ < codeError (n a) f code}).toReal ≤
      δ ^ runs a + 2 * (runs a : ℝ) * Real.exp (-2 * (samples a : ℝ) * θ ^ 2) := by
  rcases Nat.eq_zero_or_pos (runs a) with h0 | hruns
  · rw [h0]
    simpa only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero] using
      PMF.toOuterMeasure_toReal_le_one _ _
  · have hδ : 0 ≤ δ := ENNReal.toReal_nonneg.trans hA
    let μ := ProbComp.eval ((A a).run (membershipOracle f))
    let pre : Set (Fin (runs a) → CircuitCode) := {cands | ∃ j, codeError (n a) f (cands j) ≤ ε}
    have hpre : (PMF.iid μ (runs a)).toOuterMeasure preᶜ ≤ ENNReal.ofReal (δ ^ runs a) := by
      have hc : preᶜ = {cands : Fin (runs a) → CircuitCode |
          ∀ i, cands i ∈ {code | ε < codeError (n a) f code}} := by
        ext
        simp [pre]
      rw [hc, PMF.toOuterMeasure_iid_forall, ENNReal.ofReal_pow hδ]
      gcongr
      exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hδ).2 hA
    rw [eval_run_bestOfCircuitCode]
    have hfail := PMF.toOuterMeasure_bind_failure_le (PMF.iid μ (runs a))
      (fun cands => (PMF.uniformOfFintype (Fin (samples a) → BitString (n a))).map fun xs =>
        selectBestCode (List.ofFn cands) (List.ofFn fun i => List.ofFn (xs i))
          (List.ofFn fun i => f (xs i)))
      pre {code | ε + 2 * θ < codeError (n a) f code}
      (ENNReal.ofReal (2 * (runs a : ℝ) * Real.exp (-2 * (samples a : ℝ) * θ ^ 2)))
      fun cands _ ⟨j₀, hj₀⟩ => bestOfCircuitCode_step_le (S := samples a) hruns f hθ cands j₀ hj₀
    ennreal_to_real at hpre hfail
    linarith

/-- **Success-probability form of confidence boosting** (matching
`QueryLearner.learns_bestOf_of_success`). -/
theorem bestOfCircuitCode_learns_of_success {α : Type}
    {A : α → FunctionOracleComp Unit CircuitCode} {n runs samples : α → ℕ} {a : α}
    (f : BooleanFunction (n a)) {ε p θ η : ℝ}
    (hA : ((ProbComp.eval ((A a).run (membershipOracle f))).toOuterMeasure
      {code | ε < codeError (n a) f code}).toReal ≤ 1 - p)
    (hθ : 0 ≤ θ) (hη : 0 < η)
    (hk : Real.log (2 / η) ≤ p * runs a)
    (ht : Real.log (4 * (runs a : ℝ) / η) ≤ 2 * (samples a : ℝ) * θ ^ 2) :
    ((ProbComp.eval
      ((bestOfCircuitCode A n runs samples a).run (membershipOracle f))).toOuterMeasure
      {code | ε + 2 * θ < codeError (n a) f code}).toReal ≤ η := by
  rcases Nat.eq_zero_or_pos (runs a) with h0 | hruns
  · rw [h0, Nat.cast_zero, mul_zero] at hk
    have h2 : 2 / η ≤ 1 := (Real.log_nonpos_iff (by positivity)).mp hk
    rw [div_le_one hη] at h2
    exact (PMF.toOuterMeasure_toReal_le_one _ _).trans (by linarith)
  · have hp : p ≤ 1 := by linarith [ENNReal.toReal_nonneg.trans hA]
    have h1 : (1 - p) ^ runs a ≤ η / 2 :=
      (Real.one_sub_pow_le_exp hp (by linarith)).trans
        (Real.exp_neg_le_div_of_log two_pos hη le_rfl)
    have h2 : 2 * (runs a : ℝ) * Real.exp (-2 * (samples a : ℝ) * θ ^ 2) ≤ η / 2 := by
      rw [show -2 * (samples a : ℝ) * θ ^ 2 = -(1 * (2 * (samples a : ℝ) * θ ^ 2)) by ring]
      exact Real.mul_exp_neg_le_of_log le_rfl (by positivity) one_pos (by positivity)
        (by rwa [div_one, show 2 * (runs a : ℝ) / (η / 2) = 4 * (runs a : ℝ) / η by ring])
    linarith [bestOfCircuitCode_learns (runs := runs) (samples := samples) f hA hθ]

/-- **Weak-to-confident learning boost for `bestOfCircuitCode`**. -/
theorem bestOfCircuitCode_learns_of_weak {α : Type}
    {A : α → FunctionOracleComp Unit CircuitCode} {n runs samples : α → ℕ} {a : α}
    (f : BooleanFunction (n a)) {γ p η : ℝ}
    (hA : ((ProbComp.eval ((A a).run (membershipOracle f))).toOuterMeasure
      {code | 1 / 2 - γ < codeError (n a) f code}).toReal ≤ 1 - p)
    (hγ : 0 ≤ γ) (hη : 0 < η)
    (hk : Real.log (2 / η) ≤ p * runs a)
    (ht : 8 * Real.log (4 * (runs a : ℝ) / η) ≤ (samples a : ℝ) * γ ^ 2) :
    ((ProbComp.eval
      ((bestOfCircuitCode A n runs samples a).run (membershipOracle f))).toOuterMeasure
      {code | 1 / 2 - γ / 2 < codeError (n a) f code}).toReal ≤ η := by
  have ht' : Real.log (4 * (runs a : ℝ) / η) ≤ 2 * (samples a : ℝ) * (γ / 4) ^ 2 := by
    have hmul : 2 * (samples a : ℝ) * (γ / 4) ^ 2 = (samples a : ℝ) * γ ^ 2 / 8 := by ring
    linarith
  have h := bestOfCircuitCode_learns_of_success f hA (by linarith : (0 : ℝ) ≤ γ / 4) hη hk ht'
  simpa only [show 1 / 2 - γ + 2 * (γ / 4) = 1 / 2 - γ / 2 by ring] using h

/-! ### Uniform direct-product reconstructor (`dpReconstructCode`, CIKK Thm. 4.1) -/

/-- Input record to the uniform direct-product reconstructor. -/
structure DPReconstructInput where
  /-- Input bit-length of the target function `f : BitString n → Bool`. -/
  n : ℕ
  /-- Direct-product arity `k`. -/
  k : ℕ
  /-- Size `s` of the fixed coordinate subset `P`. -/
  s : ℕ
  /-- Number `m` of decoding trials. -/
  m : ℕ
  /-- Extra random-bit budget controlling modular sampling bias `(1 / 2) ^ attempts`. -/
  attempts : ℕ
  /-- Raw De Morgan circuit code of a `k`-output circuit on `k * n` input bits. -/
  code : CircuitCode

/-- Unary parameters and raw De Morgan circuit code encoding for `DPReconstructInput`. -/
enc_structure encDPReconstructInput : DPReconstructInput where
  n : encUnary, k : encUnary, s : encUnary, m : encUnary, attempts : encUnary, code : encCode

private structure DPAdvice where
  n : ℕ
  k : ℕ
  fixedMask : List Bool
  baseTuple : List Bool
  trials : List (ℕ × List Bool)
  code : CircuitCode

private enc_structure encDPAdvice : DPAdvice where
  n : encUnary, k : encUnary, fixedMask : encBits, baseTuple : encBits,
  trials : (encList (encProd encUnary encBits)), code : encCode

private def dpTrialWord (n k : ℕ) (fixedMask baseTuple x : List Bool) (t : ℕ × List Bool) :
    List Bool :=
  ((List.range k).map fun i =>
    if i = t.1 then x
    else if fixedMask.getD i false then BitString.listRow n i baseTuple
    else BitString.listRow n i t.2).flatten

private def dpAccepts (n k : ℕ) (fixedMask baseTuple x cB0 : List Bool) (code : CircuitCode)
    (t : ℕ × List Bool) : Bool :=
  !(fixedMask.getD t.1 false) &&
    (List.range k).all fun i =>
      !(fixedMask.getD i false) ||
        ((evalCircuitOutputs code (dpTrialWord n k fixedMask baseTuple x t)).getD i false ==
          cB0.getD i false)

private def dpEvalPred (p : DPAdvice × List Bool) : Bool :=
  let adv := p.1
  let x := p.2
  let cB0 := evalCircuitOutputs adv.code adv.baseTuple
  let found := adv.trials.find? (dpAccepts adv.n adv.k adv.fixedMask adv.baseTuple x cB0 adv.code)
  if found.isSome then
    let t := found.getD (0, [])
    (evalCircuitOutputs adv.code
      (dpTrialWord adv.n adv.k adv.fixedMask adv.baseTuple x t)).getD t.1 false
  else false

@[local fun_prop]
private theorem computableInPolyTime_dpTrialWord {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} {fixedMask baseTuple x : α → List Bool} {t : α → ℕ × List Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (hfm : ComputableInPolyTime fixedMask encIn encBits)
    (hbt : ComputableInPolyTime baseTuple encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits)
    (ht : ComputableInPolyTime t encIn (encProd encUnary encBits)) :
    ComputableInPolyTime
      (fun a => dpTrialWord (n a) (k a) (fixedMask a) (baseTuple a) (x a) (t a)) encIn encBits := by
  realize_ppt [dpTrialWord]

@[local fun_prop]
private theorem computableInPolyTime_dpAccepts {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} {fixedMask baseTuple x cB0 : α → List Bool} {code : α → CircuitCode}
    {t : α → ℕ × List Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (hfm : ComputableInPolyTime fixedMask encIn encBits)
    (hbt : ComputableInPolyTime baseTuple encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits) (hcB0 : ComputableInPolyTime cB0 encIn encBits)
    (hcode : ComputableInPolyTime code encIn encCode)
    (ht : ComputableInPolyTime t encIn (encProd encUnary encBits)) :
    ComputableInPolyTime
      (fun a => dpAccepts (n a) (k a) (fixedMask a) (baseTuple a) (x a) (cB0 a) (code a) (t a))
      encIn encBool := by
  realize_ppt [dpAccepts]

@[local fun_prop]
private theorem computableInPolyTime_dpEvalPred :
    ComputableInPolyTime dpEvalPred (encProd encDPAdvice encBits) encBool := by
  realize_ppt [dpEvalPred]

private noncomputable def dpTrialProg (n k width : ℕ) : ProbComp (ℕ × List Bool) := do
  let j ← ProbComp.sampleModIndex width k
  let fill ← BitString.sampleList (k * n)
  pure (j, fill)

/-- Closed probabilistic direct-product reconstructor emitting a De Morgan circuit code. -/
noncomputable def dpReconstructProb (inp : DPReconstructInput) : ProbComp CircuitCode := do
  let fixedMask ← sampleSubsetProgram inp.k inp.s (inp.k + inp.attempts)
  let b0 ← BitString.sampleList (inp.k * inp.n)
  let trials ← OracleComp.replicate inp.m (dpTrialProg inp.n inp.k (inp.k + inp.attempts))
  pure (compilePolyPredCode computableInPolyTime_dpEvalPred
    ⟨inp.n, inp.k, fixedMask, b0, trials, inp.code⟩ inp.n)

/-- Oracle-program view of the uniform direct-product reconstructor (`0` membership queries). -/
noncomputable def dpReconstructCode (inp : DPReconstructInput) :
    FunctionOracleComp Unit CircuitCode :=
  ProbOracleComp.sample (dpReconstructProb inp)

/-- Unfolding equation connecting `dpReconstructCode` to `dpReconstructProb`. -/
@[simp, scoped grind =]
theorem dpReconstructCode_eq (inp : DPReconstructInput) :
    dpReconstructCode inp = ProbOracleComp.sample (dpReconstructProb inp) := by
  simp [dpReconstructCode]

/-- **Closed `IsPPTOn` certification for `dpReconstructProb`**. -/
theorem isPPTOn_dpReconstructProb :
    IsPPTOn encDPReconstructInput encCode dpReconstructProb := by
  have _ : IsPPTOn encDPReconstructInput encBits
      (fun inp => sampleSubsetProgram inp.k inp.s (inp.k + inp.attempts)) :=
    isPPTOn_sampleSubsetProgram (by polytime) (by polytime) (by polytime)
  have _ := computableInPolyTime_compilePolyPredCode computableInPolyTime_dpEvalPred
  realize_ppt [dpReconstructProb, dpTrialProg]

/-- **`IsOraclePPTOn` certification for `dpReconstructCode`**. -/
theorem isOraclePPTOn_dpReconstructCode :
    IsOraclePPTOn encDPReconstructInput encCode dpReconstructCode :=
  isPPTOn_dpReconstructProb.isOraclePPTOn

/-- **`dpReconstructCode` makes `0` external oracle queries**. -/
theorem isQueryBounded_dpReconstructCode (inp : DPReconstructInput) :
    (dpReconstructCode inp).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample _

private theorem encDPAdvice_length_le (inp : DPReconstructInput)
    (fixedMask b0 : List Bool) (trials : List (ℕ × List Bool))
    (hfm_len : fixedMask.length = inp.k) (hb0_len : b0.length = inp.k * inp.n)
    (htr_len : trials.length = inp.m)
    (htr_el : ∀ tr ∈ trials, tr.1 ≤ inp.k ∧ tr.2.length = inp.k * inp.n) :
    let M := inp.n + inp.k + inp.s + inp.m + (encCode inp.code).length + 2
    (encDPAdvice ⟨inp.n, inp.k, fixedMask, b0, trials, inp.code⟩).length + inp.n + 2 ≤
      24 * M ^ 3 := by
  intro M
  have htr_enc : (encList (encProd encUnary encBits) trials).length ≤
      inp.m * (2 * (2 * inp.k + 1 + inp.k * inp.n) + 1) :=
    (length_encList_le (encProd encUnary encBits) trials (b := 2 * inp.k + 1 + inp.k * inp.n)
      fun tr htr => by
        obtain ⟨h1, h2⟩ := htr_el tr htr
        rw [Turing.MultiTapeTM.encProd_apply, List.length_append, length_delimit, encUnary_apply,
          List.length_replicate, Turing.MultiTapeTM.encBits_apply, h2]
        omega).trans (Nat.mul_le_mul_right _ htr_len.le)
  have hcode_le : (encCode inp.code).length ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  rw [encDPAdvice_apply]
  change (encProd encUnary (encProd encUnary (encProd encBits
    (encProd encBits (encProd (encList (encProd encUnary encBits)) encCode))))
    (inp.n, inp.k, fixedMask, b0, trials, inp.code)).length + inp.n + 2 ≤ 24 * M ^ 3
  rw [length_encProd, length_encProd, length_encProd, length_encProd, length_encProd]
  simp only [encUnary_apply, List.length_replicate, Turing.MultiTapeTM.encBits_apply,
    hfm_len, hb0_len]
  have hkn : inp.k * inp.n ≤ M ^ 2 := by
    nlinarith [show inp.k ≤ M by omega, show inp.n ≤ M by omega]
  have hm2 : inp.m * (2 * (2 * inp.k + 1 + inp.k * inp.n) + 1) ≤ 5 * M ^ 3 := by
    nlinarith [show inp.m ≤ M by omega, show inp.k ≤ M by omega]
  have hM12 : M ≤ M ^ 2 := by nlinarith
  have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith
  nlinarith [show inp.n ≤ M by omega, show inp.k ≤ M by omega]

/-- **Valid polynomial-size De Morgan circuits on every supported output of
`dpReconstructCode`**. -/
theorem exists_size_dpReconstructCode_le :
    ∃ C d : ℕ, ∀ (inp : DPReconstructInput) (f : BooleanFunction inp.n) (code : CircuitCode),
      code ∈ (ProbComp.eval ((dpReconstructCode inp).run (membershipOracle f))).support →
      ∃ c : Circuit signature inp.n 1,
        code = c.code ∧
          c.size ≤ C * (inp.n + inp.k + inp.s + inp.m + (encCode inp.code).length + 2) ^ d := by
  obtain ⟨C₀, d₀, hC₀⟩ := exists_size_compilePolyPredCircuit_le computableInPolyTime_dpEvalPred
  refine ⟨C₀ * 24 ^ d₀, 3 * d₀, fun inp f code hmem => ?_⟩
  rw [dpReconstructCode, ProbOracleComp.run_sample] at hmem
  simp only [dpReconstructProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hmem
  obtain ⟨fixedMask, hfm, b0, hb0, trials, htrials, rfl⟩ := hmem
  set adv : DPAdvice := ⟨inp.n, inp.k, fixedMask, b0, trials, inp.code⟩
  refine ⟨compilePolyPredCircuit computableInPolyTime_dpEvalPred adv inp.n,
    (code_compilePolyPredCircuit ..).symm, ?_⟩
  have hfm_len : fixedMask.length = inp.k := by
    rw [eval_sampleSubsetProgram, PMF.mem_support_map_iff] at hfm
    obtain ⟨r, -, rfl⟩ := hfm
    exact BitString.length_unrankCombination inp.k inp.s r
  have hb0_len : b0.length = inp.k * inp.n :=
    BitString.mem_support_uniformList_iff.mp (by simpa [BitString.eval_sampleList] using hb0)
  have htr_supp := (ProbComp.mem_support_replicate_iff _ _ _).mp htrials
  have htr_el : ∀ tr ∈ trials, tr.1 ≤ inp.k ∧ tr.2.length = inp.k * inp.n := by
    intro tr htr
    have hp := htr_supp.2 tr htr
    simp only [dpTrialProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hp
    obtain ⟨j, hj, fill, hfill, rfl⟩ := hp
    rw [ProbComp.sampleModIndex, ProbComp.eval_map, PMF.mem_support_map_iff] at hj
    obtain ⟨u, -, rfl⟩ := hj
    exact ⟨Nat.min_le_left _ _,
      BitString.mem_support_uniformList_iff.mp (by simpa [BitString.eval_sampleList] using hfill)⟩
  have hadv := encDPAdvice_length_le inp fixedMask b0 trials hfm_len hb0_len htr_supp.1 htr_el
  exact size_compilePolyPredCircuit_le_of_poly (hC₀ adv inp.n) hadv

private theorem dpTrialWord_eq {n k : ℕ} (P : Finset (Fin k)) (b₀ : Fin k → BitString n)
    (x : BitString n) (t : Trial (BitString n) k) :
    dpTrialWord n k (BitString.indicatorList P) (List.ofFn (BitString.blocksEquiv.symm b₀))
        (List.ofFn x) (t.1.val, List.ofFn (BitString.blocksEquiv.symm t.2)) =
      List.ofFn (BitString.blocksEquiv.symm (trialTuple P b₀ x t)) := by
  rw [dpTrialWord, BitString.ofFn_blocksEquiv_symm (trialTuple P b₀ x t)]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun i hi _ => ?_)
  have hik : i < k := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, trialTuple_eq,
    Function.update, Finset.piecewise, BitString.getD_indicatorList P ⟨i, hik⟩,
    BitString.listRow_eq_ofFn n ⟨i, hik⟩, BitString.ofList_ofFn, BitString.block_blocksEquiv_symm,
    decide_eq_true_eq]
  by_cases hij : (⟨i, hik⟩ : Fin k) = t.1
  · simp [← hij]
  · by_cases hiP : (⟨i, hik⟩ : Fin k) ∈ P <;> simp [hij, Fin.val_ne_of_ne hij, hiP]

private theorem dpEvalPred_eq_dpDecode {n k m : ℕ} (C' : Circuit signature (k * n) k)
    (P : Finset (Fin k)) (b₀ : Fin k → BitString n) (v : Fin m → Trial (BitString n) k)
    (x : BitString n) :
    dpEvalPred (⟨n, k, BitString.indicatorList P, List.ofFn (BitString.blocksEquiv.symm b₀),
        List.ofFn fun r : Fin m => ((v r).1.val, List.ofFn (BitString.blocksEquiv.symm (v r).2)),
        C'.code⟩, List.ofFn x) =
      dpDecode (fun u => C'.eval interpretation (BitString.blocksEquiv.symm u)) false P b₀ v x := by
  let Cfun u := C'.eval interpretation (BitString.blocksEquiv.symm u)
  induction m with
  | zero => simp [dpEvalPred, dpDecode_zero]
  | succ m ih =>
    conv_rhs => rw [← Fin.cons_self_tail v, dpDecode_cons]
    simp only [dpEvalPred, evalCircuitOutputs_code, List.ofFn_succ, List.find?_cons]
    rw [show dpAccepts n k _ _ _ _ C'.code _ = accepts Cfun P b₀ x (v 0) by
      rw [dpAccepts, dpTrialWord_eq, evalCircuitOutputs_code, accepts_eq, Bool.eq_iff_iff]
      simp only [BitString.getD_indicatorList P (v 0).1, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      refine and_congr Iff.rfl ((forall₂_congr fun i hi => ?_).trans Fin.forall_iff.symm)
      rw [BitString.getD_indicatorList P ⟨i, hi⟩, List.getD_eq_getElem _ _ (by simp [hi]),
        List.getD_eq_getElem _ _ (by simp [hi])]
      simp [Cfun, imp_iff_not_or]]
    cases accepts Cfun P b₀ x (v 0)
    · simpa [dpEvalPred, evalCircuitOutputs_code, Fin.tail] using ih (Fin.tail v)
    · simp only [↓reduceIte, Option.isSome_some, Option.getD_some, dpTrialWord_eq,
        evalCircuitOutputs_code]
      rw [List.getD_eq_getElem _ _ (by simp [(v 0).1.isLt]), List.getElem_ofFn]

private noncomputable def dpCodeOfSeed {n k m : ℕ} (code : CircuitCode)
    (q : Finset (Fin k) × (Fin k → BitString n) × (Fin m → Trial (BitString n) k)) :
    CircuitCode :=
  compilePolyPredCode computableInPolyTime_dpEvalPred
    ⟨n, k, BitString.indicatorList q.1, List.ofFn (BitString.blocksEquiv.symm q.2.1),
      List.ofFn fun r => ((q.2.2 r).1.val, List.ofFn (BitString.blocksEquiv.symm (q.2.2 r).2)),
      code⟩ n

private noncomputable def dpSubsetLaw (k s attempts : ℕ) : PMF (Finset (Fin (k + 1))) :=
  (ProbComp.eval (sampleSubsetProgram (k + 1) s (k + 1 + attempts))).map
    (BitString.supportOfList (k + 1))

private noncomputable def dpTrialLaw (n k attempts : ℕ) : PMF (Trial (BitString n) (k + 1)) :=
  ((ProbComp.eval (ProbComp.sampleModNat (k + 1 + attempts) (k + 1))).map
    (Nat.cast : ℕ → ZMod (k + 1))).bind fun z =>
      (PMF.uniformOfFintype (Fin (k + 1) → BitString n)).map fun b => (⟨z.val, z.val_lt⟩, b)

private noncomputable def dpSeedLaw {n k m : ℕ} (pP : PMF (Finset (Fin k)))
    (pT : PMF (Trial (BitString n) k)) :
    PMF (Finset (Fin k) × (Fin k → BitString n) × (Fin m → Trial (BitString n) k)) :=
  pP.bind fun P => (PMF.uniformOfFintype (Fin k → BitString n)).bind fun b₀ =>
    (PMF.iid pT m).map fun v => (P, b₀, v)

private def dpIdealSet (n k s m : ℕ) :
    Finset (Finset (Fin (k + 1)) × (Fin (k + 1) → BitString n) ×
      (Fin m → Trial (BitString n) (k + 1))) :=
  (Finset.univ : Finset (Fin (k + 1))).powersetCard s ×ˢ Finset.univ

private def dpIdealEquiv (n k s m : ℕ) :
    {S : Finset (Fin (k + 1)) // S.card = s} × (Fin (k + 1) → BitString n) ×
        (Fin m → Trial (BitString n) (k + 1)) ≃
      ↑(dpIdealSet n k s m) where
  toFun q := ⟨(q.1.val, q.2), by simp [dpIdealSet, q.1.property]⟩
  invFun x := (⟨x.val.1, by simpa [dpIdealSet] using x.property⟩, x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def dpIdealLaw (n k s m : ℕ) (hsk : s ≤ k + 1) :
    PMF (Finset (Fin (k + 1)) × (Fin (k + 1) → BitString n) ×
      (Fin m → Trial (BitString n) (k + 1))) :=
  PMF.uniformOfFinset (dpIdealSet n k s m) (show (dpIdealSet n k s m).Nonempty from
    (Finset.powersetCard_nonempty.mpr (by simpa using hsk)).product Finset.univ_nonempty)

private def dpGoodSeeds {n k m : ℕ} (C' : Circuit signature ((k + 1) * n) (k + 1))
    (f : BooleanFunction n) (ε : ℝ) :
    Set (Finset (Fin (k + 1)) × (Fin (k + 1) → BitString n) ×
      (Fin m → Trial (BitString n) (k + 1))) :=
  {x | (#{z | dpDecode (fun u => C'.eval interpretation (BitString.blocksEquiv.symm u))
    false x.1 x.2.1 x.2.2 z ≠ f z} : ℝ) ≤ ε * Fintype.card (BitString n)}

private theorem dpSeedLaw_spec {n k s m attempts : ℕ} (hsk : s ≤ k + 1) (code : CircuitCode) :
    ∃ μ, ProbComp.eval (dpReconstructProb ⟨n, k + 1, s, m, attempts, code⟩) =
        μ.map (dpCodeOfSeed code) ∧
      dist μ (dpIdealLaw n k s m hsk) ≤ ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ attempts := by
  have : Nonempty {S : Finset (Fin (k + 1)) // S.card = s} :=
    ⟨(BitString.subsetEquiv (k + 1) s).symm ⟨0, Nat.choose_pos hsk⟩⟩
  have : Nonempty ↑(dpIdealSet n k s m) := ⟨dpIdealEquiv n k s m (Classical.arbitrary _)⟩
  have hb0 := (BitString.eval_sampleList ((k + 1) * n)).trans <| by
    rw [BitString.uniformList, ← PMF.uniformOfFintype_map_equiv BitString.blocksEquiv.symm,
      PMF.map_comp]
  have htr : ProbComp.eval (dpTrialProg n (k + 1) (k + 1 + attempts)) =
      (dpTrialLaw n k attempts).map
        (fun t => (t.1.val, List.ofFn (BitString.blocksEquiv.symm t.2))) := by
    simp only [dpTrialProg, dpTrialLaw, ProbComp.sampleModIndex_eq_sampleModNat _
      (Nat.zero_lt_succ k), ProbComp.eval_bind, ProbComp.eval_pure, hb0, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun j hj => ?_
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).mp (ProbComp.eval_sampleModNat .. ▸ hj)
    simp only [ZMod.val_natCast_of_lt (Nat.mod_lt x.val (Nat.zero_lt_succ k))]
  refine ⟨dpSeedLaw (dpSubsetLaw k s attempts) (dpTrialLaw n k attempts), ?_, ?_⟩
  · simp only [dpSeedLaw, dpReconstructProb, dpSubsetLaw, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_replicate_iid, htr, hb0, PMF.iid_map]
    simp only [dpCodeOfSeed, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
    rw [BitString.indicatorList_supportOfList (mem_support_sampleSubsetProgram hsk hw).1]
  · have hdiv {a : ℕ} (ha : a ≤ 2 ^ (k + 1)) :
        (a : ℝ) / 2 ^ (k + 1 + attempts) ≤ (1 / 2) ^ attempts :=
      (div_le_div_of_nonneg_right (show (a : ℝ) ≤ (2 : ℝ) ^ (k + 1) by exact_mod_cast ha)
        (by positivity)).trans_eq
        (by rw [pow_add 2 (k + 1) attempts, div_mul_cancel_left₀ (by positivity), one_div, inv_pow])
    have hT : dist (dpTrialLaw n k attempts) (PMF.uniformOfFintype _) ≤ (1 / 2 : ℝ) ^ attempts := by
      rw [dpTrialLaw, ← PMF.uniformOfFintype_prod]
      exact (PMF.dist_bind_le _ _ _).trans
        ((ProbComp.dist_map_natCast_eval_sampleModNat_le _ _).trans (hdiv Nat.lt_two_pow_self.le))
    have hν : dpSeedLaw (m := m)
        ((PMF.uniformOfFintype {S : Finset (Fin (k + 1)) // S.card = s}).map Subtype.val)
        (PMF.uniformOfFintype (Trial (BitString n) (k + 1))) = dpIdealLaw n k s m hsk := by
      rw [dpIdealLaw, ← PMF.uniformOfFintype_finset_map_val,
        ← PMF.uniformOfFintype_map_equiv (dpIdealEquiv n k s m), dpSeedLaw,
        PMF.iid_uniformOfFintype, ← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
      simp [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, dpIdealEquiv]
    rw [← hν]
    refine (dist_triangle _ (dpSeedLaw (m := m) (dpSubsetLaw k s attempts)
        (PMF.uniformOfFintype _)) _).trans
      ((add_le_add (PMF.dist_bind_right_le_of_le _ _ _ fun _ _ =>
          PMF.dist_bind_right_le_of_le _ _ _ fun _ _ => (PMF.dist_map_le _ _ _).trans
            ((PMF.dist_iid_le _ _ m).trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg m))))
        ((PMF.dist_bind_le _ _ _).trans ((dist_eval_sampleSubsetProgram_le hsk).trans
          (hdiv (Nat.choose_le_two_pow (k + 1) s))))).trans_eq (by simp [add_mul]))

/-- **Direct-product reconstruction learning theorem (CIKK Theorem 4.1, p. 10:14)**: if `C'` is a
`k`-output De Morgan circuit agreeing with `f^k` on at least a `δ` fraction of `k`-tuples and
`2 * s ≤ k`, `64 / ε * log (512 / (ε * δ ^ 2)) ≤ s`, `16 / δ * log (8 / ε) ≤ m`, then
`dpReconstructCode` outputs a circuit code with error at most `ε` with probability at least
`δ / 8 - (m + 1) * 2 ^ (-attempts)`. Stated in the library's uniform `k`-tuple formulation with
library-derived constants rather than IJKW's `k`-set formulation and constants. -/
theorem dpReconstructCode_learns {n k s m attempts : ℕ} (C' : Circuit signature (k * n) k)
    (f : BooleanFunction n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hG : δ * (2 ^ n : ℝ) ^ k ≤
      #(agreeing (fun u => C'.eval interpretation (BitString.blocksEquiv.symm u)) f))
    (hsk : 2 * s ≤ k)
    (hs : 64 / ε * Real.log (512 / (ε * δ ^ 2)) ≤ s)
    (hm : 16 / δ * Real.log (8 / ε) ≤ m) :
    δ / 8 - ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ attempts ≤
      ((ProbComp.eval ((dpReconstructCode ⟨n, k, s, m, attempts, C'.code⟩).run
        (membershipOracle f))).toOuterMeasure {code | codeError n f code ≤ ε}).toReal := by
  have hδ1 : δ ≤ 1 := by
    nlinarith [show (#(agreeing (fun u => C'.eval interpretation (BitString.blocksEquiv.symm u))
        f) : ℝ) ≤ (2 ^ n : ℝ) ^ k by exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp),
      show (0 : ℝ) < (2 ^ n : ℝ) ^ k by positivity]
  by_cases hε1 : ε ≤ 1
  · cases k with
    | zero =>
      have hlog : 0 < Real.log (512 / (ε * δ ^ 2)) := Real.log_pos ((one_lt_div (by positivity)).2
        (by nlinarith [mul_le_mul hε1 hδ1 hδ.le zero_le_one]))
      nlinarith [show (s : ℝ) = 0 from Nat.cast_eq_zero.2 (by omega),
        show (0 : ℝ) < 64 / ε * Real.log (512 / (ε * δ ^ 2)) by positivity]
    | succ k =>
      obtain ⟨μ, hlaw, hdist⟩ := dpSeedLaw_spec (n := n) (m := m) (attempts := attempts)
        (by omega : s ≤ k + 1) C'.code
      have hideal : δ / 8 ≤ ((dpIdealLaw n k s m (by omega)).toOuterMeasure
          (dpGoodSeeds C' f ε)).toReal := by
        classical
        rw [dpIdealLaw, PMF.toOuterMeasure_uniformOfFinset_toReal, le_div_iff₀ (Nat.cast_pos.mpr
          (Finset.Nonempty.card_pos ((Finset.powersetCard_nonempty.mpr
            (by simpa using show s ≤ k + 1 by omega)).product Finset.univ_nonempty)))]
        simpa [dpIdealSet, dpGoodSeeds, BitString.card, mul_assoc] using
          card_filter_seed_dpDecode_err_le_ge _ f false hε hδ hε1 hδ1
            (by simpa [BitString.card] using hG) hsk hs hm
      rw [dpReconstructCode, ProbOracleComp.run_sample, hlaw, PMF.toOuterMeasure_map_apply]
      linarith [(abs_le.mp (PMF.abs_toOuterMeasure_toReal_sub_le_dist μ
          (dpIdealLaw n k s m (by omega)) (dpGoodSeeds C' f ε))).1,
        PMF.toOuterMeasure_toReal_mono μ (s := dpGoodSeeds C' f ε)
          (t := dpCodeOfSeed C'.code ⁻¹' {code | codeError n f code ≤ ε}) fun q hq => by
          simpa [dpCodeOfSeed, dpGoodSeeds, codeError_eq, uniformError_le_iff,
            evalSingleCode_compilePolyPredCode, dpEvalPred_eq_dpDecode] using hq]
  · rw [show {code | codeError n f code ≤ ε} = Set.univ from Set.eq_univ_of_forall fun _ =>
      (codeError_eq .. ▸ uniformError_le_one f _).trans (le_of_not_ge hε1),
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _), ENNReal.toReal_one]
    nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ attempts by positivity]

/-! ### Non-vacuity and boundary witnesses -/

private example : selectBestCode [defaultCircuitCode] [[]] [false] = defaultCircuitCode := by decide

private example : (Circuit.ofCode (σ := signature) 0 1 defaultCircuitCode).isSome = true := by
  decide

end Cslib.MachineLearning.UniformLearning
