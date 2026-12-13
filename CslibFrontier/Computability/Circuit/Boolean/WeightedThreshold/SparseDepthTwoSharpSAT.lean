/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SparseDepthTwoSharpSAT.DominanceEval
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SparseDepthTwoSharpSAT.Partition
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Depth-Two Threshold Circuit `#SAT` and SAT (`Impagliazzo–Paturi–Schneider 2013`)

Formalizes the deterministic `2 ^ ((1 - ε(c)) * n) * poly(L)`-time and -space `#SAT` and SAT
algorithm for sparse (`c * n`-wire) depth-two integer-weight threshold circuits
(`Circuit IntThreshold.signature n 1`) of [ImpagliazzoPaturiSchneider2013] on native multi-tape
Turing machines (`Turing.MultiTapeTM.ComputableInO`, `Cslib.Complexity.DecidableInTimeO`,
`Cslib.Complexity.DecidableInExpTime`), reusing `Cslib.Algorithms.BentleyDominance`.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwoThresholdSAT`: sparse (`c * n`-wire)
  depth-`≤ 2` integer-weight threshold circuit satisfiability.
* `Cslib.Circuits.Boolean.WeightedThreshold.sparseDepthTwoSavings`: positive exponential rate
  savings `ε(c) = 1 / (2 * Q (M - 1))`.
* `Cslib.Circuits.Boolean.WeightedThreshold.sparseDepthTwoSharpSAT`: exact deterministic `#SAT`
  algorithm dispatching small inputs (`n < N₀`) to exhaustive evaluation and large inputs
  (`N₀ ≤ n`) to the variable-partition reduction and `BentleyDominance` counting pipeline.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.exists_sparseDepthTwo_sharpSAT_native`: exact
  deterministic `#SAT` in `Turing.MultiTapeTM.ComputableInO` time and space
  `O(⌈2 ^ ((1 - ε(c)) * n)⌉₊ * (L + 1) ^ e)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.decidableInExpTime_sparseDepthTwoThresholdSAT`:
  `DecidableInExpTime (SparseDepthTwoThresholdSAT c) (encIntThresholdCircuit 1) Sigma.fst (1 - ε)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.decidableInTimeO_sparseDepthTwoThresholdSAT`:
  explicit `DecidableInTimeO` running time `O(2 ^ ((1 - ε) * n) * (L + 1) ^ e)`.

## References

* [R. Impagliazzo, R. Paturi, S. Schneider, *A Satisfiability Algorithm for Sparse Depth Two
  Threshold Circuits*][ImpagliazzoPaturiSchneider2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Turing.MultiTapeTM Cslib.Circuits Cslib.Complexity Cslib.BitString

/-- Satisfiable depth-`≤ 2` integer-weight threshold circuits with total gate arity at most
`c * n`. -/
@[expose] def SparseDepthTwoThresholdSAT (c : ℕ) :
    Set (Σ n, Circuit IntThreshold.signature n 1) :=
  {x | SparseDepthTwo.sparseDepthTwoGuard c x} ∩
    SignatureCircuitSAT IntThreshold.interpretation

/-- Positive exponential savings `ε(c) = 1 / (2 * Q (M - 1))` achieved for `c * n`-wire depth-2
threshold circuits. -/
@[expose] noncomputable def sparseDepthTwoSavings (c : ℕ) : ℝ :=
  1 / (2 * (SparseDepthTwo.scaleQ c (SparseDepthTwo.scaleCount c - 1) : ℝ))

/-- `0 < sparseDepthTwoSavings c < 1` for every `c : ℕ`. -/
theorem sparseDepthTwoSavings_bounds (c : ℕ) :
    0 < sparseDepthTwoSavings c ∧ sparseDepthTwoSavings c < 1 := by
  have hM : 1 ≤ SparseDepthTwo.scaleCount c := by
    have hb : 192 ≤ SparseDepthTwo.scaleBase c := by
      dsimp only [SparseDepthTwo.scaleBase]; have := le_max_right c 1; omega
    dsimp only [SparseDepthTwo.scaleCount]; nlinarith
  have hQ : 4 ≤ SparseDepthTwo.scaleQ c (SparseDepthTwo.scaleCount c - 1) := by
    dsimp only [SparseDepthTwo.scaleQ]
    have := Nat.one_le_pow (SparseDepthTwo.scaleCount c - 1) (SparseDepthTwo.scaleCount c)
      (by omega)
    omega
  have hQr : (4 : ℝ) ≤ (SparseDepthTwo.scaleQ c (SparseDepthTwo.scaleCount c - 1) : ℝ) := by
    exact_mod_cast hQ
  dsimp only [sparseDepthTwoSavings]
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

/-! ### 1. Exhaustive Base-Case Counter (`n < N₀`) -/

/-- Evaluate one raw `IntThreshold` gate on the accumulated wire trace `acc`. -/
@[expose] def evalIntThresholdStep (acc : List Bool) : (List ℤ × ℤ) × List ℕ → List Bool
  | ((weights, bias), inputs) =>
    let s := ((weights.zip inputs).map fun p => if acc.getD p.2 false then p.1 else 0).sum
    acc ++ [decide (bias < s)]

/-- Evaluate a raw `IntThreshold` gate list on input bits `x` and read output wire `out`. -/
@[expose] def evalIntThresholdRaw (x : List Bool) (gates : List ((List ℤ × ℤ) × List ℕ))
    (out : ℕ) : Bool :=
  (gates.foldl evalIntThresholdStep x).getD out false

/-- Bounded exhaustive `#SAT` counter used for `n < sparseThresholdN0 c` (clamped at `0`
otherwise so runtime is always `O(poly(|enc|))`). -/
@[expose] def bruteForceSafe (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) : ℕ :=
  let n' := if x.1 < SparseDepthTwo.sparseThresholdN0 c then x.1 else 0
  let rawGates := x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)
  let outWire := x.2.code.2.getD 0 0
  (allMasks n').countP fun a => evalIntThresholdRaw a rawGates outWire

private theorem foldl_evalIntThresholdStep_eq_evalCode (x : List Bool)
    (gates : List (IntThreshold.Op × List ℕ))
    (har : ∀ g ∈ gates, g.2.length = g.1.arity) :
    (gates.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)).foldl
        evalIntThresholdStep x =
      evalCode IntThreshold.interpretation false x gates := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    have har' : ∀ g' ∈ gates, g'.2.length = g'.1.arity := fun g' hg' =>
      har g' (List.mem_append_left _ hg')
    have hg : g.2.length = g.1.arity := har g (List.mem_append_right _ (List.mem_singleton_self g))
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih har', evalCode_append_singleton]
    simp only [evalIntThresholdStep, IntThreshold.interpretation]
    set t := evalCode IntThreshold.interpretation false x gates
    have hsum :
        (((List.ofFn g.1.weight).zip g.2).map fun p => if t.getD p.2 false then p.1 else 0).sum =
          ∑ i : Fin g.1.arity,
            g.1.weight i * ((g.2[i.val]?.elim false (t.getD · false)).toNat : ℤ) := by
      rw [← List.sum_ofFn]
      have hzip : (List.ofFn g.1.weight).zip g.2 =
          List.ofFn fun i : Fin g.1.arity => (g.1.weight i, g.2.getD i.val 0) := by
        refine List.ext_getElem (by simp [hg]) fun i hi _ => ?_
        simp only [List.length_zip, List.length_ofFn, hg, min_self] at hi
        simp only [List.getElem_zip, List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hg ▸ hi), Option.getD_some]
      rw [hzip, List.map_ofFn]
      congr 1; refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, Function.comp_apply,
        List.getElem?_eq_getElem (hg ▸ hi), Option.elim_some,
        List.getD_eq_getElem?_getD, Option.getD_some]
      cases t[g.2[i]]?.getD false <;> simp
    rw [hsum]

private theorem evalIntThresholdRaw_eq_circuit_eval
    (x : Σ n, Circuit IntThreshold.signature n 1) (k : ℕ) :
    evalIntThresholdRaw (BitString.lowBits x.1 k)
      (x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2))
      (x.2.code.2.getD 0 0) =
    x.2.eval IntThreshold.interpretation
      (fun i : Fin x.1 => (BitString.lowBits x.1 k).getD i.val false) 0 := by
  have har : ∀ g ∈ x.2.code.1, g.2.length = g.1.arity := fun g hg => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact (x.2.isCodeFrom_code.getElem j hj).1
  dsimp only [evalIntThresholdRaw]
  rw [foldl_evalIntThresholdStep_eq_evalCode _ _ har,
    Circuit.eval_eq_getD x.2 IntThreshold.interpretation false _ 0]
  have hof : List.ofFn (fun i : Fin x.1 => (BitString.lowBits x.1 k).getD i.val false) =
      BitString.lowBits x.1 k := by
    refine List.ext_getElem (by simp [length_lowBits]) fun i hi _ => ?_
    simp only [List.length_ofFn] at hi
    have hlen : i < (BitString.lowBits x.1 k).length := by simp [length_lowBits, hi]
    rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      Option.getD_some]
  rw [hof]
  simp only [Circuit.code, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left (by decide : 0 < 1), Option.getD_some]
  rfl

private theorem countP_range_eq_sum (m : ℕ) (P : ℕ → Bool) :
    (List.range m).countP P = ∑ k : Fin m, if P k.val = true then 1 else 0 := by
  rw [List.countP_eq_length_filter, ← List.sum_ofFn]
  have h1 : ((List.range m).filter P).length =
      ((List.range m).map fun k => if P k then 1 else 0).sum := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
        List.length_append, ih]
      cases h : P r <;> simp [h]
  rw [h1]
  congr 1; refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  simp

private theorem bruteForceSafe_eq (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1)
    (hn : x.1 < SparseDepthTwo.sparseThresholdN0 c) :
    bruteForceSafe c x = Finset.card (Finset.univ.filter fun a : BitString x.1 =>
      x.2.eval IntThreshold.interpretation a 0 = true) := by
  dsimp only [bruteForceSafe]
  rw [ite_eq_left hn, allMasks_eq, List.countP_map]
  simp only [Function.comp_def]
  rw [show (fun k => evalIntThresholdRaw (BitString.lowBits x.1 k) _ _) = _ from
      funext (evalIntThresholdRaw_eq_circuit_eval x),
    countP_range_eq_sum, Finset.card_filter]
  let toA (k : Fin (2 ^ x.1)) : BitString x.1 :=
    fun i => (BitString.lowBits x.1 k.val).getD i.val false
  let ofA (a : BitString x.1) : Fin (2 ^ x.1) :=
    ⟨evalBits x.1 (List.ofFn a), evalBits_lt _ _⟩
  have hl : ∀ a, toA (ofA a) = a := fun a => by
    funext i
    have hlb : BitString.lowBits x.1 (evalBits x.1 (List.ofFn a)) = List.ofFn a :=
      evalBits_of_len_eq (length_lowBits _ _) (by simp) (evalBits_lowBits _ _ (evalBits_lt _ _))
    dsimp only [toA, ofA]
    rw [hlb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]
    simp
  have hr : ∀ k, ofA (toA k) = k := fun k => by
    ext
    have hof : List.ofFn (toA k) = BitString.lowBits x.1 k.val := by
      refine List.ext_getElem (by simp [length_lowBits]) fun i hi _ => ?_
      simp only [List.length_ofFn] at hi
      have hlen : i < (BitString.lowBits x.1 k.val).length := by simp [length_lowBits, hi]
      dsimp only [toA]
      rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
        Option.getD_some]
    dsimp only [ofA]; rw [hof, evalBits_lowBits _ _ k.isLt]
  exact Fintype.sum_equiv ⟨toA, ofA, hr, hl⟩
    (fun k => if x.2.eval IntThreshold.interpretation (toA k) 0 = true then (1 : ℕ) else 0)
    (fun a => if x.2.eval IntThreshold.interpretation a 0 = true then (1 : ℕ) else 0)
    fun _ => rfl

private theorem computableInPolyTime_evalIntThresholdRaw :
    ComputableInPolyTime (fun p : (List ((List ℤ × ℤ) × List ℕ) × ℕ) × List Bool =>
      evalIntThresholdRaw p.2 p.1.1 p.1.2)
      (encProd (encProd (encList (encProd (encProd (encList encIntBin) encIntBin)
        (encList encNat))) encNat) encBits) encBool := by
  open ComputableInPolyTime in
  have hstep : ComputableInPolyTime
      (fun q : List Bool × ((List ℤ × ℤ) × List ℕ) => evalIntThresholdStep q.1 q.2)
      (encProd (encList encBool)
        (encProd (encProd (encList encIntBin) encIntBin) (encList encNat)))
      (encList encBool) := by
    have hacc := fst (encList encBool)
      (encProd (encProd (encList encIntBin) encIntBin) (encList encNat))
    have hg := snd (encList encBool)
      (encProd (encProd (encList encIntBin) encIntBin) (encList encNat))
    have hzip := (zip encIntBin encNat).comp (hg.fst'.fst'.prod hg.snd')
    let encRawG := encProd (encProd (encList encIntBin) encIntBin) (encList encNat)
    let encPair := encProd encIntBin encNat
    have hterms := mapWithInput
      (f := fun (q : List Bool × ((List ℤ × ℤ) × List ℕ)) (p : ℤ × ℕ) =>
        if q.1.getD p.2 false then p.1 else 0) hzip
      (ComputableInPolyTime.ite
        (listGetD_binary (encA := encBool) false
          (fst (encProd (encList encBool) encRawG) encPair).fst'
          (snd (encProd (encList encBool) encRawG) encPair).snd')
        (snd (encProd (encList encBool) encRawG) encPair).fst' (const (0 : ℤ)))
    have hsum := intBin_sum.comp hterms
    have hbit := intBin_lt' hg.fst'.snd' hsum
    exact (listAppend' hacc (hbit.cons' (const []))).of_enc_eq fun q => by
      rcases q with ⟨acc, ⟨weights, bias⟩, inputs⟩; rfl
  let encRawList := encList (encProd (encProd (encList encIntBin) encIntBin) (encList encNat))
  have hfold := foldl_of_bounded_growth
    (encA := encProd (encProd (encList encIntBin) encIntBin) (encList encNat))
    (encB := encList encBool)
    (fst (encProd encRawList encNat) encBits).fst'
    (bitsToList.comp (snd (encProd encRawList encNat) encBits))
    hstep (growth := 5) fun acc g => by
      rcases g with ⟨⟨weights, bias⟩, inputs⟩
      dsimp only [evalIntThresholdStep]
      rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
        length_delimit]
      have h2 := encBool_length_le_two
        (decide (bias < ((weights.zip inputs).map fun p =>
          if acc.getD p.2 false then p.1 else 0).sum))
      omega
  exact listGetD_binary (encA := encBool) false hfold
    (fst (encProd encRawList encNat) encBits).snd'

private theorem computableInPolyTime_allMasks_bound (M : ℕ) :
    ComputableInPolyTime (fun n : ℕ => if n < M then allMasks n else allMasks 0)
      encNat (encList encBits) := by
  induction M with
  | zero => exact ComputableInPolyTime.const (allMasks 0)
  | succ M ih =>
    have heq : (fun n : ℕ => if n < M + 1 then allMasks n else allMasks 0) =
        fun n => if n == M then allMasks M else
          if n < M then allMasks n else allMasks 0 := by
      funext n
      by_cases hM : n = M
      · subst hM; simp
      · have hlt : (n < M + 1) ↔ (n < M) := by omega
        simp [hM, hlt]
    rw [heq]
    exact ComputableInPolyTime.ite (ComputableInPolyTime.id'.beq (.const M))
      (.const (allMasks M)) ih

private theorem computableInPolyTime_bruteForceSafe (c : ℕ) :
    ComputableInPolyTime (bruteForceSafe c) (encIntThresholdCircuit 1) encNat := by
  open ComputableInPolyTime in
  have hac := Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have hout := listGetD_binary (encA := encNat) (0 : ℕ) hac.snd'.snd' (const (0 : ℕ))
  have hmasks : ComputableInPolyTime
      (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
        allMasks (if x.1 < SparseDepthTwo.sparseThresholdN0 c then x.1 else 0))
      (encIntThresholdCircuit 1) (encList encBits) :=
    ((computableInPolyTime_allMasks_bound (SparseDepthTwo.sparseThresholdN0 c)).comp
      (unary_to_binary.comp hac.fst')).of_enc_eq fun x =>
      congrArg (encList encBits) (by dsimp only [Function.comp_apply]; split_ifs <;> rfl)
  exact unary_to_binary.comp
    (countPWith (test := fun p : (List ((List ℤ × ℤ) × List ℕ) × ℕ) × List Bool =>
        evalIntThresholdRaw p.2 p.1.1 p.1.2)
      computableInPolyTime_evalIntThresholdRaw
      (SparseDepthTwo.computableInPolyTime_rawGateList.prod hout) hmasks)

/-! ### 2. Full Sparse Depth-Two `#SAT` and SAT Algorithms -/

/-- Exact deterministic `#SAT` counter for `c * n`-wire depth-`≤ 2` integer-weight threshold
circuits (`0` outside `SparseDepthTwo.sparseDepthTwoGuard c`). -/
@[expose] def sparseDepthTwoSharpSAT (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) : ℕ :=
  if SparseDepthTwo.sparseDepthTwoGuardBool c x then
    if x.1 < SparseDepthTwo.sparseThresholdN0 c then
      bruteForceSafe c x
    else
      SparseDepthTwo.countPartitionSharpSAT (SparseDepthTwo.safePartition c x)
  else
    0

/-- Exact `#SAT` correctness of `sparseDepthTwoSharpSAT c x` on every guarded circuit `x`. -/
theorem sparseDepthTwoSharpSAT_eq (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1)
    (hg : SparseDepthTwo.sparseDepthTwoGuard c x) :
    sparseDepthTwoSharpSAT c x =
      Finset.card (Finset.univ.filter fun a : BitString x.1 =>
        x.2.eval IntThreshold.interpretation a 0 = true) := by
  have hgb : SparseDepthTwo.sparseDepthTwoGuardBool c x = true :=
    (SparseDepthTwo.sparseDepthTwoGuardBool_eq c x).mpr hg
  dsimp only [sparseDepthTwoSharpSAT]
  rw [ite_eq_left hgb]
  by_cases hn : x.1 < SparseDepthTwo.sparseThresholdN0 c
  · rw [ite_eq_left hn]; exact bruteForceSafe_eq c x hn
  · rw [ite_eq_right hn]
    have hn0 : SparseDepthTwo.sparseThresholdN0 c ≤ x.1 := by omega
    have hsp : SparseDepthTwo.safePartition c x =
        SparseDepthTwo.computePartition c (SparseDepthTwo.extractSparseForm x) := by
      simp only [SparseDepthTwo.safePartition, hgb, decide_eq_true_eq.mpr hn0, Bool.and_self,
        ↓reduceIte]
    rw [hsp]
    obtain ⟨hn_eq, _, hw_len, htot⟩ := SparseDepthTwo.extractSparseForm_invariants x hg
    obtain ⟨hform, _, _, _, hL, hR, _, hpermV, _, _, _, hpermG, hLonly, hRonly, _⟩ :=
      SparseDepthTwo.partition_spec c (SparseDepthTwo.extractSparseForm x)
        (hn_eq.symm ▸ htot) (hn_eq.symm ▸ hn0) (fun g hg' => hn_eq.symm ▸ hw_len g hg')
    have hcnt := SparseDepthTwo.countPartitionSharpSAT_eq
      (SparseDepthTwo.computePartition c (SparseDepthTwo.extractSparseForm x))
      (hform ▸ hpermV) (hform ▸ hpermG) hLonly hRonly hL hR
    rw [hcnt, hform]
    refine Finset.card_bij
      (fun (a : BitString (SparseDepthTwo.extractSparseForm x).n) _ (i : Fin x.1) =>
        a (Fin.cast hn_eq.symm i)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have hev := SparseDepthTwo.eval_extractSparseForm x hg.1
        (fun i : Fin x.1 => a (Fin.cast hn_eq.symm i))
      have hfun : (fun i : Fin (SparseDepthTwo.extractSparseForm x).n =>
          (fun j : Fin x.1 => a (Fin.cast hn_eq.symm j)) ⟨i.val, i.isLt⟩) = a :=
        funext fun i => congrArg a (Fin.ext rfl)
      rw [← hev, hfun]
      exact ha
    · intro a₁ _ a₂ _ h
      refine funext fun i => ?_
      have h' := congrFun h (Fin.cast hn_eq i)
      exact (congrArg a₁ (Fin.ext rfl)).symm.trans (h'.trans (congrArg a₂ (Fin.ext rfl)))
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨fun i : Fin (SparseDepthTwo.extractSparseForm x).n =>
        b (Fin.cast hn_eq i), ?_, funext fun i => congrArg b (Fin.ext rfl)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hev := SparseDepthTwo.eval_extractSparseForm x hg.1 b
      have hfun : (fun i : Fin (SparseDepthTwo.extractSparseForm x).n => b ⟨i.val, i.isLt⟩) =
          fun i => b (Fin.cast hn_eq i) := funext fun i => congrArg b (Fin.ext rfl)
      rw [← hfun, hev]
      exact hb

private theorem sparseDepthTwoSharpSAT_le_two_pow (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) :
    sparseDepthTwoSharpSAT c x ≤ 2 ^ x.1 := by
  by_cases hg : SparseDepthTwo.sparseDepthTwoGuard c x
  · rw [sparseDepthTwoSharpSAT_eq c x hg]
    calc Finset.card (Finset.univ.filter fun a : BitString x.1 =>
            x.2.eval IntThreshold.interpretation a 0 = true)
        ≤ Finset.card (Finset.univ : Finset (BitString x.1)) :=
          Finset.card_le_univ _
      _ = 2 ^ x.1 := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · have hgb : SparseDepthTwo.sparseDepthTwoGuardBool c x = false := by
      cases hb : SparseDepthTwo.sparseDepthTwoGuardBool c x
      · rfl
      · exact False.elim (hg ((SparseDepthTwo.sparseDepthTwoGuardBool_eq c x).mp hb))
    simp only [sparseDepthTwoSharpSAT, hgb, Bool.false_eq_true, ↓reduceIte]
    exact Nat.zero_le _

private theorem partition_exponent_le_savings_pos (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1)
    (h : (SparseDepthTwo.sparseDepthTwoGuardBool c x &&
      decide (SparseDepthTwo.sparseThresholdN0 c ≤ x.1)) = true) :
    2 ^ ((SparseDepthTwo.safePartition c x).freeVars.length +
      (SparseDepthTwo.safePartition c x).scaleS +
      (SparseDepthTwo.safePartition c x).scaleS / 4) ≤
      Nat.ceil ((2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ))) := by
  have hg : SparseDepthTwo.sparseDepthTwoGuard c x :=
    (SparseDepthTwo.sparseDepthTwoGuardBool_eq c x).mp ((Bool.and_eq_true _ _).mp h).1
  have hn0 : SparseDepthTwo.sparseThresholdN0 c ≤ x.1 :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
  obtain ⟨hn_eq, _, hw_len, htot⟩ := SparseDepthTwo.extractSparseForm_invariants x hg
  obtain ⟨_, _, _, _, _, _, hF, _, hs64, h4s, hlt_n, _⟩ :=
    SparseDepthTwo.partition_spec c (SparseDepthTwo.extractSparseForm x)
      (hn_eq.symm ▸ htot) (hn_eq.symm ▸ hn0) (fun g hg' => hn_eq.symm ▸ hw_len g hg')
  have hsp : SparseDepthTwo.safePartition c x =
      SparseDepthTwo.computePartition c (SparseDepthTwo.extractSparseForm x) := by
    dsimp only [SparseDepthTwo.safePartition]; rw [ite_eq_left h]
  set P := SparseDepthTwo.safePartition c x
  set s := P.scaleS
  set Q := SparseDepthTwo.scaleQ c (SparseDepthTwo.scaleCount c - 1)
  have hF' : P.freeVars.length = x.1 - 2 * s := by simpa only [s, P, hsp, hn_eq] using hF
  have hs64' : 64 ≤ s := by simpa only [s, P, hsp] using hs64
  have h4s' : 4 * s ≤ x.1 := by simpa only [s, P, hsp, hn_eq] using h4s
  have hlt_n' : x.1 < Q * (s + 1) := by simpa only [s, P, hsp, hn_eq, Q] using hlt_n
  have hstep1 : s + 1 ≤ 2 * (s - s / 4) := by omega
  have hstep2 : x.1 ≤ 2 * Q * (s - s / 4) := by
    have hm := Nat.mul_le_mul_left Q hstep1
    have hlt_m : x.1 ≤ Q * (2 * (s - s / 4)) := (hlt_n'.le).trans hm
    exact hlt_m.trans_eq (by ring)
  have hexp_nat : P.freeVars.length + s + s / 4 = x.1 - (s - s / 4) := by omega
  have hQpos : (0 : ℝ) < Q := by
    have : 1 ≤ Q := by
      dsimp only [Q, SparseDepthTwo.scaleQ]
      have hb : 1 ≤ SparseDepthTwo.scaleBase c := by
        dsimp only [SparseDepthTwo.scaleBase]; have := le_max_right c 1; omega
      have hcnt : 1 ≤ SparseDepthTwo.scaleCount c := by
        dsimp only [SparseDepthTwo.scaleCount]; nlinarith
      have := Nat.one_le_pow (SparseDepthTwo.scaleCount c - 1) (SparseDepthTwo.scaleCount c) hcnt
      omega
    exact_mod_cast this
  have hdiv : (x.1 : ℝ) / (2 * (Q : ℝ)) ≤ ((s - s / 4 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (hstep2.trans_eq (by ring) : x.1 ≤ (s - s / 4) * (2 * Q))
  have hexp_real : ((P.freeVars.length + s + s / 4 : ℕ) : ℝ) ≤
      (1 - sparseDepthTwoSavings c) * (x.1 : ℝ) := by
    rw [hexp_nat, Nat.cast_sub (by omega)]
    dsimp only [sparseDepthTwoSavings]
    nlinarith [hdiv, show (1 - 1 / (2 * (Q : ℝ))) * (x.1 : ℝ) =
      (x.1 : ℝ) - (x.1 : ℝ) / (2 * (Q : ℝ)) by ring]
  have hrpow : ((2 ^ (P.freeVars.length + s + s / 4) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ)) := by
    push_cast
    rw [← Real.rpow_natCast 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2) hexp_real
  exact_mod_cast hrpow.trans (Nat.le_ceil _)

private theorem partition_exponent_le_savings (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) :
    2 ^ ((SparseDepthTwo.safePartition c x).freeVars.length +
      (SparseDepthTwo.safePartition c x).scaleS +
      (SparseDepthTwo.safePartition c x).scaleS / 4) ≤
      Nat.ceil ((2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ))) := by
  by_cases h : SparseDepthTwo.sparseDepthTwoGuardBool c x &&
      decide (SparseDepthTwo.sparseThresholdN0 c ≤ x.1)
  · exact partition_exponent_le_savings_pos c x h
  · have hsp : SparseDepthTwo.safePartition c x = default := by
      dsimp only [SparseDepthTwo.safePartition]; rw [ite_eq_right h]
    rw [hsp]
    simp only [show (default : SparseDepthTwo.SparsePartition).freeVars = [] from rfl,
      show (default : SparseDepthTwo.SparsePartition).scaleS = 0 from rfl,
      List.length_nil, Nat.zero_div, add_zero, pow_zero]
    have hs : 0 ≤ 1 - sparseDepthTwoSavings c := by linarith [(sparseDepthTwoSavings_bounds c).2]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ)) :=
      Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 2) (by positivity)
    exact_mod_cast h1.trans (Nat.le_ceil _)

private theorem sparseDepthTwo_sharpSAT_branch_bound (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) (dg dlt dbf dp : ℕ) :
    let e := max (max dg dlt) (max (max dbf dp) 1)
    let L := (encIntThresholdCircuit 1 x).length
    let M := Nat.ceil ((2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ)))
    (L + 1) ^ dg + (if SparseDepthTwo.sparseDepthTwoGuardBool c x then
      (L + 1) ^ dlt + (if decide (x.1 < SparseDepthTwo.sparseThresholdN0 c) then
        (L + 1) ^ dbf
      else 2 ^ ((SparseDepthTwo.safePartition c x).freeVars.length +
        (SparseDepthTwo.safePartition c x).scaleS +
        (SparseDepthTwo.safePartition c x).scaleS / 4) * (L + 1) ^ dp)
    else L) ≤ 3 * (M * (L + 1) ^ e + 1) := by
  intro e L M
  have hM : 1 ≤ M := by
    have hs : 0 ≤ 1 - sparseDepthTwoSavings c := by linarith [(sparseDepthTwoSavings_bounds c).2]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ)) :=
      Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 2) (by positivity)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have hp_dg : (L + 1) ^ dg ≤ M * (L + 1) ^ e :=
    (Nat.pow_le_pow_right hL1 (by omega)).trans (Nat.le_mul_of_pos_left _ hM)
  have hp_dlt : (L + 1) ^ dlt ≤ M * (L + 1) ^ e :=
    (Nat.pow_le_pow_right hL1 (by omega)).trans (Nat.le_mul_of_pos_left _ hM)
  have hp_dbf : (L + 1) ^ dbf ≤ M * (L + 1) ^ e :=
    (Nat.pow_le_pow_right hL1 (by omega)).trans (Nat.le_mul_of_pos_left _ hM)
  have hp_dp : 2 ^ ((SparseDepthTwo.safePartition c x).freeVars.length +
      (SparseDepthTwo.safePartition c x).scaleS +
      (SparseDepthTwo.safePartition c x).scaleS / 4) * (L + 1) ^ dp ≤ M * (L + 1) ^ e :=
    Nat.mul_le_mul (partition_exponent_le_savings c x) (Nat.pow_le_pow_right hL1 (by omega))
  have hp_L : L ≤ M * (L + 1) ^ e :=
    ((Nat.le_succ L).trans (Nat.le_self_pow (by omega : e ≠ 0) (L + 1))).trans
      (Nat.le_mul_of_pos_left _ hM)
  split_ifs <;> omega

/-- **Main `#SAT` theorem (`Impagliazzo–Paturi–Schneider 2013`)**: exact deterministic counting of
satisfying assignments of `c * n`-wire depth-`≤ 2` integer-weight threshold circuits in native
`Turing.MultiTapeTM.ComputableInO` time and space `O(⌈2 ^ ((1 - ε(c)) * n)⌉₊ * (L + 1) ^ e)`. -/
theorem exists_sparseDepthTwo_sharpSAT_native (c : ℕ) :
    ∃ (e : ℕ) (count : (Σ n, Circuit IntThreshold.signature n 1) → ℕ),
      (∀ x, SparseDepthTwo.sparseDepthTwoGuard c x →
        count x = Finset.card (Finset.univ.filter fun a : BitString x.1 =>
          x.2.eval IntThreshold.interpretation a 0 = true)) ∧
      (∀ x, ¬ SparseDepthTwo.sparseDepthTwoGuard c x → count x = 0) ∧
      (∀ x, count x ≤ 2 ^ x.1) ∧
      ComputableInO count (encIntThresholdCircuit 1) encNat
        (fun x => Nat.ceil ((2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ))) *
          ((encIntThresholdCircuit 1 x).length + 1) ^ e)
        (fun x => Nat.ceil ((2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ))) *
          ((encIntThresholdCircuit 1 x).length + 1) ^ e) := by
  open ComputableInO in
  have hac := Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have hltPT : ComputableInPolyTime
      (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
        decide (x.1 < SparseDepthTwo.sparseThresholdN0 c))
      (encIntThresholdCircuit 1) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hac.fst')
      (.const (SparseDepthTwo.sparseThresholdN0 c))
  obtain ⟨dg, io_g⟩ :=
    (SparseDepthTwo.computableInPolyTime_sparseDepthTwoGuardBool c).exists_computableInO_pow
  obtain ⟨dlt, io_lt⟩ := hltPT.exists_computableInO_pow
  obtain ⟨dbf, io_bf⟩ := (computableInPolyTime_bruteForceSafe c).exists_computableInO_pow
  obtain ⟨dp, io_p⟩ := SparseDepthTwo.computableInO_countSafePartition c
  let io_inner := iteDecide io_lt io_bf io_p
  let io_all := io_g.ite io_inner (ComputableInO.const (0 : ℕ))
  let e := max (max dg dlt) (max (max dbf dp) 1)
  refine ⟨e, sparseDepthTwoSharpSAT c, sparseDepthTwoSharpSAT_eq c, ?_,
    sparseDepthTwoSharpSAT_le_two_pow c, io_all.mono 3
      (fun x => sparseDepthTwo_sharpSAT_branch_bound c x dg dlt dbf dp)
      (fun x => sparseDepthTwo_sharpSAT_branch_bound c x dg dlt dbf dp)⟩
  intro x hng
  have hgb : SparseDepthTwo.sparseDepthTwoGuardBool c x = false := by
    cases hb : SparseDepthTwo.sparseDepthTwoGuardBool c x
    · rfl
    · exact False.elim (hng ((SparseDepthTwo.sparseDepthTwoGuardBool_eq c x).mp hb))
  simp only [sparseDepthTwoSharpSAT, hgb, Bool.false_eq_true, ↓reduceIte]

private theorem sparseDepthTwo_decider_time_bound (c e dp : ℕ)
    (count : (Σ n, Circuit IntThreshold.signature n 1) → ℕ)
    (hle : ∀ x, count x ≤ 2 ^ x.1) (x : Σ n, Circuit IntThreshold.signature n 1) :
    ((Nat.ceil ((2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ))) *
        ((encIntThresholdCircuit 1 x).length + 1) ^ e +
        ((encNat (count x)).length + 1) ^ dp : ℕ) : ℝ) ≤
      ((2 + 2 ^ dp : ℕ) : ℝ) *
        ((2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ)) *
          (((encIntThresholdCircuit 1 x).length : ℝ) + 1) ^ max e dp) := by
  set L := (encIntThresholdCircuit 1 x).length
  set R : ℝ := (2 : ℝ) ^ ((1 - sparseDepthTwoSavings c) * (x.1 : ℝ))
  have hx1 : x.1 ≤ L :=
    Circuit.le_length_encCircuit (σ := IntThreshold.signature) (m := 1) encIntThresholdOp x
  have hlen : (encNat (count x)).length ≤ L + 1 :=
    (length_encNat_le_of_lt_two_pow ((hle x).trans_lt (Nat.pow_lt_pow_right (by omega)
      (Nat.lt_succ_self _)))).trans (Nat.add_le_add_right hx1 1)
  have hpow_dp : ((encNat (count x)).length + 1) ^ dp ≤ 2 ^ dp * (L + 1) ^ dp :=
    (Nat.pow_le_pow_left (by omega) dp).trans_eq (Nat.mul_pow 2 (L + 1) dp)
  have hs : 0 ≤ 1 - sparseDepthTwoSavings c := by linarith [(sparseDepthTwoSavings_bounds c).2]
  have hR1 : (1 : ℝ) ≤ R := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 2) (by positivity)
  have hceil : (Nat.ceil R : ℝ) ≤ 2 * R := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ R)
    linarith
  have hL1r : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
  have hL_pow1 : ((L : ℝ) + 1) ^ e ≤ ((L : ℝ) + 1) ^ max e dp :=
    pow_le_pow_right₀ hL1r (le_max_left e dp)
  have hL_pow2 : ((L : ℝ) + 1) ^ dp ≤ ((L : ℝ) + 1) ^ max e dp :=
    pow_le_pow_right₀ hL1r (le_max_right e dp)
  have ht1 : (Nat.ceil R : ℝ) * ((L : ℝ) + 1) ^ e ≤
      2 * (R * ((L : ℝ) + 1) ^ max e dp) :=
    (mul_le_mul hceil hL_pow1 (by positivity) (by positivity)).trans_eq (by ring)
  have ht2 : (((encNat (count x)).length : ℝ) + 1) ^ dp ≤
      (2 ^ dp : ℝ) * (R * ((L : ℝ) + 1) ^ max e dp) := by
    have hp2 : (((encNat (count x)).length : ℝ) + 1) ^ dp ≤
        (2 ^ dp : ℝ) * ((L : ℝ) + 1) ^ max e dp :=
      (by exact_mod_cast hpow_dp : (((encNat (count x)).length : ℝ) + 1) ^ dp ≤
        (2 ^ dp : ℝ) * ((L : ℝ) + 1) ^ dp).trans
        (mul_le_mul_of_nonneg_left hL_pow2 (by positivity))
    exact hp2.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hR1 (by positivity)).trans_eq' (one_mul _)) (by positivity))
  push_cast
  calc (Nat.ceil R : ℝ) * ((L : ℝ) + 1) ^ e + (((encNat (count x)).length : ℝ) + 1) ^ dp
      ≤ 2 * (R * ((L : ℝ) + 1) ^ max e dp) +
          (2 ^ dp : ℝ) * (R * ((L : ℝ) + 1) ^ max e dp) := add_le_add ht1 ht2
    _ = (2 + (2 ^ dp : ℝ)) * (R * ((L : ℝ) + 1) ^ max e dp) := by ring

/-- Decision complexity consequence (`DecidableInExpTime`): sparse (`c * n`-wire) depth-`≤ 2`
integer-weight threshold circuit SAT is decidable in deterministic time
`O(2 ^ ((1 - ε(c)) * n) * poly(L))`. -/
theorem decidableInExpTime_sparseDepthTwoThresholdSAT (c : ℕ) :
    DecidableInExpTime (SparseDepthTwoThresholdSAT c) (encIntThresholdCircuit 1)
      Sigma.fst (1 - sparseDepthTwoSavings c) := by
  obtain ⟨e, count, hcnt, hzero, hle, io_cnt⟩ := exists_sparseDepthTwo_sharpSAT_native c
  obtain ⟨dp, io_pos⟩ := ComputableInPolyTime.binary_pos.exists_computableInO_pow
  have hdec : ∀ x, x ∈ SparseDepthTwoThresholdSAT c ↔ decide (0 < count x) = true := by
    intro x
    simp only [decide_eq_true_eq, SparseDepthTwoThresholdSAT, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_SignatureCircuitSAT]
    constructor
    · rintro ⟨hg, a, ha⟩
      rw [hcnt x hg, Finset.card_pos]
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    · intro hpos
      have hg : SparseDepthTwo.sparseDepthTwoGuard c x := by
        by_contra hng; rw [hzero x hng] at hpos; omega
      rw [hcnt x hg, Finset.card_pos] at hpos
      obtain ⟨a, ha⟩ := hpos
      exact ⟨hg, a, (Finset.mem_filter.mp ha).2⟩
  exact DecidableInExpTime.of_computableInO (io_pos.comp io_cnt) hdec (2 + 2 ^ dp) (max e dp)
    (sparseDepthTwo_decider_time_bound c e dp count hle)

/-- Explicit `DecidableInTimeO` exponential-time bound for sparse depth-`≤ 2` threshold SAT. -/
theorem decidableInTimeO_sparseDepthTwoThresholdSAT (c : ℕ) :
    ∃ e : ℕ, DecidableInTimeO (SparseDepthTwoThresholdSAT c) (encIntThresholdCircuit 1)
      fun x => 2 ^ ((1 - sparseDepthTwoSavings c) * x.1) *
        ((encIntThresholdCircuit 1 x).length + 1) ^ e :=
  decidableInExpTime_sparseDepthTwoThresholdSAT c

/-! ### 3. Boundary and Non-Vacuity Witnesses -/

private def sampleWireOneOp : IntThreshold.Op := ⟨1, ![1], 0⟩

private def sampleWireOneCircuit : Σ n, Circuit IntThreshold.signature n 1 :=
  ⟨1, ⟨Program.empty.gate ⟨sampleWireOneOp, ![Wire.input 0]⟩, fun _ => Wire.gate 0⟩⟩

private def sampleUnsatZeroOp : IntThreshold.Op := ⟨0, ![], 1⟩

private def sampleUnsatZeroCircuit : Σ n, Circuit IntThreshold.signature n 1 :=
  ⟨0, ⟨Program.empty.gate ⟨sampleUnsatZeroOp, ![]⟩, fun _ => Wire.gate 0⟩⟩

private def sampleDenseTwoOp : IntThreshold.Op := ⟨2, ![1, 1], 0⟩

private def sampleDenseRejectCircuit : Σ n, Circuit IntThreshold.signature n 1 :=
  ⟨1, ⟨Program.empty.gate ⟨sampleDenseTwoOp, ![Wire.input 0, Wire.input 0]⟩, fun _ => Wire.gate 0⟩⟩

private example :
    SparseDepthTwo.sparseDepthTwoGuard 1 sampleWireOneCircuit ∧
      sampleWireOneCircuit ∈ SparseDepthTwoThresholdSAT 1 ∧
      sparseDepthTwoSharpSAT 1 sampleWireOneCircuit = 1 := by
  have hg : SparseDepthTwo.sparseDepthTwoGuard 1 sampleWireOneCircuit := by
    rw [← SparseDepthTwo.sparseDepthTwoGuardBool_eq]; decide
  refine ⟨hg, ⟨hg, fun _ => true, by decide⟩, ?_⟩
  rw [sparseDepthTwoSharpSAT_eq 1 sampleWireOneCircuit hg, Finset.card_eq_one]
  refine ⟨fun _ => true, ?_⟩
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have ha : a = fun _ => a ⟨0, Nat.zero_lt_one⟩ := funext fun ⟨i, hi⟩ => by
    change i < 1 at hi
    have : i = 0 := by omega
    subst this; rfl
  rw [ha]; cases a ⟨0, Nat.zero_lt_one⟩ <;> decide

private example :
    SparseDepthTwo.sparseDepthTwoGuard 1 sampleUnsatZeroCircuit ∧
      sampleUnsatZeroCircuit ∉ SparseDepthTwoThresholdSAT 1 ∧
      sparseDepthTwoSharpSAT 1 sampleUnsatZeroCircuit = 0 := by
  have hg : SparseDepthTwo.sparseDepthTwoGuard 1 sampleUnsatZeroCircuit := by
    rw [← SparseDepthTwo.sparseDepthTwoGuardBool_eq]; decide
  have hunsat : ∀ a : BitString 0,
      sampleUnsatZeroCircuit.2.eval IntThreshold.interpretation a 0 = false := fun a => by
    have ha : a = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [ha]
    decide
  refine ⟨hg, ?_, ?_⟩
  · rintro ⟨_, a, ha⟩; exact Bool.false_ne_true ((hunsat a).symm.trans ha)
  · rw [sparseDepthTwoSharpSAT_eq 1 sampleUnsatZeroCircuit hg, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro a _; rw [hunsat a]; decide

private example :
    ¬ SparseDepthTwo.sparseDepthTwoGuard 1 sampleDenseRejectCircuit ∧
      sampleDenseRejectCircuit ∉ SparseDepthTwoThresholdSAT 1 ∧
      sparseDepthTwoSharpSAT 1 sampleDenseRejectCircuit = 0 := by
  have hng : ¬ SparseDepthTwo.sparseDepthTwoGuard 1 sampleDenseRejectCircuit := by
    rw [← SparseDepthTwo.sparseDepthTwoGuardBool_eq]; decide
  refine ⟨hng, fun h => hng h.1, ?_⟩
  have hgb : SparseDepthTwo.sparseDepthTwoGuardBool 1 sampleDenseRejectCircuit = false := by
    decide
  simp only [sparseDepthTwoSharpSAT, hgb, Bool.false_eq_true, ↓reduceIte]

end Cslib.Circuits.Boolean.WeightedThreshold
