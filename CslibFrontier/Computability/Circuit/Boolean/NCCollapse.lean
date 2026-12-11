/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SmallWeights
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EXPEqMA
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-uniform `NC/poly` and fixed-level collapse consequences

`NCPoly` is the canonical non-uniform polylogarithmic-depth class `⋃ i, NC i`, equal to the unions
of the `AC`, `TC`, and arbitrary real-weight `WeightedThreshold` polylogarithmic-depth hierarchies
(`NCPoly_eq_iUnion_AC`, `NCPoly_eq_iUnion_TC`, `NCPoly_eq_iUnion_weightedThreshold`) and contained
in `P/poly` (`NCPoly_subset_PPoly`).

Hardwiring the framed De Morgan circuit prefix `evalPrefix C` into a De Morgan circuit family for
`circuitEvalLanguage ∈ P` (`UniversalSimulation.lean`) via `wordConstCircuit` (`2` constant
gates, depth `+ 1`) proves that **`circuitEvalLanguage ∈ NC k₀` collapses all of `P/poly` and
`NC/poly` down to the single fixed level `NC k₀`** (`PPoly_eq_NC_of_circuitEvalLanguage_mem_NC`,
valid for every `k₀ : ℕ`, including `k₀ = 0`). In particular, `P ⊆ NC/poly ↔ P/poly = NC/poly`
(`P_subset_NCPoly_iff_PPoly_eq_NCPoly`).

Combining this fixed-level circuit collapse with `PSPACE ⊆ P/poly → PSPACE = MA`,
`EXP ⊆ P/poly → EXP = MA`, and Impagliazzo–Kabanets–Wigderson (`NEXP ⊆ P/poly → NEXP = EXP = MA`)
via `EasyWitness` yields the joint uniform and fixed-level circuit collapses under
`PSPACE ⊆ NC/poly`, `EXP ⊆ NC/poly`, and `NEXP ⊆ NC/poly`.

## Main definitions

* `Cslib.Circuits.Boolean.NCPoly`: non-uniform `NC/poly = ⋃ i, NC i`.

## Main results

* `Cslib.Circuits.Boolean.NCPoly_subset_PPoly`, `NCPoly_eq_iUnion_AC`, `NCPoly_eq_iUnion_TC`,
  `NCPoly_eq_iUnion_weightedThreshold`: basic equalities and containment in `P/poly`.
* `Cslib.Circuits.Boolean.PPoly_eq_NC_of_circuitEvalLanguage_mem_NC`,
  `Cslib.Circuits.Boolean.exists_PPoly_eq_NC_of_P_subset_NCPoly`,
  `Cslib.Circuits.Boolean.P_subset_NCPoly_iff_PPoly_eq_NCPoly`: fixed-level `P/poly = NC k₀`
  collapse and `P ⊆ NC/poly ↔ P/poly = NC/poly`.
* `Cslib.Circuits.Boolean.PSPACE_collapse_of_PSPACE_subset_NCPoly`,
  `Cslib.Circuits.Boolean.EXP_collapse_of_EXP_subset_NCPoly`,
  `Cslib.Circuits.Boolean.NEXP_collapse_of_NEXP_subset_NCPoly`: simultaneous fixed-level `NC k₀`
  and Merlin–Arthur / PH collapses for `PSPACE`, `EXP`, and `NEXP`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.7 & Chapter 20]
  [AroraBarak09]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Lemma 5.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity Finset Turing.MultiTapeTM

/-- **Non-uniform `NC/poly`**: languages over `Bool` decided by polynomial-size,
polylogarithmic-depth fan-in-2 De Morgan circuits (`⋃ i, NC i`). -/
def NCPoly : Set (Language Bool) :=
  ⋃ i, NC i

/-- Membership in `NCPoly`: membership in `NC i` for some `i : ℕ`. -/
theorem mem_NCPoly_iff {L : Language Bool} : L ∈ NCPoly ↔ ∃ i, L ∈ NC i :=
  Set.mem_iUnion

/-- Every level `NC i` is contained in `NCPoly`. -/
theorem NC_subset_NCPoly (i : ℕ) : NC i ⊆ NCPoly :=
  Set.subset_iUnion NC i

/-- **`NC/poly ⊆ P/poly`**: polylogarithmic-depth polynomial-size circuits are polynomial-size. -/
theorem NCPoly_subset_PPoly : NCPoly ⊆ PPoly :=
  Set.iUnion_subset NC_subset_PPoly

/-- **`NC/poly = AC/poly`**: unbounded-fan-in `AND`/`OR` does not change polylogarithmic depth. -/
theorem NCPoly_eq_iUnion_AC : NCPoly = ⋃ i, AC i :=
  iUnion_NC_eq_iUnion_AC

/-- **`NC/poly = TC/poly`**: majority gates do not change polylogarithmic depth. -/
theorem NCPoly_eq_iUnion_TC : NCPoly = ⋃ i, TC i :=
  (Set.iUnion_mono fun i => (NC_subset_AC i).trans (AC_subset_TC i)).antisymm <|
    Set.iUnion_subset fun i => (TC_subset_NC_succ i).trans (Set.subset_iUnion NC (i + 1))

/-! ### Real-weight threshold gates in `NC/poly` -/

/-- Strict integer threshold realization of an arbitrary real-weight `WeightedThreshold.Op` via
`SmallWeights.exists_small_real_threshold`. -/
private noncomputable def realOpToInt (op : WeightedThreshold.Op) : IntThreshold.Op :=
  let h := SmallWeights.exists_small_real_threshold op.weight op.threshold
  ⟨op.arity, h.choose, h.choose_spec.choose - 1⟩

private theorem realOpToInt_eval (op : WeightedThreshold.Op) (x : BitString op.arity) :
    IntThreshold.interpretation (realOpToInt op) x = WeightedThreshold.interpretation op x := by
  have hspec :=
    (SmallWeights.exists_small_real_threshold op.weight op.threshold).choose_spec.choose_spec.2.2 x
  have hsumR : (∑ i, if x i then op.weight i else 0) = ∑ i, op.weight i * (x i).toNat :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  have hsumZ :
      (∑ i, if x i then (realOpToInt op).weight i else 0) =
        ∑ i, (realOpToInt op).weight i * ((x i).toNat : ℤ) :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  dsimp only [realOpToInt] at hsumZ ⊢
  rw [hsumR, hsumZ] at hspec
  simp only [IntThreshold.interpretation, WeightedThreshold.interpretation, decide_eq_decide,
    Int.sub_one_lt_iff]
  exact hspec.symm

private theorem width_realOpToInt_le (op : WeightedThreshold.Op) :
    (realOpToInt op).width ≤ (op.arity + 2) ^ 2 := by
  obtain ⟨hw, ht, -⟩ :=
    (SmallWeights.exists_small_real_threshold op.weight op.threshold).choose_spec.choose_spec
  have hwB (i : Fin (realOpToInt op).arity) :
      |(realOpToInt op).weight i| ≤ ((SmallWeights.weightBound op.arity + 1 : ℕ) : ℤ) := by
    change |(SmallWeights.exists_small_real_threshold op.weight op.threshold).choose i| ≤ _
    have := hw i
    push_cast
    linarith
  have hbB : |(realOpToInt op).bias| ≤ ((SmallWeights.weightBound op.arity + 1 : ℕ) : ℤ) := by
    let t := (SmallWeights.exists_small_real_threshold op.weight op.threshold).choose_spec.choose
    change |t - 1| ≤ _
    have htri := abs_sub t 1
    have h1 : |(1 : ℤ)| = 1 := by decide
    push_cast
    linarith
  refine ((realOpToInt op).width_le hwB hbB).trans (Nat.size_le.mpr ?_)
  change (2 * op.arity + 2) * (SmallWeights.weightBound op.arity + 1 + 1) < 2 ^ (op.arity + 2) ^ 2
  rcases h : op.arity with _ | k'
  · decide
  · have hfac : (k' + 1 + 1).factorial ≤ 2 ^ ((k' + 2) * (k' + 2)) :=
      (Nat.factorial_le_pow _).trans
        (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    have hpow2 : 2 ^ 1 ≤ 2 ^ ((k' + 2) * (k' + 2)) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h2 : SmallWeights.weightBound (k' + 1) + 2 ≤ 2 ^ (1 + (k' + 2) * (k' + 2)) := by
      rw [SmallWeights.weightBound, pow_add, pow_one]
      omega
    have h4 : 2 * (k' + 1) + 2 ≤ 2 ^ (k' + 2) := by
      have : k' + 1 < 2 ^ (k' + 1) := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
    calc (2 * (k' + 1) + 2) * (SmallWeights.weightBound (k' + 1) + 1 + 1)
        ≤ 2 ^ (k' + 2) * 2 ^ (1 + (k' + 2) * (k' + 2)) := Nat.mul_le_mul h4 h2
      _ = 2 ^ ((k' + 2) + (1 + (k' + 2) * (k' + 2))) := (pow_add ..).symm
      _ < 2 ^ ((k' + 3) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

private noncomputable def realOpToDeMorgan (op : WeightedThreshold.Op) :
    Circuit Boolean.signature op.arity 1 :=
  (realOpToInt op).deMorganCircuit

/-- Deduplicate repeated argument wires of a real-weight threshold gate via `lineWeight`. -/
private noncomputable def dedupRealLine {n g : ℕ} (line : Line WeightedThreshold.signature n g) :
    Line WeightedThreshold.signature n g :=
  let L := (List.ofFn line.wires).dedup
  ⟨⟨L.length, fun i => WeightedThreshold.lineWeight line (L.get i), line.op.threshold⟩, L.get⟩

private theorem eval_dedupRealLine {n g : ℕ} (line : Line WeightedThreshold.signature n g)
    (x : Fin n → Bool) (gates : Fin g → Bool) :
    (dedupRealLine line).eval WeightedThreshold.interpretation x gates =
      line.eval WeightedThreshold.interpretation x gates := by
  classical
  set L := (List.ofFn line.wires).dedup
  change decide (line.op.threshold ≤
      ∑ i : Fin L.length,
        WeightedThreshold.lineWeight line (L.get i) * (Wire.elim x gates (L.get i)).toNat) =
    decide (line.op.threshold ≤
      ∑ a : Fin line.op.arity, line.op.weight a * (Wire.elim x gates (line.wires a)).toNat)
  congr 2
  have hinj : Function.Injective L.get := List.nodup_iff_injective_get.mp (List.nodup_dedup _)
  have hrange :
      (∑ i : Fin L.length,
          WeightedThreshold.lineWeight line (L.get i) * (Wire.elim x gates (L.get i)).toNat) =
        ∑ w : Wire n g, WeightedThreshold.lineWeight line w * (Wire.elim x gates w).toNat := by
    rw [← Finset.sum_image (f := fun w => WeightedThreshold.lineWeight line w *
          ((Wire.elim x gates w).toNat : ℝ)) (g := L.get) (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_subset (subset_univ _) fun w _ hnot => ?_
    have hzero : WeightedThreshold.lineWeight line w = 0 :=
      Finset.sum_eq_zero fun a ha => by
        exfalso
        have hmem : w ∈ L :=
          (mem_filter.mp ha).2 ▸ List.mem_dedup.mpr (List.mem_ofFn.mpr ⟨a, rfl⟩)
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
        exact hnot (mem_image.mpr ⟨i, mem_univ i, hi⟩)
    rw [hzero, zero_mul]
  rw [hrange, ← sum_fiberwise univ line.wires
    (fun a => line.op.weight a * ((Wire.elim x gates (line.wires a)).toNat : ℝ))]
  refine sum_congr rfl fun w _ => ?_
  rw [WeightedThreshold.lineWeight, sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

private theorem depth_dedupRealLine_le {n g : ℕ} (line : Line WeightedThreshold.signature n g)
    (depths : Wire n g → ℕ) : (dedupRealLine line).depth depths ≤ line.depth depths := by
  refine ((Line.depth_le_add_one_iff _ depths (d := line.depth depths - 1)).2 fun i => ?_).trans
    (Nat.sub_add_cancel (line.depth_pos depths)).le
  obtain ⟨a, ha⟩ := List.mem_ofFn.mp (List.mem_dedup.mp (List.get_mem _ i))
  simpa only [dedupRealLine, ← ha] using Nat.le_sub_one_of_lt (line.wireDepth_lt_depth depths a)

private theorem arity_mapLines_dedupRealLine_le {n g : ℕ}
    (p : Program WeightedThreshold.signature n g) (k : Fin g) :
    ((p.mapLines dedupRealLine).lines k).op.arity ≤ n + g := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [Program.mapLines_gate, Program.lines_gate_last, Line.mapWires_op]
      exact ((List.nodup_dedup _).length_le_card.trans_eq Wire.card).trans (Nat.le_succ _)
    | cast k =>
      rw [Program.mapLines_gate, Program.lines_gate_castSucc, Line.mapWires_op]
      exact (ih k).trans (Nat.le_succ _)

private theorem weightedThreshold_polylogDepth_subset_NC_succ (i : ℕ) :
    PolylogDepth WeightedThreshold.interpretation i ⊆ NC (i + 1) := by
  rintro L ⟨c, s, hs, hC⟩
  let K : ℕ → ℕ := fun n => n + s n
  obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (s := fun n => (K n + 2) ^ 2 + 2) (by dsimp only [K]; fun_prop)
  refine ⟨c * (14 * e + 9), fun n => s n * (70 * (K n + 1) * ((K n + 2) ^ 2 + 2) ^ 2),
    by dsimp only [K]; fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  let D : Circuit Boolean.signature n 1 :=
    (C.mapLines dedupRealLine).simulate realOpToDeMorgan
  have hcomp (op : WeightedThreshold.Op) :
      (realOpToDeMorgan op).Computes Boolean.interpretation
        (single (WeightedThreshold.interpretation op)) := fun x =>
    funext fun j => by
      rw [Subsingleton.elim j 0]
      exact ((realOpToInt op).eval_deMorganCircuit x).trans (realOpToInt_eval op x)
  have harity (k : Fin (C.mapLines dedupRealLine).size) :
      ((C.mapLines dedupRealLine).program.lines k).op.arity ≤ K n :=
    (arity_mapLines_dedupRealLine_le C.program k).trans (Nat.add_le_add_left hCs n)
  refine ⟨D, fun x => ?_, ?_, ?_⟩
  · have hsim := Circuit.eval_simulate (C.mapLines dedupRealLine) realOpToDeMorgan hcomp
    have hded := Circuit.eval_mapLines eval_dedupRealLine C
    exact (congrFun hsim x).trans ((congrFun hded x).trans (hCc x))
  · have hstep (k : Fin (C.mapLines dedupRealLine).size) :
        (realOpToDeMorgan ((C.mapLines dedupRealLine).program.lines k).op).depth ≤
          (14 * e + 9) * (Nat.log 2 n + 1) := by
      set op := ((C.mapLines dedupRealLine).program.lines k).op
      have ha : op.arity ≤ K n := harity k
      have hw : (realOpToInt op).width ≤ (op.arity + 2) ^ 2 := width_realOpToInt_le op
      have harity_eq : (realOpToInt op).arity = op.arity := rfl
      have h1 : Nat.clog 2 ((realOpToInt op).width + 2) ≤ e * (Nat.log 2 n + 1) :=
        (Nat.clog_mono_right 2 (Nat.add_le_add_right (hw.trans (by gcongr)) 2)).trans (he n)
      have h2 : Nat.clog 2 ((realOpToInt op).arity + 1) ≤ e * (Nat.log 2 n + 1) :=
        (Nat.clog_mono_right 2 (show (realOpToInt op).arity + 1 ≤ (K n + 2) ^ 2 + 2 by
          rw [harity_eq]; nlinarith)).trans (he n)
      have hd := (realOpToInt op).depth_deMorganCircuit_le
      change (realOpToInt op).deMorganCircuit.depth ≤ _
      nlinarith
    have hdepth := (Circuit.depth_simulate_le (C.mapLines dedupRealLine) realOpToDeMorgan).trans
      (((C.mapLines dedupRealLine).depthWith_le_mul_depth hstep).trans
        (Nat.mul_le_mul_left _ ((Circuit.depth_mapLines_le depth_dedupRealLine_le C).trans hCd)))
    exact hdepth.trans_eq (by ring)
  · dsimp only [D]
    rw [Circuit.size_simulate, Program.cost_eq_sum]
    have hle : ∑ k : Fin (C.mapLines dedupRealLine).size,
        (realOpToDeMorgan ((C.mapLines dedupRealLine).program.lines k).op).size ≤
        C.size * (70 * (K n + 1) * ((K n + 2) ^ 2 + 2) ^ 2) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq
        (by rw [card_univ, Fintype.card_fin, smul_eq_mul, Circuit.size_mapLines])
      set op := ((C.mapLines dedupRealLine).program.lines k).op
      have ha : op.arity ≤ K n := harity k
      have hw : (realOpToInt op).width ≤ (K n + 2) ^ 2 :=
        (width_realOpToInt_le op).trans (by gcongr)
      exact (realOpToInt op).size_deMorganCircuit_le.trans
        (by change 70 * (op.arity + 1) * ((realOpToInt op).width + 2) ^ 2 ≤ _; gcongr)
    exact hle.trans (Nat.mul_le_mul_right _ hCs)

/-- **`NC/poly = THR/poly`**: arbitrary real-weight linear threshold gates do not change
polylogarithmic depth. -/
theorem NCPoly_eq_iUnion_weightedThreshold :
    NCPoly = ⋃ i, PolylogDepth WeightedThreshold.interpretation i :=
  (Set.iUnion_mono fun i => ((NC_subset_AC i).trans (AC_subset_TC i)).trans
    ((PolylogDepth.mono (J := Threshold.interpretation) Threshold.ofMajority).trans
      (PolylogDepth.mono (J := WeightedThreshold.interpretation)
        WeightedThreshold.ofThreshold))).antisymm <|
    Set.iUnion_subset fun i =>
      (weightedThreshold_polylogDepth_subset_NC_succ i).trans (Set.subset_iUnion NC (i + 1))

/-! ### Prefix hardwiring over the De Morgan basis -/

/-- Hardwire the first `p.length` inputs of a De Morgan circuit `U` to `p` using
`wordConstCircuit` (`2` shared constant gates, depth `+ 1`). -/
private def hardwireDeMorgan {n : ℕ} (p : List Bool) (U : Circuit signature (p.length + n) 1) :
    Circuit signature n 1 :=
  U.comp ((wordConstCircuit n fun i : Fin p.length => p[i]).append (Circuit.wiring signature id))

private theorem eval_hardwireDeMorgan {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) (x : BitString n) :
    (hardwireDeMorgan p U).eval interpretation x =
      U.eval interpretation (BitString.ofList (p.length + n) (p ++ List.ofFn x)) := by
  rw [hardwireDeMorgan, Circuit.eval_comp, Circuit.eval_append, eval_wordConstCircuit,
    Circuit.eval_wiring, BitString.ofList_append rfl (List.length_ofFn), BitString.ofList_ofFn]
  congr 1
  exact congrArg (Fin.append · x) <| funext fun i => by simp [BitString.ofList]

private theorem size_hardwireDeMorgan {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) :
    (hardwireDeMorgan p U).size = U.size + 2 := by
  simp only [hardwireDeMorgan, Circuit.size_comp, Circuit.size_append, size_wordConstCircuit,
    Circuit.size_wiring, add_zero, Nat.add_comm]

private theorem depth_hardwireDeMorgan_le {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) :
    (hardwireDeMorgan p U).depth ≤ U.depth + 1 := by
  have := depth_wordConstCircuit_le n (fun i : Fin p.length => p[i])
  circuit_bound [hardwireDeMorgan]

private theorem hardwireDeMorgan_computes_eval {n : ℕ} (C : Circuit signature n 1)
    (U : Circuit signature ((evalPrefix C).length + n) 1)
    (hUc : U.Computes interpretation
      (single (circuitEvalLanguage.slice ((evalPrefix C).length + n)))) :
    (hardwireDeMorgan (evalPrefix C) U).Computes interpretation (C.eval interpretation) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0, eval_hardwireDeMorgan,
    congrFun (hUc (BitString.ofList _ (evalPrefix C ++ List.ofFn x))) 0]
  simp [single, Language.slice, BitString.ofFn_ofList, mem_circuitEvalLanguage_evalPrefix]

/-! ### Fixed-level collapse of `P/poly` and `NC/poly` -/

/-- If `circuitEvalLanguage ∈ NC k₀`, then every language in `P/poly` belongs to `NC k₀`, so both
`P/poly` and `NC/poly` collapse to the single level `NC k₀` (valid for every `k₀ : ℕ`, including
`k₀ = 0`). -/
theorem PPoly_eq_NC_of_circuitEvalLanguage_mem_NC {k₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ NC k₀) :
    PPoly = NC k₀ ∧ NCPoly = NC k₀ := by
  obtain ⟨cU, sU, hsU, hU⟩ := hEval
  obtain ⟨cE, dE, hsE⟩ := polynomiallyBounded_iff_le.1 hsU
  have hsub : PPoly ⊆ NC k₀ := by
    intro L hL
    obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
    let Nbound : ℕ → ℕ := fun n => n + 124 * (p n + 1) * (n + p n + 2)
    have hNpoly : PolynomiallyBounded Nbound := by
      dsimp only [Nbound]
      fun_prop
    obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log (s := fun n => Nbound n + 1)
      (by fun_prop)
    refine ⟨cU * (e + 1) ^ k₀ + 1, fun n => cE * (Nbound n + 1) ^ dE + 2, by fun_prop, fun n => ?_⟩
    obtain ⟨hCs, hCc⟩ := hCfam n
    set N := (evalPrefix (Cfam n)).length + n
    obtain ⟨U, hUc, hUd, hUs⟩ := hU N
    have hNle : N ≤ Nbound n := by
      have := length_evalPrefix_le_of_le le_rfl (Cfam n) hCs
      dsimp only [N, Nbound]
      omega
    refine ⟨hardwireDeMorgan (evalPrefix (Cfam n)) U,
      fun x => (hardwireDeMorgan_computes_eval (Cfam n) U hUc x).trans (hCc x), ?_, ?_⟩
    · have hlogN : Nat.log 2 N + 1 ≤ (e + 1) * (Nat.log 2 n + 1) := by
        have h1 : Nat.log 2 N ≤ Nat.clog 2 (Nbound n + 1) :=
          (Nat.log_mono_right hNle).trans
            ((Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 (Nat.le_succ _)))
        have h2 := h1.trans (he n)
        have h3 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
        nlinarith
      have hpow : (Nat.log 2 N + 1) ^ k₀ ≤ (e + 1) ^ k₀ * (Nat.log 2 n + 1) ^ k₀ := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left hlogN k₀
      have hbase : 1 ≤ (Nat.log 2 n + 1) ^ k₀ := Nat.one_le_pow k₀ _ (Nat.succ_pos _)
      calc (hardwireDeMorgan (evalPrefix (Cfam n)) U).depth
          ≤ U.depth + 1 := depth_hardwireDeMorgan_le _ _
        _ ≤ cU * (Nat.log 2 N + 1) ^ k₀ + 1 := Nat.add_le_add_right hUd 1
        _ ≤ cU * ((e + 1) ^ k₀ * (Nat.log 2 n + 1) ^ k₀) + (Nat.log 2 n + 1) ^ k₀ :=
            Nat.add_le_add (Nat.mul_le_mul_left cU hpow) hbase
        _ = (cU * (e + 1) ^ k₀ + 1) * (Nat.log 2 n + 1) ^ k₀ := by ring
    · rw [size_hardwireDeMorgan]
      exact Nat.add_le_add_right ((hUs.trans (hsE N)).trans
        (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) dE))) 2
  exact ⟨hsub.antisymm (NC_subset_PPoly k₀),
    (NCPoly_subset_PPoly.trans hsub).antisymm (NC_subset_NCPoly k₀)⟩

/-- If `P ⊆ NC/poly`, then there exists a fixed depth exponent `k₀` such that
`P/poly = NC k₀` and `NC/poly = NC k₀`. -/
theorem exists_PPoly_eq_NC_of_P_subset_NCPoly
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ NCPoly) :
    ∃ k₀ : ℕ, PPoly = NC k₀ ∧ NCPoly = NC k₀ := by
  obtain ⟨k₀, hk₀⟩ := mem_NCPoly_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  exact ⟨k₀, PPoly_eq_NC_of_circuitEvalLanguage_mem_NC hk₀⟩

/-- **`P ⊆ NC/poly ↔ P/poly = NC/poly`**: deterministic polynomial time lies in non-uniform `NC`
if and only if all of `P/poly` collapses to `NC/poly`. -/
theorem P_subset_NCPoly_iff_PPoly_eq_NCPoly :
    (∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ NCPoly) ↔ PPoly = NCPoly := by
  constructor
  · intro hP
    obtain ⟨k₀, hPP, hNC⟩ := exists_PPoly_eq_NC_of_P_subset_NCPoly hP
    exact hPP.trans hNC.symm
  · intro hEq L hL
    have hPP : L ∈ PPoly := mem_PPolyOn_encBits_iff.mp (P_subset_PPolyOn hL)
    rwa [← hEq]

/-! ### Uniform + fixed-level circuit collapses for `PSPACE`, `EXP`, and `NEXP` -/

/-- If `PSPACE ⊆ NC/poly`, then `P/poly` and `NC/poly` collapse to a single level `NC k₀`
(containing `PSPACE`) and `PSPACE enc = MA enc` for every encoding `enc`. -/
theorem PSPACE_collapse_of_PSPACE_subset_NCPoly
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ NCPoly) :
    (∃ k₀ : ℕ, PPoly = NC k₀ ∧ NCPoly = NC k₀ ∧
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ NC k₀) ∧
    ∀ {α : Type} (enc : α ↪ List Bool), PSPACE enc = MA enc := by
  obtain ⟨k₀, hPP, hNC⟩ := exists_PPoly_eq_NC_of_P_subset_NCPoly fun L hL =>
    h L (P_subset_PSPACE hL)
  refine ⟨⟨k₀, hPP, hNC, fun L hL => hNC ▸ h L hL⟩, fun enc =>
    EasyWitness.PSPACE_eq_MA_of_PSPACE_subset_PPoly (fun L hL => NCPoly_subset_PPoly (h L hL)) enc⟩

/-- If `EXP ⊆ NC/poly`, then `P/poly` and `NC/poly` collapse to a single level `NC k₀`
(containing `EXP`) and `EXP enc = MA enc` for every encoding `enc`. -/
theorem EXP_collapse_of_EXP_subset_NCPoly
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ NCPoly) :
    (∃ k₀ : ℕ, PPoly = NC k₀ ∧ NCPoly = NC k₀ ∧
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ NC k₀) ∧
    ∀ {α : Type} (enc : α ↪ List Bool), EXP enc = MA enc := by
  obtain ⟨k₀, hPP, hNC⟩ := exists_PPoly_eq_NC_of_P_subset_NCPoly fun L hL =>
    h L (PSPACE_subset_EXP (P_subset_PSPACE hL))
  refine ⟨⟨k₀, hPP, hNC, fun L hL => hNC ▸ h L hL⟩, fun enc =>
    EXP_eq_MA_of_EXP_subset_PPoly (fun L hL => NCPoly_subset_PPoly (h L hL)) enc⟩

/-- If `NEXP ⊆ NC/poly`, then `P/poly` and `NC/poly` collapse to a single level `NC k₀`
(containing `NEXP`) and `NEXP` collapses to `MA`, `EXP`, `Σ₂ᵖ`, `PH`, and `PSPACE` for every
encoding `enc` [ImpagliazzoKabanetsWigderson2002]. -/
theorem NEXP_collapse_of_NEXP_subset_NCPoly
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NCPoly) :
    (∃ k₀ : ℕ, PPoly = NC k₀ ∧ NCPoly = NC k₀ ∧
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k₀) ∧
    ∀ {α : Type} (enc : α ↪ List Bool),
      NEXP enc = MA enc ∧ NEXP enc = EXP enc ∧ NEXP enc = SigmaP 2 enc ∧
      NEXP enc = PH enc ∧ NEXP enc = PSPACE enc := by
  have hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly :=
    fun L hL => NCPoly_subset_PPoly (h L hL)
  obtain ⟨k₀, hPP, hNC⟩ := exists_PPoly_eq_NC_of_P_subset_NCPoly fun L hL =>
    h L (EXP_subset_NEXP (PSPACE_subset_EXP (P_subset_PSPACE hL)))
  refine ⟨⟨k₀, hPP, hNC, fun L hL => hNC ▸ h L hL⟩, fun enc => ?_⟩
  have hNE : NEXP enc = EXP enc := NEXP_eq_EXP_of_NEXP_subset_PPoly hPPoly enc
  have hNM : NEXP enc = MA enc := NEXP_eq_MA_of_NEXP_subset_PPoly hPPoly enc
  have hNS2 : NEXP enc = SigmaP 2 enc :=
    Set.Subset.antisymm (hNM.le.trans MA_subset_SigmaP_two) (SigmaP_subset_NEXP 2)
  have hNPH : NEXP enc = PH enc :=
    Set.Subset.antisymm (hNS2.le.trans (SigmaP_subset_PH 2))
      (PH_subset_PSPACE.trans (PSPACE_subset_EXP.trans EXP_subset_NEXP))
  have hNPS : NEXP enc = PSPACE enc :=
    Set.Subset.antisymm (hNPH.le.trans PH_subset_PSPACE)
      (PSPACE_subset_EXP.trans EXP_subset_NEXP)
  exact ⟨hNM, hNE, hNS2, hNPH, hNPS⟩

end Cslib.Circuits.Boolean
