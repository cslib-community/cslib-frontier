/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.Verifier
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic honest prover for the core GKR rounds

This module replaces the `noncomputable` core GKR honest prover with explicit, division-free
modular algorithms and a deterministic word-level prover (`Cslib.Interactive.GKR.coreProver` and
its `Prover.ofHistoryFun` form `Cslib.Interactive.GKR.coreHistoryProver`):

1. **Bottom-up layer evaluation** (`evalLayerTable`): computes the layer value table `W_m` modulo
   `max p 1` from `input` and a Boolean wiring recognizer `wiring : WiringQuery I → Bool` using
   binary-index folds (`IndexFold.run`) and streamed modular sums (`modSum`).
2. **Sumcheck round polynomial** (`sumcheckRoundCoeffs`): computes the 3 coefficients (degree
   `≤ 2`) of `Sumcheck.roundPoly (C.summand i W_i z) r` modulo `max p 1` without division,
   summing over the `2 ^ (width (i + 1) + 2 * width i)` Boolean wiring triples.
3. **Line-restriction polynomial** (`linePolyCoeffs`): computes the `width i + 1` coefficients of
   `restrictLine y w W_i` modulo `max p 1` without division by multiplying `width i` linear factors
   for each gate address in `{0, 1} ^ (width i)`.
4. **Core GKR prover and completeness** (`CoreState`, `coreStep`, `coreReply`, `coreProver`,
   `coreHistoryReply`, `coreHistoryProver`): achieves exact `acceptProb = 1` against
   `verifierWithLineCheck C (fun q => pure (check q)) inst` whenever `inst.modulus.Prime`,
   `minModulus (C inst.index) ≤ inst.modulus`, `inst.CorrectOutputFor C`, and `check` decides
   `LineEquation.Correct C`.

## Main definitions

* `Cslib.Interactive.GKR.LayeredCircuit.sizeBound`: uniform size parameter
  `max depth (max_{i ≤ depth} 2 ^ width i)`.
* `Cslib.Interactive.GKR.evalLayerTable`: bottom-up modular evaluation of layer `m`.
* `Cslib.Interactive.GKR.sumcheckRoundCoeffs`: 3-coefficient honest GKR sumcheck round polynomial.
* `Cslib.Interactive.GKR.linePolyCoeffs`: `(width i + 1)`-coefficient honest line-restriction
  polynomial.
* `Cslib.Interactive.GKR.CoreState`, `Cslib.Interactive.GKR.encCoreState`: encoded prover state.
* `Cslib.Interactive.GKR.coreStep`, `Cslib.Interactive.GKR.coreReply`,
  `Cslib.Interactive.GKR.coreProver`: explicit deterministic stateful core GKR honest prover.
* `Cslib.Interactive.GKR.coreStateOfHistory`, `Cslib.Interactive.GKR.coreHistoryReply`,
  `Cslib.Interactive.GKR.coreHistoryProver`: `Prover.ofHistoryFun` presentation.

## Main results

* `Cslib.Interactive.GKR.tableFn_evalLayerTable`: `evalLayerTable` computes `LayeredCircuit.value`.
* `Cslib.Interactive.GKR.ofNatCoeffList_sumcheckRoundCoeffs`: `sumcheckRoundCoeffs` computes the
  exact honest GKR sumcheck round polynomial.
* `Cslib.Interactive.GKR.ofNatCoeffList_linePolyCoeffs`: `linePolyCoeffs` computes `restrictLine`.
* `Cslib.Interactive.GKR.acceptProb_verifierWithLineCheck_coreProver`,
  `Cslib.Interactive.GKR.acceptProb_verifierWithLineCheck_coreHistoryProver`: exact completeness
  `acceptProb = 1` against `verifierWithLineCheck` with an exact line checker.
* `Cslib.Interactive.GKR.exists_computableInO_coreHistoryReply_of_paddedWiring`,
  `Cslib.Interactive.GKR.exists_polyTimeCoreProver_of_paddedWiring`: native multi-tape
  `ComputableInO` runtime certificate bounded by `poly(S, |encReplyInput|)` per message together
  with completeness `acceptProb = 1` under binary-layer / unary-index log-space wiring.
* `Cslib.Interactive.GKR.exists_computableInO_coreHistoryReply_of_isLogSpaceUniform`: native
  multi-tape `ComputableInO` runtime certificate bounded by `poly(sizeBound, |encReplyInput|)` for
  any `LayeredCircuit.IsLogSpaceUniform` circuit family.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], Theorem 1.1 and Section 3 (locator not re-verified
  against primary PDF)
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022], Section 4.6 (locator not
  re-verified against primary PDF)
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Complexity.CountingSimulation
  Cslib.GenericRAM Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Uniform circuit size bound -/

/-- Uniform size parameter `max C.depth (max_{i ≤ C.depth} 2 ^ C.width i)` (at least `1`). -/
@[expose] def LayeredCircuit.sizeBound (C : LayeredCircuit) : ℕ :=
  max C.depth (((List.range (C.depth + 1)).map fun i => 2 ^ C.width i).foldl max 1)

private theorem le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a x).trans (ih (max a x))

private theorem mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right a x).trans (le_foldl_max_init ys (max a x))
    · exact ih hx' (max a y)

private theorem foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max_le ha (hl x List.mem_cons_self)) fun y hy => hl y (List.mem_cons_of_mem x hy)

theorem LayeredCircuit.depth_le_sizeBound (C : LayeredCircuit) : C.depth ≤ C.sizeBound :=
  le_max_left _ _

theorem LayeredCircuit.two_pow_width_le_sizeBound (C : LayeredCircuit) {i : ℕ}
    (hi : i ≤ C.depth) : 2 ^ C.width i ≤ C.sizeBound := by
  have hmem : 2 ^ C.width i ∈ (List.range (C.depth + 1)).map fun j => 2 ^ C.width j :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  exact (mem_le_foldl_max hmem 1).trans (le_max_right _ _)

theorem LayeredCircuit.sizeBound_le (C : LayeredCircuit) {S : ℕ} (hd : C.depth ≤ S)
    (hw : ∀ i ≤ C.depth, 2 ^ C.width i ≤ S) : C.sizeBound ≤ S := by
  have h1 : 1 ≤ S := (Nat.one_le_two_pow).trans (hw 0 (Nat.zero_le _))
  refine max_le hd (foldl_max_le h1 ?_)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hw i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))

/-! ### Shared enumeration helpers -/

private theorem binaryWord_binaryValue_ofFn {k : ℕ} (a : Fin k → Bool) :
    binaryWord k (binaryValue (List.ofFn a)) = List.ofFn a :=
  binaryValue_injective_of_length_eq
    (by rw [length_binaryWord
        (by simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)),
      List.length_ofFn]) (binaryValue_binaryWord _ _)

private theorem aeval_C_comp {R : Type*} [CommRing R] {σ : Type*}
    (f : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.aeval (Polynomial.C ∘ f) P = Polynomial.C (MvPolynomial.eval f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem indexFold_snoc_eq_map {β : Type} (f : ℕ → β) (n : ℕ) :
    (IndexFold.run (fun p : ℕ × List β => p.2 ++ [f p.1]) n []).2 = (List.range n).map f := by
  simp only [IndexFold.run_accumulator, List.foldl_append_eq_append, ← List.flatMap_def,
    ← List.map_eq_flatMap, List.nil_append]

/-! ### Bottom-up layer value table evaluation -/

/-- Query parameters for evaluating a single gate of layer `layer + 1` from layer `layer`'s table
`prevTable` modulo `max modulus 1`. -/
private structure GateEvalQuery (I : Type) where
  index : I
  layer : ℕ
  kIn : ℕ
  modulus : ℕ
  prevTable : List ℕ
  outGate : List Bool

/-- Tuple encoding of `GateEvalQuery I`. -/
private enc_structure encGateEvalQuery (I : Type) (encI : I ↪ List Bool) : GateEvalQuery I where
  index : encI,
  layer : encNat,
  kIn : encUnary,
  modulus : encNat,
  prevTable : encNatList,
  outGate : encBits

/-- Contribution of in-neighbour index pair `t` to gate `q.outGate` modulo `max q.modulus 1`. -/
private def gatePairTerm {I : Type} (wiring : WiringQuery I → Bool)
    (q : GateEvalQuery I) (t : ℕ) : ℕ :=
  let n := 2 ^ q.kIn
  let m := max q.modulus 1
  let bIdx := t / n
  let cIdx := t % n
  let bBits := binaryWord q.kIn bIdx
  let cBits := binaryWord q.kIn cIdx
  let wb := q.prevTable.getD bIdx 0
  let wc := q.prevTable.getD cIdx 0
  let addVal :=
    if wiring ⟨q.index, .add, q.layer, q.outGate, bBits, cBits⟩ then (wb + wc) % m else 0
  let mulVal :=
    if wiring ⟨q.index, .mul, q.layer, q.outGate, bBits, cBits⟩ then (wb * wc) % m else 0
  (addVal + mulVal) % m

/-- Evaluate a single gate modulo `max q.modulus 1` by streaming over all in-neighbour pairs. -/
private def evalGateMod {I : Type} (wiring : WiringQuery I → Bool) (q : GateEvalQuery I) : ℕ :=
  modSum (fun u : GateEvalQuery I × ℕ => gatePairTerm wiring u.1 u.2)
    (fun q => max q.modulus 1) (fun q => 2 ^ q.kIn * 2 ^ q.kIn) q

private theorem evalGateMod_lt {I : Type} (wiring : WiringQuery I → Bool) (q : GateEvalQuery I) :
    evalGateMod wiring q < max q.modulus 1 := by
  rw [evalGateMod, modSum_eq_sum_mod]
  exact Nat.mod_lt _ (by omega)

private theorem natCast_evalGateMod {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) [NeZero p]
    (W : List ℕ) (a : Fin ((C ι).width (r + 1)) → Bool)
    (hw : ∀ g (b c : Fin ((C ι).width r) → Bool),
      wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    ((evalGateMod wiring ⟨ι, r, (C ι).width r, p, W, List.ofFn a⟩ : ℕ) : ZMod p) =
      (C ι).step r (tableFn p ((C ι).width r) W) a := by
  classical
  set kIn := (C ι).width r
  set n := 2 ^ kIn
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [evalGateMod, modSum_eq_sum_mod, hm, ZMod.natCast_mod, Nat.cast_sum]
  let term (bBits cBits : List Bool) : ZMod p :=
    (if wiring ⟨ι, .add, r, List.ofFn a, bBits, cBits⟩ then
        ((W.getD (binaryValue bBits) 0 : ℕ) : ZMod p) + (W.getD (binaryValue cBits) 0 : ℕ)
      else 0) +
    (if wiring ⟨ι, .mul, r, List.ofFn a, bBits, cBits⟩ then
        ((W.getD (binaryValue bBits) 0 : ℕ) : ZMod p) * (W.getD (binaryValue cBits) 0 : ℕ)
      else 0)
  have hcast (t : ℕ) :
      ((gatePairTerm wiring ⟨ι, r, kIn, p, W, List.ofFn a⟩ t : ℕ) : ZMod p) =
        term (binaryWord kIn (t / n)) (binaryWord kIn (t % n)) := by
    simp only [gatePairTerm, n, hm, term, ZMod.natCast_mod, Nat.cast_add, binaryValue_binaryWord]
    congr 1 <;> split_ifs <;> simp [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  rw [Finset.sum_congr rfl fun t _ => hcast t]
  have hpair :
      (∑ t ∈ Finset.range (n * n), term (binaryWord kIn (t / n)) (binaryWord kIn (t % n))) =
        ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, term (binaryWord kIn b) (binaryWord kIn c) := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact (finProdFinEquiv.symm.sum_comp (fun t : Fin n × Fin n =>
      term (binaryWord kIn t.1.val) (binaryWord kIn t.2.val))).trans (Fintype.sum_prod_type _)
  rw [hpair]
  rw [sum_binaryWord kIn (fun bBits => ∑ c ∈ Finset.range n, term bBits (binaryWord kIn c))]
  conv_lhs => arg 2; ext b; rw [sum_binaryWord kIn (fun cBits => term (List.ofFn b) cBits)]
  rw [Finset.sum_eq_single ((C ι).left r a)]
  · rw [Finset.sum_eq_single ((C ι).right r a)]
    · simp only [term, hw, LayeredCircuit.isWiring, tableFn, LayeredCircuit.step]
      cases (C ι).gate r a <;> simp
    · intro c _ hc
      simp [term, hw, LayeredCircuit.isWiring, hc.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [term, hw, LayeredCircuit.isWiring, hb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Layer-`0` value table of length `2 ^ k0`, reducing entries of `input` modulo `max p 1`. -/
private def initLayerTable (p k0 : ℕ) (input : List ℕ) : List ℕ :=
  (IndexFold.run (fun u : ℕ × List ℕ => u.2 ++ [input.getD u.1 0 % max p 1]) (2 ^ k0) []).2

/-- Advance one layer from `W` (layer `r`) to layer `r + 1` modulo `max p 1`. -/
private def stepLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (r p : ℕ) (W : List ℕ) : List ℕ :=
  let kIn := (C ι).width r
  let kOut := (C ι).width (r + 1)
  (IndexFold.run (fun u : ℕ × List ℕ =>
    u.2 ++ [evalGateMod wiring ⟨ι, r, kIn, p, W, binaryWord kOut u.1⟩]) (2 ^ kOut) []).2

/-- Evaluate layer `m` of `C ι` bottom-up from `input` modulo `max p 1` using `wiring`. -/
def evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) : List ℕ :=
  (IndexFold.run (fun u : ℕ × List ℕ => stepLayerTable C wiring ι u.1 p u.2)
    m (initLayerTable p ((C ι).width 0) input)).2

private theorem initLayerTable_eq_map (p k0 : ℕ) (input : List ℕ) :
    initLayerTable p k0 input = (List.range (2 ^ k0)).map fun idx => input.getD idx 0 % max p 1 :=
  indexFold_snoc_eq_map (fun idx => input.getD idx 0 % max p 1) (2 ^ k0)

private theorem stepLayerTable_eq_map {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) (W : List ℕ) :
    stepLayerTable C wiring ι r p W =
      (List.range (2 ^ (C ι).width (r + 1))).map fun aIdx =>
        evalGateMod wiring ⟨ι, r, (C ι).width r, p, W, binaryWord ((C ι).width (r + 1)) aIdx⟩ := by
  unfold stepLayerTable
  exact indexFold_snoc_eq_map
    (fun aIdx =>
      evalGateMod wiring ⟨ι, r, (C ι).width r, p, W, binaryWord ((C ι).width (r + 1)) aIdx⟩)
    (2 ^ (C ι).width (r + 1))

private theorem length_initLayerTable (p k0 : ℕ) (input : List ℕ) :
    (initLayerTable p k0 input).length = 2 ^ k0 := by
  simp [initLayerTable_eq_map]

private theorem mem_initLayerTable_lt (p k0 : ℕ) (input : List ℕ) {v : ℕ}
    (hv : v ∈ initLayerTable p k0 input) : v < max p 1 := by
  rw [initLayerTable_eq_map, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ (by omega)

private theorem tableFn_initLayerTable {p : ℕ} [NeZero p] (k0 : ℕ) (input : List ℕ) :
    tableFn p k0 (initLayerTable p k0 input) = tableFn p k0 input := by
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  funext a
  have hlt : binaryValue (List.ofFn a) < 2 ^ k0 := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  rw [tableFn, tableFn, initLayerTable_eq_map, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hlt]
  simp [hm, ZMod.natCast_mod]

private theorem length_stepLayerTable {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) (W : List ℕ) :
    (stepLayerTable C wiring ι r p W).length = 2 ^ (C ι).width (r + 1) := by
  simp [stepLayerTable_eq_map]

private theorem mem_stepLayerTable_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) (W : List ℕ) {v : ℕ}
    (hv : v ∈ stepLayerTable C wiring ι r p W) :
    v < max p 1 := by
  rw [stepLayerTable_eq_map, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact evalGateMod_lt wiring _

private theorem tableFn_stepLayerTable {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) [NeZero p] (W : List ℕ)
    (hw : ∀ g (a : Fin ((C ι).width (r + 1)) → Bool) (b c : Fin ((C ι).width r) → Bool),
      wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    tableFn p ((C ι).width (r + 1)) (stepLayerTable C wiring ι r p W) =
      (C ι).step r (tableFn p ((C ι).width r) W) := by
  funext a
  have hlt : binaryValue (List.ofFn a) < 2 ^ (C ι).width (r + 1) := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  rw [tableFn, stepLayerTable_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some, binaryWord_binaryValue_ofFn]
  exact natCast_evalGateMod C wiring ι r p W a (fun g b c => hw g a b c)

private theorem evalLayerTable_zero {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (p : ℕ) (input : List ℕ) :
    evalLayerTable C wiring ι p input 0 = initLayerTable p ((C ι).width 0) input := rfl

private theorem evalLayerTable_succ {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) :
    evalLayerTable C wiring ι p input (m + 1) =
      stepLayerTable C wiring ι m p (evalLayerTable C wiring ι p input m) := by
  simp only [evalLayerTable, IndexFold.run_succ, IndexFold.step, IndexFold.run_index]

theorem length_evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) :
    (evalLayerTable C wiring ι p input m).length = 2 ^ (C ι).width m := by
  cases m with
  | zero => exact length_initLayerTable p _ input
  | succ m => rw [evalLayerTable_succ]; exact length_stepLayerTable C wiring ι m p _

theorem mem_evalLayerTable_lt {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) {v : ℕ}
    (hv : v ∈ evalLayerTable C wiring ι p input m) : v < max p 1 := by
  cases m with
  | zero => exact mem_initLayerTable_lt p _ input hv
  | succ m => rw [evalLayerTable_succ] at hv; exact mem_stepLayerTable_lt C wiring ι m p _ hv

/-- Bottom-up modular table evaluation computes `LayeredCircuit.value` on
`tableFn p (width 0) input` for every layer `m ≤ (C ι).depth`. -/
theorem tableFn_evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) [NeZero p] (input : List ℕ)
    (hw : ∀ g r, r < (C ι).depth →
      ∀ (a : Fin ((C ι).width (r + 1)) → Bool) (b c : Fin ((C ι).width r) → Bool),
        wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    ∀ m, m ≤ (C ι).depth →
      tableFn p ((C ι).width m) (evalLayerTable C wiring ι p input m) =
        (C ι).value (tableFn p ((C ι).width 0) input) m
  | 0, _ => tableFn_initLayerTable _ input
  | m + 1, hm => by
    rw [evalLayerTable_succ, LayeredCircuit.value,
      tableFn_stepLayerTable C wiring ι m p _ (fun g => hw g m (by omega)),
      tableFn_evalLayerTable C wiring ι p input hw m (by omega)]

/-! ### Division-free honest GKR sumcheck round polynomial -/

/-- Query parameters for computing one coefficient (`coeffIdx ∈ {0, 1, 2}`) of a GKR sumcheck
round polynomial modulo `max modulus 1`. -/
private structure SumcheckRoundQuery (I : Type) where
  index : I
  layer : ℕ
  kIn : ℕ
  kOut : ℕ
  modulus : ℕ
  table : List ℕ
  point : List ℕ
  challenges : List ℕ
  coeffIdx : ℕ

/-- Tuple encoding of `SumcheckRoundQuery I`. -/
private enc_structure encSumcheckRoundQuery (I : Type) (encI : I ↪ List Bool) :
    SumcheckRoundQuery I where
  index : encI,
  layer : encNat,
  kIn : encUnary,
  kOut : encUnary,
  modulus : encNat,
  table : encNatList,
  point : encNatList,
  challenges : encNatList,
  coeffIdx : encUnary

/-- Coefficient `q.coeffIdx` (`0`, `1`, or `2`) of the contribution of wiring triple `t` to the
GKR sumcheck round polynomial at `(q.point, q.challenges)` modulo `max q.modulus 1`. -/
private def sumcheckTripleCoeff {I : Type} (wiring : WiringQuery I → Bool)
    (q : SumcheckRoundQuery I) (t : ℕ) : ℕ :=
  let n := 2 ^ q.kIn
  let m := max q.modulus 1
  let aIdx := t / n / n
  let uIdx := t / n % n
  let vIdx := t % n
  let aBits := binaryWord q.kOut aIdx
  let uBits := binaryWord q.kIn uIdx
  let vBits := binaryWord q.kIn vIdx
  let isAdd := wiring ⟨q.index, .add, q.layer, aBits, uBits, vBits⟩
  let isMul := wiring ⟨q.index, .mul, q.layer, aBits, uBits, vBits⟩
  if !(isAdd || isMul) then 0
  else
    let uvBits := uBits ++ vBits
    let j := q.challenges.length
    let zWeight := evalIndicatorMod q.modulus aBits q.point
    let chWeight := evalIndicatorMod q.modulus (uvBits.take j) q.challenges
    let weight := (zWeight * chWeight) % m
    let L0 :=
      if j < q.kIn then
        evalTableMLEMod q.modulus q.kIn q.table
          (q.challenges ++ 0 :: (uBits.drop (j + 1)).map Bool.toNat)
      else
        evalTableMLEMod q.modulus q.kIn q.table (q.challenges.take q.kIn)
    let L1 :=
      if j < q.kIn then
        subModNat q.modulus
          (evalTableMLEMod q.modulus q.kIn q.table
            (q.challenges ++ 1 :: (uBits.drop (j + 1)).map Bool.toNat)) L0
      else 0
    let R0 :=
      if j < q.kIn then
        q.table.getD vIdx 0 % m
      else
        let j' := j - q.kIn
        evalTableMLEMod q.modulus q.kIn q.table
          (q.challenges.drop q.kIn ++ 0 :: (vBits.drop (j' + 1)).map Bool.toNat)
    let R1 :=
      if j < q.kIn then 0
      else
        let j' := j - q.kIn
        subModNat q.modulus
          (evalTableMLEMod q.modulus q.kIn q.table
            (q.challenges.drop q.kIn ++ 1 :: (vBits.drop (j' + 1)).map Bool.toNat)) R0
    let add0 := if isAdd then (L0 + R0) % m else 0
    let add1 := if isAdd then (L1 + R1) % m else 0
    let mul0 := if isMul then (L0 * R0) % m else 0
    let mul1 := if isMul then (L0 * R1 + L1 * R0) % m else 0
    let A0 := (add0 + mul0) % m
    let A1 := (add1 + mul1) % m
    if uvBits.getD j false then
      match q.coeffIdx with
      | 0 => 0
      | 1 => (weight * A0) % m
      | _ => (weight * A1) % m
    else
      match q.coeffIdx with
      | 0 => (weight * A0) % m
      | 1 => (weight * subModNat q.modulus A1 A0) % m
      | _ => (weight * subModNat q.modulus 0 A1) % m

/-- Single coefficient `d ∈ {0, 1, 2}` of the honest GKR sumcheck round polynomial. -/
private def sumcheckRoundCoeff {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (i p : ℕ) (W z ch : List ℕ) (d : ℕ) : ℕ :=
  let kIn := (C ι).width i
  let kOut := (C ι).width (i + 1)
  modSum (fun u : SumcheckRoundQuery I × ℕ => sumcheckTripleCoeff wiring u.1 u.2)
    (fun q => max q.modulus 1) (fun q => 2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn)
    ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩

/-- Compute the 3 coefficients `[c₀, c₁, c₂]` (modulo `max p 1`) of the honest GKR sumcheck round
polynomial for layer `i`, table `W`, layer-`i + 1` point `z`, and challenges `ch`. -/
def sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (i p : ℕ) (W z ch : List ℕ) : List ℕ :=
  [0, 1, 2].map fun d => sumcheckRoundCoeff C wiring ι i p W z ch d

theorem length_sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) (W z ch : List ℕ) :
    (sumcheckRoundCoeffs C wiring ι i p W z ch).length = 3 := by
  simp [sumcheckRoundCoeffs]

theorem mem_sumcheckRoundCoeffs_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) (W z ch : List ℕ) {c : ℕ}
    (hc : c ∈ sumcheckRoundCoeffs C wiring ι i p W z ch) : c < max p 1 := by
  simp only [sumcheckRoundCoeffs, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨_, _, rfl⟩ := hc
  rw [sumcheckRoundCoeff, modSum_eq_sum_mod]
  exact Nat.mod_lt _ (by omega)

private theorem poly_eq_eval_zero_add_sub_mul_X {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.natDegree ≤ 1) :
    f = Polynomial.C (f.eval 0) + Polynomial.C (f.eval 1 - f.eval 0) * Polynomial.X := by
  ext d
  have hev0 : f.eval 0 = f.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero f).symm
  have hev1 : f.eval 1 = f.coeff 0 + f.coeff 1 := by
    rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < 2), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp
  cases d with
  | zero => simp [hev0]
  | succ d =>
    cases d with
    | zero => simp [hev0, hev1]
    | succ d =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        show d + 1 + 1 ≠ 0 by omega, show d + 1 + 1 ≠ 1 by omega, ↓reduceIte, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hf (by omega : 1 < d + 2))

private theorem natDegree_aeval_multilinearExtension_le_one {R : Type*} [CommRing R]
    {k : ℕ} (W : (Fin k → Bool) → R) (φ : Fin k → Polynomial R) (pos : Fin k)
    (hother : ∀ m, m ≠ pos → (φ m).natDegree = 0) (hpos : (φ pos).natDegree ≤ 1) :
    (MvPolynomial.aeval φ (multilinearExtension W)).natDegree ≤ 1 := by
  rw [multilinearExtension, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a _ => ?_)
  simp only [Function.comp_apply, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [indicatorPoly, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.sum_eq_single pos]
  · cases a pos with
    | true => simpa using hpos
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, MvPolynomial.aeval_X]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hpos)
  · intro m _ hm
    have h0 := hother m hm
    cases a m with
    | true => simpa using h0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, MvPolynomial.aeval_X]
      exact Nat.le_zero.mp ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) h0.le))
  · simp

private theorem aeval_indicatorAt_mul_eq_prod {R : Type*} [CommRing R] {kIn : ℕ}
    (φ : Fin (kIn + kIn) → Polynomial R) (u v : Fin kIn → Bool) :
    MvPolynomial.aeval φ
        (indicatorAt (R := R) (Fin.castAdd kIn) u * indicatorAt (R := R) (Fin.natAdd kIn) v) =
      ∏ l : Fin (kIn + kIn), if Fin.append u v l then φ l else 1 - φ l := by
  rw [map_mul, indicatorAt, indicatorAt, map_prod, map_prod, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun m _ => ?_
    simp only [Fin.append_left]
    cases u m <;> simp
  · refine Finset.prod_congr rfl fun m _ => ?_
    simp only [Fin.append_right]
    cases v m <;> simp

private theorem prod_litFactor_phi_match {R : Type*} [CommRing R] {kIn j : ℕ}
    (hj : j < kIn + kIn) (r : Fin j → R) (uv : Fin (kIn + kIn) → Bool) :
    let φ : Fin (kIn + kIn) → Polynomial R := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if uv ⟨j + 1 + (l.val - (j + 1)), by have := l.isLt; omega⟩ then 1 else 0)
    (∏ l : Fin (kIn + kIn), if uv l then φ l else 1 - φ l) =
      Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) *
        (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) := by
  intro φ
  have hsplit : (Finset.univ : Finset (Fin (kIn + kIn))) =
      Finset.univ.filter (fun l : Fin (kIn + kIn) => l.val < j) ∪
        ({⟨j, hj⟩} ∪ Finset.univ.filter (fun l : Fin (kIn + kIn) => j < l.val)) := by
    ext l; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff, Fin.ext_iff]; omega
  rw [hsplit, Finset.prod_union (by
      rw [Finset.disjoint_left]; intro l hl hr
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hl hr
      omega),
    Finset.prod_union (by
      rw [Finset.disjoint_left]; intro l hl hr
      simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hl hr
      omega),
    Finset.prod_singleton]
  have hgt : ∏ l ∈ Finset.univ.filter (fun l : Fin (kIn + kIn) => j < l.val),
      (if uv l then φ l else 1 - φ l) = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    have hlj : j < l.val := (Finset.mem_filter.mp hl).2
    have hidx : (⟨j + 1 + (l.val - (j + 1)), by have := l.isLt; omega⟩ : Fin (kIn + kIn)) = l :=
      Fin.ext (by simp; omega)
    simp only [φ, show ¬ l.val < j by omega, ↓reduceDIte, show ¬ l.val = j by omega, hidx]
    cases uv l <;> simp
  have hlt : ∏ l ∈ Finset.univ.filter (fun l : Fin (kIn + kIn) => l.val < j),
      (if uv l then φ l else 1 - φ l) =
      Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) := by
    rw [map_prod]
    refine Finset.prod_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun l₁ _ l₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun m _ => ⟨⟨m.val, by omega⟩, by simp [m.isLt], rfl⟩)
      (fun l hl => ?_)
    have hlj : l.val < j := (Finset.mem_filter.mp hl).2
    simp only [φ, hlj, ↓reduceDIte, WireLit.litFactor]
    cases uv l <;> simp
  have heq : (if uv ⟨j, hj⟩ then φ ⟨j, hj⟩ else 1 - φ ⟨j, hj⟩) =
      (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) := by
    simp [φ]
  rw [hgt, mul_one, hlt, heq]

private theorem aeval_indicatorAt_mul_phi {R : Type*} [CommRing R] {kIn j : ℕ}
    (hj : j < kIn + kIn) (r : Fin j → R) (u v : Fin kIn → Bool)
    (b : Fin (kIn + kIn - (j + 1)) → Bool) :
    let uv : Fin (kIn + kIn) → Bool := Fin.append u v
    let φ : Fin (kIn + kIn) → Polynomial R := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
    MvPolynomial.aeval φ
        (indicatorAt (R := R) (Fin.castAdd kIn) u * indicatorAt (R := R) (Fin.natAdd kIn) v) =
      if b = fun m => uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ then
        Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) *
          (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X)
      else 0 := by
  intro uv φ
  rw [aeval_indicatorAt_mul_eq_prod]
  by_cases hb : b = fun m => uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩
  · subst hb
    simpa only [↓reduceIte, φ] using prod_litFactor_phi_match hj r uv
  · simp only [hb, ↓reduceIte]
    have hex : ∃ m : Fin (kIn + kIn - (j + 1)),
        b m ≠ uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ := by
      by_contra hall
      push Not at hall
      exact hb (funext hall)
    obtain ⟨m, hm⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j + 1 + m.val, by have := m.isLt; omega⟩) ?_
    have hsub : (⟨j + 1 + m.val - (j + 1), by have := m.isLt; omega⟩ :
        Fin (kIn + kIn - (j + 1))) = m := Fin.ext (by simp)
    simp only [φ, show ¬ j + 1 + m.val < j by omega, ↓reduceDIte,
      show ¬ j + 1 + m.val = j by omega, hsub]
    cases hb' : b m <;> cases huv : uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ <;>
      simp_all [uv]

private theorem evalIndicatorMod_take_append {p kIn j : ℕ} [NeZero p] (hj : j < kIn + kIn)
    (u v : Fin kIn → Bool) (ch : List ℕ) :
    ((evalIndicatorMod p ((List.ofFn u ++ List.ofFn v).take j) ch : ℕ) : ZMod p) =
      ∏ l : Fin j, WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p j ch l) := by
  let pref : Fin j → Bool := fun l => Fin.append u v ⟨l.val, by omega⟩
  have htake : (List.ofFn u ++ List.ofFn v).take j = List.ofFn pref := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_append, List.length_ofFn, Nat.min_eq_left hj.le]
    · intro idx h1 h2
      have hidx : idx < j := by simpa only [List.length_ofFn] using h2
      rw [List.getElem_take, List.getElem_ofFn]
      by_cases hlt : idx < kIn
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
        simpa [pref] using (Fin.append_left u v ⟨idx, hlt⟩).symm
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        have h' : (⟨idx, by omega⟩ : Fin (kIn + kIn)) = Fin.natAdd kIn ⟨idx - kIn, by omega⟩ :=
          Fin.ext (by simp; omega)
        dsimp only [pref]
        rw [h', Fin.append_right]
        congr 1
        exact Fin.ext (by simp)
  rw [htake, natCast_evalIndicatorMod, eval_indicatorPoly_apply]
  rfl

private theorem vecOfList_ptL {p kIn j : ℕ}
    (u : Fin kIn → Bool) (ch : List ℕ) (hch : ch.length = j) (t : ℕ) :
    vecOfList p kIn (ch ++ t :: ((List.ofFn u).drop (j + 1)).map Bool.toNat) =
      fun m : Fin kIn =>
        if h : m.val < j then vecOfList p j ch ⟨m.val, h⟩
        else if m.val = j then (t : ZMod p)
        else if u m then 1 else 0 := by
  funext m
  simp only [vecOfList, List.getD_eq_getElem?_getD]
  by_cases h1 : m.val < j
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem?_append_left (by omega)]
  · by_cases h2 : m.val = j
    · simp only [h2, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hch, Nat.sub_self, List.getElem?_cons_zero]
      simp
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hch,
        show m.val - j = (m.val - (j + 1)) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_map, List.getElem?_drop,
        show j + 1 + (m.val - (j + 1)) = m.val by omega, List.getElem?_ofFn]
      simp only [m.isLt, ↓reduceDIte, Option.map_some, Option.getD_some]
      cases u m <;> simp

private theorem vecOfList_ptR {p kIn j : ℕ} (hj1 : kIn ≤ j)
    (v : Fin kIn → Bool) (ch : List ℕ) (hch : ch.length = j) (t : ℕ) :
    vecOfList p kIn (ch.drop kIn ++ t :: ((List.ofFn v).drop (j - kIn + 1)).map Bool.toNat) =
      fun m : Fin kIn =>
        if h : kIn + m.val < j then vecOfList p j ch ⟨kIn + m.val, h⟩
        else if kIn + m.val = j then (t : ZMod p)
        else if v m then 1 else 0 := by
  funext m
  simp only [vecOfList, List.getD_eq_getElem?_getD]
  have hdropLen : (ch.drop kIn).length = j - kIn := by simp [hch]
  by_cases h1 : kIn + m.val < j
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem?_append_left (by omega), List.getElem?_drop]
  · by_cases h2 : kIn + m.val = j
    · simp only [h2, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hdropLen, show m.val - (j - kIn) = 0 by omega,
        List.getElem?_cons_zero]
      simp
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hdropLen,
        show m.val - (j - kIn) = (m.val - (j - kIn + 1)) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_map, List.getElem?_drop,
        show j - kIn + 1 + (m.val - (j - kIn + 1)) = m.val by omega, List.getElem?_ofFn]
      simp only [m.isLt, ↓reduceDIte, Option.map_some, Option.getD_some]
      cases v m <;> simp

private theorem eval_aeval_valuePoly_lt {p kIn j : ℕ} [Fact p.Prime] (hlt : j < kIn)
    (W ch : List ℕ) (hch : ch.length = j) (u v : Fin kIn → Bool) :
    let b : Fin (kIn + kIn - (j + 1)) → Bool :=
      fun m => Fin.append u v ⟨j + 1 + m.val, by have := m.isLt; omega⟩
    let φ : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < j then Polynomial.C (vecOfList p j ch ⟨l.val, h⟩)
      else if _h' : l.val = j then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
    let Wf := tableFn p kIn W
    let L0 := evalTableMLEMod p kIn W (ch ++ 0 :: ((List.ofFn u).drop (j + 1)).map Bool.toNat)
    let L1 := subModNat p
      (evalTableMLEMod p kIn W (ch ++ 1 :: ((List.ofFn u).drop (j + 1)).map Bool.toNat)) L0
    let R0 := W.getD (binaryValue (List.ofFn v)) 0 % max p 1
    MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) =
      Polynomial.C (L0 : ZMod p) + Polynomial.C (L1 : ZMod p) * Polynomial.X ∧
    MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf) =
      Polynomial.C (R0 : ZMod p) := by
  intro b φ Wf L0 L1 R0
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  have hvp {e : Fin kIn → Fin (kIn + kIn)} :
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly e Wf) =
        MvPolynomial.aeval (φ ∘ e) (multilinearExtension Wf) := by
    simp [LayeredCircuit.valuePoly, multilinearExtension, indicatorAt, indicatorPoly,
      map_sum, map_mul, map_prod, apply_ite]
  constructor
  · rw [hvp]
    have hdeg := natDegree_aeval_multilinearExtension_le_one Wf (φ ∘ Fin.castAdd kIn) ⟨j, hlt⟩
      (fun l hl => by
        have hne : l.val ≠ j := fun h => hl (Fin.ext h)
        simp only [Function.comp_apply, φ, Fin.val_castAdd, hne, ↓reduceDIte]
        split_ifs <;> exact Polynomial.natDegree_C _)
      (by simp [φ])
    rw [poly_eq_eval_zero_add_sub_mul_X hdeg]
    have hev (t : ℕ) :
        (MvPolynomial.aeval (φ ∘ Fin.castAdd kIn) (multilinearExtension Wf)).eval (t : ZMod p) =
          (evalTableMLEMod p kIn W
            (ch ++ t :: ((List.ofFn u).drop (j + 1)).map Bool.toNat) : ZMod p) := by
      rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval,
        natCast_evalTableMLEMod, vecOfList_ptL u ch hch t]
      refine congrArg (MvPolynomial.eval · (multilinearExtension Wf)) (funext fun l => ?_)
      simp only [Function.comp_apply, φ, Fin.val_castAdd, Polynomial.coe_aeval_eq_eval]
      by_cases h1 : l.val < j
      · simp [h1]
      · by_cases h2 : l.val = j
        · simp [h2]
        · have hidx : (⟨j + 1 + (l.val - (j + 1)), by have := l.isLt; omega⟩ : Fin (kIn + kIn)) =
              Fin.castAdd kIn l := Fin.ext (by simp; omega)
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, b, hidx, Fin.append_left, Polynomial.eval_C]
    have h0 := hev 0; have h1 := hev 1
    simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
    simp only [L0, L1, h0, h1, natCast_subModNat]
  · rw [hvp]
    have hφR : φ ∘ Fin.natAdd kIn = Polynomial.C ∘ (bitPoint v : Fin kIn → ZMod p) := by
      funext l
      have hidx : (⟨j + 1 + (kIn + l.val - (j + 1)), by have := l.isLt; omega⟩ :
          Fin (kIn + kIn)) = Fin.natAdd kIn l := Fin.ext (by simp; omega)
      simp only [Function.comp_apply, φ, Fin.val_natAdd, show ¬ kIn + l.val < j by omega,
        ↓reduceDIte, show ¬ kIn + l.val = j by omega, b, hidx, Fin.append_right,
        bitPoint, bitVal]
    rw [hφR, aeval_C_comp, eval_multilinearExtension]
    simp [Wf, tableFn, R0, hm, ZMod.natCast_mod]

private theorem eval_aeval_valuePoly_ge {p kIn j : ℕ} [Fact p.Prime] (hge : kIn ≤ j)
    (hj : j < kIn + kIn) (W ch : List ℕ) (hch : ch.length = j) (u v : Fin kIn → Bool) :
    let b : Fin (kIn + kIn - (j + 1)) → Bool :=
      fun m => Fin.append u v ⟨j + 1 + m.val, by have := m.isLt; omega⟩
    let φ : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < j then Polynomial.C (vecOfList p j ch ⟨l.val, h⟩)
      else if _h' : l.val = j then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
    let Wf := tableFn p kIn W
    let L0 := evalTableMLEMod p kIn W (ch.take kIn)
    let R0 := evalTableMLEMod p kIn W
      (ch.drop kIn ++ 0 :: ((List.ofFn v).drop (j - kIn + 1)).map Bool.toNat)
    let R1 := subModNat p (evalTableMLEMod p kIn W
      (ch.drop kIn ++ 1 :: ((List.ofFn v).drop (j - kIn + 1)).map Bool.toNat)) R0
    MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) =
      Polynomial.C (L0 : ZMod p) ∧
    MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf) =
      Polynomial.C (R0 : ZMod p) + Polynomial.C (R1 : ZMod p) * Polynomial.X := by
  intro b φ Wf L0 R0 R1
  have hvp {e : Fin kIn → Fin (kIn + kIn)} :
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly e Wf) =
        MvPolynomial.aeval (φ ∘ e) (multilinearExtension Wf) := by
    simp [LayeredCircuit.valuePoly, multilinearExtension, indicatorAt, indicatorPoly,
      map_sum, map_mul, map_prod, apply_ite]
  constructor
  · rw [hvp]
    have hφL : φ ∘ Fin.castAdd kIn = Polynomial.C ∘ vecOfList p kIn (ch.take kIn) := by
      funext l
      simp [φ, vecOfList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt l.isLt,
        show l.val < j by omega]
    rw [hφL, aeval_C_comp, ← natCast_evalTableMLEMod]
  · rw [hvp]
    have hdeg := natDegree_aeval_multilinearExtension_le_one Wf (φ ∘ Fin.natAdd kIn)
      ⟨j - kIn, by omega⟩
      (fun l hl => by
        have hne : kIn + l.val ≠ j := fun h => hl (Fin.ext (by simp; omega))
        simp only [Function.comp_apply, φ, Fin.val_natAdd, hne, ↓reduceDIte]
        split_ifs <;> exact Polynomial.natDegree_C _)
      (by
        simp only [Function.comp_apply, φ, Fin.val_natAdd, show kIn + (j - kIn) = j by omega,
          lt_self_iff_false, ↓reduceDIte, Polynomial.natDegree_X_le])
    rw [poly_eq_eval_zero_add_sub_mul_X hdeg]
    have hev (t : ℕ) :
        (MvPolynomial.aeval (φ ∘ Fin.natAdd kIn) (multilinearExtension Wf)).eval (t : ZMod p) =
          (evalTableMLEMod p kIn W
            (ch.drop kIn ++ t :: ((List.ofFn v).drop (j - kIn + 1)).map Bool.toNat) : ZMod p) := by
      rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval,
        natCast_evalTableMLEMod, vecOfList_ptR hge v ch hch t]
      refine congrArg (MvPolynomial.eval · (multilinearExtension Wf)) (funext fun l => ?_)
      simp only [Function.comp_apply, φ, Fin.val_natAdd, Polynomial.coe_aeval_eq_eval]
      by_cases h1 : kIn + l.val < j
      · simp [h1]
      · by_cases h2 : kIn + l.val = j
        · simp [h2]
        · have hidx : (⟨j + 1 + (kIn + l.val - (j + 1)), by have := l.isLt; omega⟩ :
              Fin (kIn + kIn)) = Fin.natAdd kIn l := Fin.ext (by simp; omega)
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, b, hidx, Fin.append_right, Polynomial.eval_C]
    have h0 := hev 0; have h1 := hev 1
    simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
    simp only [R0, R1, h0, h1, natCast_subModNat]

private theorem ofNatCoeffList_three {p : ℕ} (a b c : ℕ) :
    Polynomial.ofNatCoeffList p [a, b, c] =
      Polynomial.C (a : ZMod p) + Polynomial.C (b : ZMod p) * Polynomial.X +
        Polynomial.C (c : ZMod p) * Polynomial.X ^ 2 := by
  simp only [Polynomial.ofNatCoeffList, List.map_cons, List.map_nil, Polynomial.ofCoeffList_cons,
    Polynomial.ofCoeffList_nil, mul_zero, add_zero]
  ring

private theorem getD_append_ofFn_eq {kIn j : ℕ} (hj : j < kIn + kIn)
    (u v : Fin kIn → Bool) :
    (List.ofFn u ++ List.ofFn v).getD j false = Fin.append u v ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : j < kIn
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_ofFn]
    simpa [hlt] using (Fin.append_left u v ⟨j, hlt⟩).symm
  · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn, List.getElem?_ofFn]
    have h' : (⟨j, hj⟩ : Fin (kIn + kIn)) = Fin.natAdd kIn ⟨j - kIn, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h', Fin.append_right]
    simp [show j - kIn < kIn by omega]

private theorem triple_div_mod {kOut kIn : ℕ} (a : Fin kOut → Bool) (u v : Fin kIn → Bool) :
    let n := 2 ^ kIn
    let t := (binaryValue (List.ofFn a) * n + binaryValue (List.ofFn u)) * n +
      binaryValue (List.ofFn v)
    t / n / n = binaryValue (List.ofFn a) ∧
    t / n % n = binaryValue (List.ofFn u) ∧
    t % n = binaryValue (List.ofFn v) := by
  intro n t
  have hn : 0 < n := Nat.two_pow_pos kIn
  have hu : binaryValue (List.ofFn u) < n := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)
  have hv : binaryValue (List.ofFn v) < n := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn v)
  have h1 : t / n = binaryValue (List.ofFn a) * n + binaryValue (List.ofFn u) := by
    rw [show t = binaryValue (List.ofFn v) +
        (binaryValue (List.ofFn a) * n + binaryValue (List.ofFn u)) * n by omega,
      Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, zero_add]
  have h2 : t % n = binaryValue (List.ofFn v) := by
    rw [show t = binaryValue (List.ofFn v) +
        (binaryValue (List.ofFn a) * n + binaryValue (List.ofFn u)) * n by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  refine ⟨?_, ?_, h2⟩
  · rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hu, zero_add]
  · rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

private theorem aeval_valuePoly_linear {p kIn : ℕ} [Fact p.Prime] (W ch : List ℕ)
    (hj : ch.length < kIn + kIn) (u v : Fin kIn → Bool) :
    let b : Fin (kIn + kIn - (ch.length + 1)) → Bool :=
      fun m => Fin.append u v ⟨ch.length + 1 + m.val, by have := m.isLt; omega⟩
    let φ : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨l.val, h⟩)
      else if h' : l.val = ch.length then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (ch.length + 1), by have := l.isLt; omega⟩ then 1 else 0)
    let L0 : ℕ := if ch.length < kIn then
      evalTableMLEMod p kIn W (ch ++ 0 :: ((List.ofFn u).drop (ch.length + 1)).map Bool.toNat)
      else evalTableMLEMod p kIn W (ch.take kIn)
    let L1 : ℕ := if ch.length < kIn then subModNat p
      (evalTableMLEMod p kIn W (ch ++ 1 :: ((List.ofFn u).drop (ch.length + 1)).map Bool.toNat))
      L0 else 0
    let R0 : ℕ := if ch.length < kIn then W.getD (binaryValue (List.ofFn v)) 0 % p
      else evalTableMLEMod p kIn W
        (ch.drop kIn ++ 0 :: ((List.ofFn v).drop (ch.length - kIn + 1)).map Bool.toNat)
    let R1 : ℕ := if ch.length < kIn then 0 else subModNat p (evalTableMLEMod p kIn W
      (ch.drop kIn ++ 1 :: ((List.ofFn v).drop (ch.length - kIn + 1)).map Bool.toNat)) R0
    MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) (tableFn p kIn W)) =
        Polynomial.C (L0 : ZMod p) + Polynomial.C (L1 : ZMod p) * Polynomial.X ∧
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) (tableFn p kIn W)) =
        Polynomial.C (R0 : ZMod p) + Polynomial.C (R1 : ZMod p) * Polynomial.X ∧
      (L1 : ZMod p) * (R1 : ZMod p) = 0 := by
  intro b φ L0 L1 R0 R1
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  by_cases hlt : ch.length < kIn
  · obtain ⟨hL, hR⟩ := eval_aeval_valuePoly_lt (p := p) hlt W ch rfl u v
    refine ⟨?_, ?_, ?_⟩
    · simpa only [L0, L1, hlt, ↓reduceIte] using hL
    · simpa only [R0, R1, hlt, ↓reduceIte, hm, Nat.cast_zero, map_zero, zero_mul, add_zero] using hR
    · simp [R1, hlt]
  · obtain ⟨hL, hR⟩ := eval_aeval_valuePoly_ge (p := p) (by omega) hj W ch rfl u v
    refine ⟨?_, ?_, ?_⟩
    · simpa only [L0, L1, hlt, ↓reduceIte, Nat.cast_zero, map_zero, zero_mul, add_zero] using hL
    · simpa only [R0, R1, hlt, ↓reduceIte] using hR
    · simp [L1, hlt]

private theorem linear_mul_linear_of_mul_eq_zero {R : Type*} [CommRing R] {a₀ a₁ b₀ b₁ : R}
    (h0 : a₁ * b₁ = 0) :
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
      (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X := by
  have hX2 : (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) = 0 := by
    rw [show (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 by rw [map_mul]; ring, h0, map_zero, zero_mul]
  calc _ = Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X +
        (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) := by
          simp only [map_add, map_mul]; ring
    _ = _ := by rw [hX2, add_zero]

private theorem sumcheckTripleCoeff_poly {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) [Fact p.Prime]
    (W z ch : List ℕ) (hj : ch.length < (C ι).width i + (C ι).width i)
    (a : Fin ((C ι).width (i + 1)) → Bool) (u v : Fin ((C ι).width i) → Bool)
    (hw : ∀ g, wiring ⟨ι, g, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ =
      (C ι).isWiring g i a u v) :
    let kIn := (C ι).width i
    let kOut := (C ι).width (i + 1)
    let q d : SumcheckRoundQuery I := ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩
    let n := 2 ^ kIn
    let t := (binaryValue (List.ofFn a) * n + binaryValue (List.ofFn u)) * n +
      binaryValue (List.ofFn v)
    let b : Fin (kIn + kIn - (ch.length + 1)) → Bool :=
      fun m => Fin.append u v ⟨ch.length + 1 + m.val, by have := m.isLt; omega⟩
    let φ : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨l.val, h⟩)
      else if h' : l.val = ch.length then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (ch.length + 1), by have := l.isLt; omega⟩ then 1 else 0)
    let Wf := tableFn p kIn W
    let zf := vecOfList p kOut z
    Polynomial.ofNatCoeffList p
        ([0, 1, 2].map fun d => sumcheckTripleCoeff wiring (q d) t) =
      Polynomial.C (MvPolynomial.eval zf (indicatorPoly a)) *
        Polynomial.C (∏ l : Fin ch.length,
          WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p ch.length ch l)) *
        (if Fin.append u v ⟨ch.length, hj⟩ then Polynomial.X else 1 - Polynomial.X) *
        ((if (C ι).isWiring .add i a u v then
            MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) +
              MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf)
          else 0) +
         (if (C ι).isWiring .mul i a u v then
            MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) *
              MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf)
          else 0)) := by
  intro kIn kOut q n t b φ Wf zf
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  obtain ⟨ht1, ht2, ht3⟩ := triple_div_mod a u v
  have haW : binaryWord kOut (t / n / n) = List.ofFn a := by
    rw [ht1]; exact binaryWord_binaryValue_ofFn a
  have huW : binaryWord kIn (t / n % n) = List.ofFn u := by
    rw [ht2]; exact binaryWord_binaryValue_ofFn u
  have hvW : binaryWord kIn (t % n) = List.ofFn v := by
    rw [ht3]; exact binaryWord_binaryValue_ofFn v
  have hbit : (List.ofFn u ++ List.ofFn v).getD ch.length false = Fin.append u v ⟨ch.length, hj⟩ :=
    getD_append_ofFn_eq hj u v
  have hadd : wiring ⟨ι, .add, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ =
      (C ι).isWiring .add i a u v := hw .add
  have hmul : wiring ⟨ι, .mul, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ =
      (C ι).isWiring .mul i a u v := hw .mul
  simp only [List.map_cons, List.map_nil, ofNatCoeffList_three]
  by_cases hact : ((C ι).isWiring .add i a u v || (C ι).isWiring .mul i a u v) = false
  · have h1 : (C ι).isWiring .add i a u v = false := by
      cases h : (C ι).isWiring .add i a u v <;> simp_all
    have h2 : (C ι).isWiring .mul i a u v = false := by
      cases h : (C ι).isWiring .mul i a u v <;> simp_all
    simp [sumcheckTripleCoeff, q, n, haW, huW, hvW, hadd, hmul, h1, h2]
  · have hact' : ((C ι).isWiring .add i a u v || (C ι).isWiring .mul i a u v) = true :=
      Bool.eq_true_of_not_eq_false hact
    obtain ⟨hL, hR, hLR0⟩ := aeval_valuePoly_linear (p := p) W ch hj u v
    rw [hL, hR, linear_mul_linear_of_mul_eq_zero hLR0]
    have haW' : binaryWord kOut (t / 2 ^ kIn / 2 ^ kIn) = List.ofFn a := haW
    have huW' : binaryWord kIn (t / 2 ^ kIn % 2 ^ kIn) = List.ofFn u := huW
    have hvW' : binaryWord kIn (t % 2 ^ kIn) = List.ofFn v := hvW
    have ht3' : t % 2 ^ kIn = binaryValue (List.ofFn v) := ht3
    dsimp only [sumcheckTripleCoeff, q]
    rw [haW', huW', hvW', ht3', hadd, hmul, hact', hm, hbit]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← natCast_evalIndicatorMod a z, ← evalIndicatorMod_take_append hj u v ch]
    cases hA : (C ι).isWiring .add i a u v <;> cases hM : (C ι).isWiring .mul i a u v
    · simp [hA, hM] at hact'
    all_goals
      cases (Fin.append u v ⟨ch.length, hj⟩) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add,
          Nat.cast_mul, Nat.cast_zero, natCast_subModNat, map_mul, map_add, map_sub, map_zero,
          add_zero, zero_add] <;> ring

private theorem wiringPoly_eq_sum_triples {I : Type} (C : I → LayeredCircuit) (ι : I)
    (g : Gate) (i p : ℕ) [Fact p.Prime] (z : Fin ((C ι).width (i + 1)) → ZMod p) :
    let kIn := (C ι).width i
    (C ι).wiringPoly g i z =
      ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
        if (C ι).isWiring g i a u v then
          MvPolynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
            (indicatorAt (Fin.castAdd kIn) u * indicatorAt (Fin.natAdd kIn) v)
        else 0 := by
  intro kIn
  rw [LayeredCircuit.wiringPoly]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single ((C ι).left i a)]
  · rw [Finset.sum_eq_single ((C ι).right i a)]
    · by_cases hg : (C ι).gate i a = g <;> simp [kIn, LayeredCircuit.isWiring, hg]
    · intro v _ hv; simp [LayeredCircuit.isWiring, hv.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [LayeredCircuit.isWiring, hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem roundPoly_summand_eq_sum_triples {I : Type} (C : I → LayeredCircuit) (ι : I)
    (i p : ℕ) [Fact p.Prime] (W : (Fin ((C ι).width i) → Bool) → ZMod p)
    (z : Fin ((C ι).width (i + 1)) → ZMod p) {j : ℕ} (hj : j < (C ι).width i + (C ι).width i)
    (r : Fin j → ZMod p) :
    let kIn := (C ι).width i
    let b (u v : Fin kIn → Bool) : Fin (kIn + kIn - (j + 1)) → Bool :=
      fun m => Fin.append u v ⟨j + 1 + m.val, by have := m.isLt; omega⟩
    let φ (u v : Fin kIn → Bool) : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if b u v ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
    Sumcheck.roundPoly ((C ι).summand i W z) r =
      ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
        Polynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
          Polynomial.C (∏ l : Fin j,
            WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (r l)) *
          (if Fin.append u v ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) *
          ((if (C ι).isWiring .add i a u v then
              MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) +
                MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
            else 0) +
           (if (C ι).isWiring .mul i a u v then
              MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) *
                MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
            else 0)) := by
  classical
  intro kIn b φ
  let φb (b' : Fin (kIn + kIn - (j + 1)) → Bool) : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
    if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
    else if h' : l.val = j then Polynomial.X
    else Polynomial.C (if b' ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
  have hterm (b' : Fin (kIn + kIn - (j + 1)) → Bool) :
      MvPolynomial.aeval (φb b') ((C ι).summand i W z) =
        ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
          Polynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
            MvPolynomial.aeval (φb b')
              (indicatorAt (R := ZMod p) (Fin.castAdd kIn) u *
                indicatorAt (R := ZMod p) (Fin.natAdd kIn) v) *
            ((if (C ι).isWiring .add i a u v then
                MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) +
                  MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
              else 0) +
             (if (C ι).isWiring .mul i a u v then
                MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) *
                  MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
              else 0)) := by
    simp only [LayeredCircuit.summand, wiringPoly_eq_sum_triples, map_add, map_mul, map_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    cases (C ι).isWiring .add i a u v <;> cases (C ι).isWiring .mul i a u v <;>
      simp [kIn, Polynomial.algebraMap_eq]
    ring
  rw [Sumcheck.roundPoly]
  have hEq : (fun b' => MvPolynomial.aeval (fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if b' ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0))
      ((C ι).summand i W z)) = fun b' => MvPolynomial.aeval (φb b') ((C ι).summand i W z) := rfl
  rw [hEq]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (b u v)]
  · rw [aeval_indicatorAt_mul_phi hj r u v (b u v),
      ite_eq_left_iff.mpr fun h => absurd rfl h]
    simp only [φ, φb, mul_assoc]
  · intro b' _ hb'
    rw [aeval_indicatorAt_mul_phi hj r u v b',
      ite_eq_right_iff.mpr fun h => absurd h hb']
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `sumcheckRoundCoeffs` computes the exact honest GKR sumcheck round polynomial for layer `i`. -/
theorem ofNatCoeffList_sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) [Fact p.Prime]
    (W z ch : List ℕ) (hj : ch.length < (C ι).width i + (C ι).width i)
    (hw : ∀ g (a : Fin ((C ι).width (i + 1)) → Bool) (u v : Fin ((C ι).width i) → Bool),
      wiring ⟨ι, g, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ = (C ι).isWiring g i a u v) :
    Polynomial.ofNatCoeffList p (sumcheckRoundCoeffs C wiring ι i p W z ch) =
      Sumcheck.roundPoly
        ((C ι).summand i (tableFn p ((C ι).width i) W) (vecOfList p ((C ι).width (i + 1)) z))
        (vecOfList p ch.length ch) := by
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  set kIn := (C ι).width i
  set kOut := (C ι).width (i + 1)
  set n := 2 ^ kIn
  set m := 2 ^ kOut
  let q d : SumcheckRoundQuery I := ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩
  let termPoly (t : ℕ) : Polynomial (ZMod p) :=
    Polynomial.ofNatCoeffList p ([0, 1, 2].map fun d => sumcheckTripleCoeff wiring (q d) t)
  have hlhs : Polynomial.ofNatCoeffList p (sumcheckRoundCoeffs C wiring ι i p W z ch) =
      ∑ t ∈ Finset.range (m * n * n), termPoly t := by
    simp only [sumcheckRoundCoeffs, List.map_cons, List.map_nil, ofNatCoeffList_three,
      sumcheckRoundCoeff, modSum_eq_sum_mod, hm, ZMod.natCast_mod, Nat.cast_sum, map_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [termPoly, ofNatCoeffList_three, q, kIn, kOut]
  rw [hlhs, roundPoly_summand_eq_sum_triples C ι i p _ _ hj]
  have hpair (a b : ℕ) (f : ℕ → ℕ → Polynomial (ZMod p)) :
      (∑ t ∈ Finset.range (a * b), f (t / b) (t % b)) =
        ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f x y := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact (finProdFinEquiv.symm.sum_comp (fun t : Fin a × Fin b => f t.1.val t.2.val)).trans
      (Fintype.sum_prod_type _)
  have h1 : (∑ t ∈ Finset.range (m * n * n), termPoly t) =
      ∑ au ∈ Finset.range (m * n), ∑ vIdx ∈ Finset.range n, termPoly (au * n + vIdx) := by
    rw [← hpair (m * n) n (fun au vIdx => termPoly (au * n + vIdx))]
    refine Finset.sum_congr rfl fun t _ => congrArg termPoly (by rw [Nat.mul_comm, Nat.div_add_mod])
  have h2 : (∑ au ∈ Finset.range (m * n), ∑ vIdx ∈ Finset.range n, termPoly (au * n + vIdx)) =
      ∑ aIdx ∈ Finset.range m, ∑ uIdx ∈ Finset.range n, ∑ vIdx ∈ Finset.range n,
        termPoly ((aIdx * n + uIdx) * n + vIdx) := by
    rw [← hpair m n (fun aIdx uIdx =>
      ∑ vIdx ∈ Finset.range n, termPoly ((aIdx * n + uIdx) * n + vIdx))]
    refine Finset.sum_congr rfl fun au _ =>
      Finset.sum_congr rfl fun vIdx _ => congrArg termPoly (by
        rw [Nat.mul_comm (au / n), Nat.div_add_mod])
  rw [h1, h2, ← sum_binaryValue_lt (n := kOut) le_rfl (fun aIdx =>
    ∑ uIdx ∈ Finset.range n, ∑ vIdx ∈ Finset.range n, termPoly ((aIdx * n + uIdx) * n + vIdx))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha_lt : binaryValue (List.ofFn a) < 2 ^ kOut := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  simp only [ha_lt, ↓reduceIte]
  rw [← sum_binaryValue_lt (n := kIn) le_rfl (fun uIdx =>
    ∑ vIdx ∈ Finset.range n, termPoly ((binaryValue (List.ofFn a) * n + uIdx) * n + vIdx))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu_lt : binaryValue (List.ofFn u) < 2 ^ kIn := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)
  simp only [hu_lt, ↓reduceIte]
  rw [← sum_binaryValue_lt (n := kIn) le_rfl (fun vIdx =>
    termPoly ((binaryValue (List.ofFn a) * n + binaryValue (List.ofFn u)) * n + vIdx))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv_lt : binaryValue (List.ofFn v) < 2 ^ kIn := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn v)
  simp only [hv_lt, ↓reduceIte]
  exact sumcheckTripleCoeff_poly C wiring ι i p W z ch hj a u v (fun g => hw g a u v)

/-! ### Division-free honest GKR line-restriction polynomial -/

/-- Multiply a polynomial coefficient list `cs` by linear polynomial `α + β * X` modulo
`max p 1`. -/
private def mulLinearMod (p α β : ℕ) (cs : List ℕ) : List ℕ :=
  (List.range (cs.length + 1)).map fun d =>
    (α * cs.getD d 0 + if d = 0 then 0 else β * cs.getD (d - 1) 0) % max p 1

private theorem length_mulLinearMod (p α β : ℕ) (cs : List ℕ) :
    (mulLinearMod p α β cs).length = cs.length + 1 := by
  simp [mulLinearMod]

private theorem mem_mulLinearMod_lt (p α β : ℕ) (cs : List ℕ) {v : ℕ}
    (hv : v ∈ mulLinearMod p α β cs) : v < max p 1 := by
  simp only [mulLinearMod, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ (by omega)

private theorem ofNatCoeffList_mulLinearMod {p : ℕ} [NeZero p] (α β : ℕ) (cs : List ℕ) :
    Polynomial.ofNatCoeffList p (mulLinearMod p α β cs) =
      (Polynomial.C (α : ZMod p) + Polynomial.C (β : ZMod p) * Polynomial.X) *
        Polynomial.ofNatCoeffList p cs := by
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  have hgetD (d : ℕ) : (cs.map (Nat.cast : ℕ → ZMod p)).getD d 0 = (cs.getD d 0 : ZMod p) := by
    simpa only [Nat.cast_zero] using
      List.getD_map (l := cs) (n := d) (d := 0) (Nat.cast : ℕ → ZMod p)
  ext d
  simp only [Polynomial.ofNatCoeffList, mulLinearMod, hm, Polynomial.coeff_ofCoeffList,
    add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc]
  cases d with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, hgetD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_map, List.getElem?_range (Nat.succ_pos _)]
    simp [ZMod.natCast_mod]
  | succ d =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_ofCoeffList, hgetD, hgetD,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    by_cases hd : d < cs.length
    · rw [List.getElem?_range (Nat.succ_lt_succ hd)]
      simp [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.map_none,
        Option.getD_none]
      have h1 : cs.getD (d + 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
      have h2 : cs.getD d 0 = 0 := List.getD_eq_default _ _ (by omega)
      simp only [h1, h2, Nat.cast_zero, mul_zero, add_zero]

/-- Query parameters for computing one coefficient (`coeffIdx ≤ width`) of `restrictLine` modulo
`max modulus 1`. -/
private structure LinePolyQuery where
  modulus : ℕ
  width : ℕ
  table : List ℕ
  leftPt : List ℕ
  rightPt : List ℕ
  coeffIdx : ℕ

/-- Tuple encoding of `LinePolyQuery`. -/
private enc_structure encLinePolyQuery : LinePolyQuery where
  modulus : encNat,
  width : encUnary,
  table : encNatList,
  leftPt : encNatList,
  rightPt : encNatList,
  coeffIdx : encUnary

/-- Coefficient list (length `q.width + 1`) of the `aIdx`-th basis term of `restrictLine`. -/
private def lineTermPoly (q : LinePolyQuery) (aIdx : ℕ) : List ℕ :=
  let aBits := binaryWord q.width aIdx
  let init := [q.table.getD aIdx 0 % max q.modulus 1]
  (List.range q.width).foldl (fun cs j =>
    let yj := q.leftPt.getD j 0
    let wj := q.rightPt.getD j 0
    let α := if aBits.getD j false then yj % max q.modulus 1 else subModNat q.modulus 1 yj
    let β := if aBits.getD j false then subModNat q.modulus wj yj else subModNat q.modulus yj wj
    mulLinearMod q.modulus α β cs) init

private theorem mem_lineTermPoly_lt (q : LinePolyQuery) (aIdx : ℕ) {v : ℕ}
    (hv : v ∈ lineTermPoly q aIdx) : v < max q.modulus 1 := by
  have hfold : ∀ k (step : List ℕ → ℕ → List ℕ) (init : List ℕ),
      (∀ cs j v, v ∈ step cs j → v < max q.modulus 1) →
      (∀ v ∈ init, v < max q.modulus 1) →
      ∀ v ∈ (List.range k).foldl step init, v < max q.modulus 1 := by
    intro k step init hstep hinit
    induction k with
    | zero => exact hinit
    | succ k _ =>
      intro v hv'
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hv'
      exact hstep _ _ _ hv'
  refine hfold q.width _ _ (fun cs _ _ hv' => mem_mulLinearMod_lt _ _ _ cs hv') ?_ v hv
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  exact Nat.mod_lt _ (by omega)

private theorem ofNatCoeffList_lineTermPoly {p : ℕ} [NeZero p] (k : ℕ) (W y w : List ℕ)
    (a : Fin k → Bool) (d : ℕ) :
    Polynomial.ofNatCoeffList p (lineTermPoly ⟨p, k, W, y, w, d⟩ (binaryValue (List.ofFn a))) =
      Polynomial.C (tableFn p k W a) *
        ∏ j : Fin k,
          (if a j then
              Polynomial.C (vecOfList p k w j - vecOfList p k y j) * Polynomial.X +
                Polynomial.C (vecOfList p k y j)
            else
              1 - (Polynomial.C (vecOfList p k w j - vecOfList p k y j) * Polynomial.X +
                Polynomial.C (vecOfList p k y j))) := by
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  have hbw : binaryWord k (binaryValue (List.ofFn a)) = List.ofFn a :=
    binaryWord_binaryValue_ofFn a
  let factor (j : ℕ) : Polynomial (ZMod p) :=
    let yj := y.getD j 0
    let wj := w.getD j 0
    if (List.ofFn a).getD j false then
      Polynomial.C ((yj : ZMod p)) + Polynomial.C ((wj : ZMod p) - (yj : ZMod p)) * Polynomial.X
    else
      Polynomial.C (1 - (yj : ZMod p)) + Polynomial.C ((yj : ZMod p) - (wj : ZMod p)) * Polynomial.X
  have hfold : ∀ m, m ≤ k →
      Polynomial.ofNatCoeffList p
        ((List.range m).foldl (fun cs j =>
          let yj := y.getD j 0
          let wj := w.getD j 0
          let α := if (List.ofFn a).getD j false then yj % max p 1 else subModNat p 1 yj
          let β := if (List.ofFn a).getD j false then subModNat p wj yj else subModNat p yj wj
          mulLinearMod p α β cs) [W.getD (binaryValue (List.ofFn a)) 0 % max p 1]) =
      Polynomial.C (tableFn p k W a) * ∏ j ∈ Finset.range m, factor j := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [Polynomial.ofNatCoeffList, Polynomial.ofCoeffList_singleton, hm, tableFn,
        ZMod.natCast_mod]
    | succ m ih =>
      intro hm_le
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ofNatCoeffList_mulLinearMod, ih (by omega), Finset.prod_range_succ]
      have hf : Polynomial.C ((if (List.ofFn a).getD m false then y.getD m 0 % max p 1
            else subModNat p 1 (y.getD m 0) : ℕ) : ZMod p) +
          Polynomial.C ((if (List.ofFn a).getD m false then subModNat p (w.getD m 0) (y.getD m 0)
            else subModNat p (y.getD m 0) (w.getD m 0) : ℕ) : ZMod p) * Polynomial.X =
          factor m := by
        dsimp only [factor]
        cases (List.ofFn a).getD m false <;> simp [hm, natCast_subModNat, ZMod.natCast_mod]
      rw [hf]
      ring
  have hres := hfold k le_rfl
  rw [lineTermPoly, hbw]
  rw [hres, Finset.prod_range]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hbit : (List.ofFn a).getD j.val false = a j := by
    simp [List.getD_eq_getElem?_getD]
  simp only [factor, hbit, vecOfList]
  cases a j <;> simp <;> ring

/-- Single coefficient `d ≤ k` of `restrictLine y w W` modulo `max p 1`. -/
private def lineCoeff (p k : ℕ) (W y w : List ℕ) (d : ℕ) : ℕ :=
  modSum (fun u : LinePolyQuery × ℕ => (lineTermPoly u.1 u.2).getD u.1.coeffIdx 0)
    (fun q => max q.modulus 1) (fun q => 2 ^ q.width) ⟨p, k, W, y, w, d⟩

/-- Compute the `k + 1` coefficients (modulo `max p 1`) of `restrictLine y w W`. -/
def linePolyCoeffs (p k : ℕ) (W y w : List ℕ) : List ℕ :=
  (List.range (k + 1)).map fun d => lineCoeff p k W y w d

theorem length_linePolyCoeffs (p k : ℕ) (W y w : List ℕ) :
    (linePolyCoeffs p k W y w).length = k + 1 := by
  simp [linePolyCoeffs]

theorem mem_linePolyCoeffs_lt (p k : ℕ) (W y w : List ℕ) {c : ℕ}
    (hc : c ∈ linePolyCoeffs p k W y w) : c < max p 1 := by
  simp only [linePolyCoeffs, List.mem_map] at hc
  obtain ⟨_, _, rfl⟩ := hc
  rw [lineCoeff, modSum_eq_sum_mod]
  exact Nat.mod_lt _ (by omega)

/-- `linePolyCoeffs` computes the exact line-restriction polynomial `restrictLine` over `ZMod p`. -/
theorem ofNatCoeffList_linePolyCoeffs {p : ℕ} [Fact p.Prime] (k : ℕ) (W y w : List ℕ) :
    Polynomial.ofNatCoeffList p (linePolyCoeffs p k W y w) =
      restrictLine (vecOfList p k y) (vecOfList p k w) (tableFn p k W) := by
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  have hr : restrictLine (vecOfList p k y) (vecOfList p k w) (tableFn p k W) =
      ∑ a : Fin k → Bool,
        Polynomial.ofNatCoeffList p
          (lineTermPoly ⟨p, k, W, y, w, 0⟩ (binaryValue (List.ofFn a))) := by
    rw [restrictLine, multilinearExtension, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ofNatCoeffList_lineTermPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      indicatorPoly, MvPolynomial.eval₂_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases a j <;> simp
  rw [hr]
  ext d
  by_cases hd : d < k + 1
  · rw [Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList, linePolyCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hd,
      Option.map_some, Option.map_some, Option.getD_some, lineCoeff, modSum_eq_sum_mod, hm,
      ZMod.natCast_mod, Nat.cast_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [← sum_binaryValue_lt (n := k) le_rfl
      (fun idx => ((lineTermPoly ⟨p, k, W, y, w, d⟩ idx).getD d 0 : ZMod p))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hlt : binaryValue (List.ofFn a) < 2 ^ k := by
      simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
    simp only [hlt, ↓reduceIte]
    have hsame : lineTermPoly ⟨p, k, W, y, w, d⟩ (binaryValue (List.ofFn a)) =
        lineTermPoly ⟨p, k, W, y, w, 0⟩ (binaryValue (List.ofFn a)) := rfl
    rw [hsame, Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList]
    simpa only [Nat.cast_zero] using
      (List.getD_map (l := lineTermPoly ⟨p, k, W, y, w, 0⟩ (binaryValue (List.ofFn a)))
        (n := d) (d := 0) (Nat.cast : ℕ → ZMod p)).symm
  · have hdeg1 : (Polynomial.ofNatCoeffList p (linePolyCoeffs p k W y w)).natDegree ≤ k := by
      refine (Polynomial.natDegree_ofCoeffList_le _).trans ?_
      simp [length_linePolyCoeffs]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ← hr,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_restrictLine_le _ _ _).trans_lt (by omega))]

/-! ### Explicit deterministic core GKR honest prover -/

/-- State tracked by the deterministic core GKR honest prover across the output challenge,
sumcheck rounds, and line-restriction steps. -/
structure CoreState where
  /-- Whether the output challenge `encNatList r` has been received. -/
  started : Bool
  /-- Remaining layers above the input (`depth` initially, descending to `0`). -/
  remaining : ℕ
  /-- Claimed evaluation point at layer `remaining`. -/
  point : List ℕ
  /-- Sumcheck challenges received so far in the current layer. -/
  challenges : List ℕ
  /-- `true` immediately after sending a polynomial, awaiting the verifier's scalar challenge. -/
  awaitingChallenge : Bool

/-- Tuple encoding of `CoreState`: Boolean flags, binary layer counter, and binary coordinate
lists. -/
enc_structure encCoreState : CoreState where
  started : encBool,
  remaining : encNat,
  point : encNatList,
  challenges : encNatList,
  awaitingChallenge : encBool

/-- Initial prover state before the output challenge is received. -/
@[expose] def coreInit : CoreState := ⟨false, 0, [], [], false⟩

/-- Deterministic state update of the core GKR honest prover on verifier message `msg`. -/
def coreStep {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (s : CoreState) (msg : List Bool) : CoreState :=
  if !s.started then
    ⟨true, (C inst.index).depth, (Decoder.list Decoder.nat).decode msg, [], false⟩
  else if s.remaining = 0 then
    s
  else if !s.awaitingChallenge then
    { s with awaitingChallenge := true }
  else
    let r := Decoder.nat.decode msg
    let i := s.remaining - 1
    let kIn := (C inst.index).width i
    if s.challenges.length < 2 * kIn then
      { s with challenges := s.challenges ++ [r], awaitingChallenge := false }
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      ⟨true, i, lineMod inst.modulus kIn y w r, [], false⟩

/-- Deterministic reply of the core GKR honest prover on state `s` and verifier message `msg`. -/
def coreReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) (s : CoreState) (_msg : List Bool) : List Bool :=
  if !s.started || s.remaining = 0 || s.awaitingChallenge then
    []
  else
    let i := s.remaining - 1
    let kIn := (C inst.index).width i
    let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
    if s.challenges.length < 2 * kIn then
      encodeResidues inst.modulus
        (sumcheckRoundCoeffs C wiring inst.index i inst.modulus W s.point s.challenges)
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      encodeResidues inst.modulus (linePolyCoeffs inst.modulus kIn W y w)

/-- Explicit deterministic stateful `Prover Unit` for the core GKR rounds. -/
noncomputable def coreProver {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) : Complexity.Prover Unit where
  State := CoreState
  init := coreInit
  respond q s := PMF.pure (coreReply C wiring inst s q.2, coreStep C inst s q.2)

/-- Reconstruct `CoreState` from a `Prover.ofHistoryFun` interaction history. -/
def coreStateOfHistory {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (h : Interaction.History) : CoreState :=
  h.foldl (fun s pair => coreStep C inst s pair.1) coreInit

/-- History-function reply for `Prover.ofHistoryFun`: reconstructs `CoreState` from `h` and
computes the core GKR honest reply. -/
def coreHistoryReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) (h : Interaction.History) (msg : List Bool) : List Bool :=
  coreReply C wiring inst (coreStateOfHistory C inst h) msg

/-- `Prover.ofHistoryFun` presentation of the deterministic core GKR honest prover. -/
noncomputable def coreHistoryProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) : Complexity.Prover Unit :=
  Prover.ofHistoryFun (coreHistoryReply C wiring inst)

/-! ### Perfect completeness of `coreProver` and `coreHistoryProver` -/

private theorem run_ofHistoryFun_eq_stateful {S α : Type} (init : S)
    (step : S → List Bool → S) (reply : S → List Bool → List Bool)
    (comp : FunctionOracleComp Unit α) (h : Interaction.History) :
    let P_hist :=
      Prover.ofHistoryFun fun hist m => reply (hist.foldl (fun s p => step s p.1) init) m
    let P_st : Complexity.Prover Unit :=
      { State := S, init := init, respond := fun q s => PMF.pure (reply s q.2, step s q.2) }
    (P_hist.run comp h).map Prod.fst =
      (P_st.run comp (h.foldl (fun s p => step s p.1) init)).map Prod.fst := by
  induction comp generalizing h with
  | pure a =>
    simp [Prover.run_pure]
  | liftBind q next ih =>
    rcases q with n | ⟨⟨⟩, m⟩
    · simp only [Prover.run_eq_runWith, ProbOracleComp.runWith, OracleComp.runWith,
        PFunctor.FreeM.foldFreeM, OracleComp.sumHandler, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun x => ih x h)
    · simp only [Prover.run_eq_runWith, ProbOracleComp.runWith, OracleComp.runWith,
        PFunctor.FreeM.foldFreeM, OracleComp.sumHandler, Prover.ofHistoryFun, PMF.pure_bind]
      simpa only [Prover.run_eq_runWith, ProbOracleComp.runWith, OracleComp.runWith,
        OracleComp.sumHandler, Prover.ofHistoryFun, List.foldl_append, List.foldl_cons,
        List.foldl_nil] using
        ih (reply (h.foldl (fun s p => step s p.1) init) m)
          (h ++ [(m, reply (h.foldl (fun s p => step s p.1) init) m)])

/-- **Perfect completeness of `coreProver`**: against `verifierWithLineCheck` with an exact
line-equation checker, the explicit deterministic prover `coreProver C wiring inst` is accepted
with probability `1` whenever `inst.modulus` is prime, meets `minModulus`, and `inst` carries
the true circuit output. -/
theorem acceptProb_verifierWithLineCheck_coreProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.layer < (C q.index).depth → 0 < q.modulus →
      (check q = true ↔ q.Correct C))
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c) :
    acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
      (coreProver C wiring inst) = 1 := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  have hm : max inst.modulus 1 = inst.modulus := max_eq_left hp.pos
  refine acceptProb_verifierWithLineCheck_of_honestProver C check hcheck inst hmin hcorr
    (coreProver C wiring inst) (fun rem pt ch wait => ⟨true, rem, pt, ch, wait⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro r _ _
    exact ⟨[], by simp [coreProver, coreInit, coreReply, coreStep,
      (Decoder.list Decoder.nat).decode_enc]⟩
  · intro i hi z _ ch hch
    let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
    refine ⟨sumcheckRoundCoeffs C wiring inst.index i inst.modulus W z ch,
      by simp [length_sumcheckRoundCoeffs],
      fun c hc => hm ▸ mem_sumcheckRoundCoeffs_lt C wiring inst.index i inst.modulus W z ch hc,
      ?_, ?_⟩
    · rw [ofNatCoeffList_sumcheckRoundCoeffs C wiring inst.index i inst.modulus W z ch
        (by omega) (fun g => hw g i hi),
        tableFn_evalLayerTable C wiring inst.index inst.modulus inst.input hw i (by omega)]
    · simp [coreProver, coreReply, coreStep, hch, W]
  · intro i hi z _ ch hch r _
    refine ⟨[], ?_⟩
    simp only [coreProver, coreReply, coreStep, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Bool.or_true, ↓reduceIte, Nat.add_sub_cancel,
      hch, Decoder.nat.decode_enc]
  · intro i hi z _ ch hch
    let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
    set kIn := (C inst.index).width i
    let y := ch.take kIn
    let w := (ch.drop kIn).take kIn
    refine ⟨linePolyCoeffs inst.modulus kIn W y w,
      by simp [length_linePolyCoeffs, kIn],
      fun c hc => hm ▸ mem_linePolyCoeffs_lt inst.modulus kIn W y w hc,
      ?_, ?_⟩
    · rw [ofNatCoeffList_linePolyCoeffs,
        tableFn_evalLayerTable C wiring inst.index inst.modulus inst.input hw i (by omega)]
    · simp [coreProver, coreReply, coreStep, hch, W, kIn, y, w]
  · intro i hi z _ ch hch t _
    refine ⟨[], ?_⟩
    simp only [coreProver, coreReply, coreStep, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Bool.or_true, ↓reduceIte, Nat.add_sub_cancel,
      hch, lt_self_iff_false, Decoder.nat.decode_enc]

/-- **Perfect completeness of `coreHistoryProver`**: the `Prover.ofHistoryFun` presentation
achieves the exact same acceptance probability `1` against `verifierWithLineCheck`. -/
theorem acceptProb_verifierWithLineCheck_coreHistoryProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.layer < (C q.index).depth → 0 < q.modulus →
      (check q = true ↔ q.Correct C))
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c) :
    acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
      (coreHistoryProver C wiring inst) = 1 := by
  have heq := congrArg (fun μ : PMF Bool => μ true)
    (run_ofHistoryFun_eq_stateful coreInit (coreStep C inst)
      (coreReply C wiring inst) (verifierWithLineCheck C (fun q => pure (check q)) inst) [])
  exact heq.trans (acceptProb_verifierWithLineCheck_coreProver C wiring check hcheck inst hp hmin
    hcorr hw)

/-! ### Native multi-tape runtime certificates -/

section Runtime

open Cslib.GenericRAM ComputableInPolyTime

private theorem computableInPolyTime_evalTableMLEMod :
    ComputableInPolyTime
      (fun x : TablePoint × List ℕ => evalTableMLEMod x.1.modulus x.1.width x.2 x.1.point)
      (encProd encTablePoint encNatList) encNat := by
  obtain ⟨e, d, h⟩ := exists_computableInO_evalTableMLEMod
  have hw (x : TablePoint × List ℕ) :
      x.1.width ≤ (encProd encTablePoint encNatList x).length := by
    enc_len [encTablePoint_apply, encTablePointFields]
  have hlog (x : TablePoint × List ℕ) :
      Nat.log2 x.1.modulus ≤ (encProd encTablePoint encNatList x).length := by
    have h1 : Nat.log2 x.1.modulus ≤ (encNat x.1.modulus).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.log2_le_size x.1.modulus
    enc_len [encTablePoint_apply, encTablePointFields] at h1 ⊢
  exact h.computableInPolyTime (by growth_poly [hw, hlog]) (by growth_poly [hw, hlog])

private theorem listGetD_binary_nat {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} {idx : α → ℕ}
    (hl : ComputableInPolyTime l enc encNatList)
    (hi : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) 0) enc encNat := by
  have hlen := (length_list encNat).comp hl
  have hmin := binary_min_unary' hlen hi
  have hlt := binary_lt' hi (unary_to_binary.comp hlen)
  refine (ite' hlt (listGetDWithInput hl hmin 0) (const 0)).of_enc_eq fun x => congrArg encNat ?_
  by_cases h : idx x < (l x).length
  · simp [h, Nat.min_eq_right h.le]
  · simp [h]

private theorem computableInPolyTime_elemWidth :
    ComputableInPolyTime elemWidth encNat encUnary := by
  unfold elemWidth; polytime

private theorem computableInPolyTime_encodeResidues :
    ComputableInPolyTime (fun q : ℕ × List ℕ => encodeResidues q.1 q.2)
      (encProd encNat encNatList) encBits :=
  flatMapToBitsWithInput (snd encNat encNatList)
    (binaryWord_polyTime
      (computableInPolyTime_elemWidth.comp
        ((fst encNat encNatList).comp (fst (encProd encNat encNatList) encNat)))
      (snd (encProd encNat encNatList) encNat))

private structure MulLinearArgs where
  modulus : ℕ
  alpha : ℕ
  beta : ℕ
  coeffs : List ℕ

private enc_structure encMulLinearArgs : MulLinearArgs where
  modulus : encNat,
  alpha : encNat,
  beta : encNat,
  coeffs : encNatList

private theorem computableInPolyTime_mulLinearMod :
    ComputableInPolyTime (fun q : MulLinearArgs => mulLinearMod q.modulus q.alpha q.beta q.coeffs)
      encMulLinearArgs encNatList := by
  have hq := fst encMulLinearArgs encUnary
  have hd := snd encMulLinearArgs encUnary
  have hp := encMulLinearArgs_modulus_polyTime hq
  have ha := encMulLinearArgs_alpha_polyTime hq
  have hb := encMulLinearArgs_beta_polyTime hq
  have hcs := encMulLinearArgs_coeffs_polyTime hq
  have hprev := listGetDWithInput hcs (unary_sub' hd (const 1)) 0
  have hterm := binary_mod'
    (binary_add' (binary_mul' ha (listGetDWithInput hcs hd 0))
      (ite_decide (decide_eq' hd (const 0)) (const 0) (binary_mul' hb hprev)))
    (binary_max' hp (const 1))
  exact listTabulate (unary_add' ((length_list encNat).comp (encMulLinearArgs_coeffs_polyTime id'))
    (const 1)) hterm

private def lineTermPolyStep (par : LinePolyQuery × List Bool) (cs : List ℕ) (j : ℕ) : List ℕ :=
  let q := par.1; let bits := par.2
  let yj := q.leftPt.getD j 0; let wj := q.rightPt.getD j 0
  let α := if bits.getD j false then yj % max q.modulus 1 else subModNat q.modulus 1 yj
  let β := if bits.getD j false then subModNat q.modulus wj yj else subModNat q.modulus yj wj
  mulLinearMod q.modulus α β cs

private theorem computableInPolyTime_lineTermPolyStep :
    ComputableInPolyTime
      (fun p : ((LinePolyQuery × List Bool) × List ℕ) × ℕ =>
        let ⟨⟨par, cs⟩, j⟩ := p; lineTermPolyStep par cs j)
      (encProd (encProd (encProd encLinePolyQuery encBits) encNatList) encUnary) encNatList := by
  let encPar := encProd encLinePolyQuery encBits
  have hstepP := fst (encProd encPar encNatList) encUnary
  have hparS := (fst encPar encNatList).comp hstepP
  have hqS := (fst encLinePolyQuery encBits).comp hparS
  have hbitsS := (snd encLinePolyQuery encBits).comp hparS
  have hcsS := (snd encPar encNatList).comp hstepP
  have hjS := snd (encProd encPar encNatList) encUnary
  have hpS := encLinePolyQuery_modulus_polyTime hqS
  have hyj := listGetDWithInput (encLinePolyQuery_leftPt_polyTime hqS) hjS 0
  have hwj := listGetDWithInput (encLinePolyQuery_rightPt_polyTime hqS) hjS 0
  have hbit := bitsGetDWithInput hbitsS hjS false
  have hα := ite' hbit (binary_mod' hyj (binary_max' hpS (const 1)))
    (computableInPolyTime_subModNat hpS (const 1) hyj)
  have hβ := ite' hbit (computableInPolyTime_subModNat hpS hwj hyj)
    (computableInPolyTime_subModNat hpS hyj hwj)
  exact computableInPolyTime_mulLinearMod.comp (encMulLinearArgs_mk_polyTime hpS hα hβ hcsS)

private theorem computableInPolyTime_lineTermPoly :
    ComputableInPolyTime (fun u : LinePolyQuery × ℕ => lineTermPoly u.1 u.2)
      (encProd encLinePolyQuery encNat) encNatList := by
  let encIn := encProd encLinePolyQuery encNat
  have hq := fst encLinePolyQuery encNat
  have hidx := snd encLinePolyQuery encNat
  have hp := encLinePolyQuery_modulus_polyTime hq
  have hk := encLinePolyQuery_width_polyTime hq
  have hW := encLinePolyQuery_table_polyTime hq
  have hinit : ComputableInPolyTime
      (fun u : LinePolyQuery × ℕ => [u.1.table.getD u.2 0 % max u.1.modulus 1]) encIn encNatList :=
    (cons encNat).comp ((binary_mod' (listGetD_binary_nat hW hidx)
      (binary_max' hp (const 1))).prod (const []))
  have hpar := hq.prod (binaryWord_polyTime hk hidx)
  let inv (u : LinePolyQuery × ℕ) (pre : List ℕ) (cs : List ℕ) : Prop :=
    cs.length ≤ pre.length + 1 ∧ ∀ c ∈ cs, c < max u.1.modulus 1
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (step := lineTermPolyStep) hpar (range.comp hk) hinit computableInPolyTime_lineTermPolyStep inv
    (fun u => ⟨by simp, fun c hc => by
      simp only [List.mem_singleton] at hc; subst hc; exact Nat.mod_lt _ (by omega)⟩)
    (fun u pre cs j _ hinv => by
      refine ⟨?_, fun c hc => mem_mulLinearMod_lt _ _ _ _ hc⟩
      dsimp only [lineTermPolyStep]
      rw [length_mulLinearMod, List.length_append, List.length_singleton]; omega)
    (size := fun u => (u.1.width + 1) * (2 * ((encNat u.1.modulus).length + 1) + 1))
    (by
      have hk_le (u : LinePolyQuery × ℕ) : u.1.width ≤ (encIn u).length := by
        enc_len [encIn, encLinePolyQuery_apply, encLinePolyQueryFields]
      have hm_le (u : LinePolyQuery × ℕ) : (encNat u.1.modulus).length ≤ (encIn u).length := by
        enc_len [encIn, encLinePolyQuery_apply, encLinePolyQueryFields]
      growth_poly [hk_le, hm_le])
    (fun u pre cs hpre hinv => by
      have hpre_le : pre.length ≤ u.1.width := by
        simpa only [Function.comp_apply, List.length_range] using hpre.length_le
      have hlen_m : (encNat (max u.1.modulus 1)).length ≤ (encNat u.1.modulus).length + 1 := by
        by_cases h0 : u.1.modulus = 0
        · simp [h0]
        · rw [max_eq_left (Nat.pos_of_ne_zero h0)]; omega
      have hle := length_encList_le encNat cs (b := (encNat u.1.modulus).length + 1) fun c hc =>
        (length_encNat_mono (hinv.2 c hc).le).trans hlen_m
      exact hle.trans (Nat.mul_le_mul_right _ (by omega)))).1
  exact hfold.of_enc_eq fun _ => rfl

/-! #### Binary-to-unary native certificate in time `poly(n + 1)` -/

private def natToUnaryAux (n : ℕ) : List Bool :=
  (IndexFold.run (fun p : ℕ × List Bool => true :: p.2) n []).2

private theorem natToUnaryAux_eq (n : ℕ) : natToUnaryAux n = encUnary n := by
  have h : ∀ j, (IndexFold.run (fun p : ℕ × List Bool => true :: p.2) j []).2 =
      List.replicate j true := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [IndexFold.run_succ, IndexFold.step, List.replicate_succ, ih]
  simpa only [natToUnaryAux, encUnary_apply] using h n

private theorem exists_natToUnary_cert :
    ∃ (c : NativeCertificate (id : ℕ → ℕ) encNat encUnary) (P : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧ ∀ n, c.time n ≤ P n ∧ c.space n ≤ P n := by
  have hcb_pt : ComputableInPolyTime (fun p : ℕ × List Bool => true :: p.2)
      (encProd encNat encBits) encBits :=
    bitsAppend (const [true]) (snd encNat encBits)
  obtain ⟨pCb, hpCb, hmCb, hbCb⟩ := exists_mono_poly_cert hcb_pt
  let cb := NativeCertificate.ofPolyTime hcb_pt
  have hlen (n j : ℕ) (hj : j ≤ n) :
      (encBits (IndexFold.run (fun p : ℕ × List Bool => true :: p.2) j []).2).length ≤ n := by
    have hrep : ∀ k, (IndexFold.run (fun p : ℕ × List Bool => true :: p.2) k []).2 =
        List.replicate k true := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [IndexFold.run_succ, IndexFold.step, List.replicate_succ, ih]
    simp [hrep j, hj]
  have hst (n j : ℕ) (hj : j ≤ n) :
      (encProd encNat encBits
        (IndexFold.run (fun p : ℕ × List Bool => true :: p.2) j [])).length ≤
        2 * (encNat n).length + 1 + n :=
    IndexFold.length_run_le _ [] hj (hlen n j hj)
  have hloop := IndexFold.computableInO (NativeCertificate.ofPolyTime (id' (encIn := encNat)))
    (NativeCertificate.const (ei := encNat) (em := encBits) []) cb
    (fun n => pCb (2 * (encNat n).length + 1 + n))
    (fun n => pCb (2 * (encNat n).length + 1 + n)) id
    (fun n j hj => (hbCb _).1.trans (hmCb (hst n j hj)))
    (fun n j hj => (hbCb _).2.trans (hmCb (hst n j hj))) hlen
  have hcert : ComputableInO (id : ℕ → ℕ) encNat encUnary _ _ :=
    ((ComputableInO.snd encNat encBits).comp_linear hloop).of_enc_eq fun n =>
      (natToUnaryAux_eq n).symm
  let c : NativeCertificate (id : ℕ → ℕ) encNat encUnary := ⟨_, _, hcert⟩
  have hnb (n : ℕ) : (encNat n).length ≤ n + 1 := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using
      (Nat.size_le_self n).trans (Nat.le_succ n)
  have hpb : PolyBounded (fun n : ℕ => n) (fun n => c.time n + c.space n) := by
    dsimp only [c]
    have h1 := (NativeCertificate.ofPolyTime_isPolynomial (id' (encIn := encNat))).1
    have h2 := (NativeCertificate.ofPolyTime_isPolynomial (id' (encIn := encNat))).2
    growth_poly [hnb]
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  exact ⟨c, P, hP, hmP, fun n => ⟨by have := hle n; omega, by have := hle n; omega⟩⟩

/-! #### Unified width access and `ComputableInPolyTime` state reconstruction -/

/-- Width and depth access shared by binary-layer padded families and `IsLogSpaceUniform` families:
depth is computable in binary, and widths at layers `≤ depth` are computable in unary. -/
private structure CoreWidthAccess {I : Type} (encI : I ↪ List Bool)
    (C : I → LayeredCircuit) : Prop where
  depth : ComputableInPolyTime (fun ι => (C ι).depth) encI encNat
  widthCapped : ComputableInPolyTime (fun p : I × ℕ => (C p.1).width (min p.2 (C p.1).depth))
    (encProd encI encNat) encUnary

private theorem CoreWidthAccess.of_binary {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun ι => (C ι).depth) encI encNat)
    (hw : ComputableInPolyTime (fun p : I × ℕ => (C p.1).width p.2)
      (encProd encI encNat) encUnary) :
    CoreWidthAccess encI C :=
  ⟨hd, hw.comp ((fst encI encNat).prod (binary_min' (snd encI encNat) (hd.comp (fst encI encNat))))⟩

private theorem CoreWidthAccess.of_isLogSpaceUniform {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    CoreWidthAccess encI C := by
  refine ⟨unary_to_binary.comp hu.depth_polyTime, ?_⟩
  have hmin : ComputableInPolyTime (fun p : I × ℕ => min p.2 (C p.1).depth)
      (encProd encI encNat) encUnary :=
    (binary_min_unary' (hu.depth_polyTime.comp (fst encI encNat)) (snd encI encNat)).of_enc_eq
      fun p => congrArg encUnary (Nat.min_comm _ _)
  exact hu.width_polyTime.comp ((fst encI encNat).prod hmin)

private theorem CoreWidthAccess.width_le_poly {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (acc : CoreWidthAccess encI C) :
    ∃ pW : ℕ → ℕ, Cslib.PolynomiallyBounded pW ∧ Monotone pW ∧
      ∀ ι r, r ≤ (C ι).depth → (C ι).width r ≤ pW (encI ι).length := by
  have hW := acc.widthCapped.polyBounded
  have hD := acc.depth.polyBounded_length
  have hsub : PolyBounded
      (fun q : {p : I × ℕ // p.2 ≤ (C p.1).depth} => (encI q.val.1).length)
      (fun q => (C q.val.1).width q.val.2) := by
    have heq : (fun q : {p : I × ℕ // p.2 ≤ (C p.1).depth} => (C q.val.1).width q.val.2) =
        fun q => (C q.val.1).width (min q.val.2 (C q.val.1).depth) := by
      funext q; rw [Nat.min_eq_left q.property]
    rw [heq]
    refine hW.comp (g := fun q : {p : I × ℕ // p.2 ≤ (C p.1).depth} => q.val) ?_
    have hD' : PolyBounded
        (fun q : {p : I × ℕ // p.2 ≤ (C p.1).depth} => (encI q.val.1).length)
        (fun q => (encNat (C q.val.1).depth).length) :=
      hD.comp (g := fun q : {p : I × ℕ // p.2 ≤ (C p.1).depth} => q.val.1) .self
    have hle : PolyBounded
        (fun q : {p : I × ℕ // p.2 ≤ (C p.1).depth} => (encI q.val.1).length)
        (fun q => (encNat q.val.2).length) :=
      hD'.mono fun q => length_encNat_mono q.property
    growth_poly [hle]
  obtain ⟨pW, hpW, hmW, hle⟩ := exists_mono_poly hsub
  exact ⟨pW, hpW, hmW, fun ι r hr => hle ⟨(ι, r), hr⟩⟩

private def coreStepCapped {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (s : CoreState) (msg : List Bool) : CoreState :=
  if !s.started then
    ⟨true, (C inst.index).depth, (Decoder.list Decoder.nat).decode msg, [], false⟩
  else if s.remaining = 0 then
    s
  else if !s.awaitingChallenge then
    { s with awaitingChallenge := true }
  else
    let r := Decoder.nat.decode msg
    let i := s.remaining - 1
    let kIn := (C inst.index).width (min i (C inst.index).depth)
    if s.challenges.length < 2 * kIn then
      { s with challenges := s.challenges ++ [r], awaitingChallenge := false }
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      ⟨true, i, lineMod inst.modulus kIn y w r, [], false⟩

private theorem coreStepCapped_eq_coreStep {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    {s : CoreState} (hs : s.remaining ≤ (C inst.index).depth) (msg : List Bool) :
    coreStepCapped C inst s msg = coreStep C inst s msg := by
  simp only [coreStepCapped, coreStep,
    Nat.min_eq_left (by omega : s.remaining - 1 ≤ (C inst.index).depth)]

private theorem coreStepCapped_remaining_le {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    {s : CoreState} (hs : s.remaining ≤ (C inst.index).depth) (msg : List Bool) :
    (coreStepCapped C inst s msg).remaining ≤ (C inst.index).depth := by
  unfold coreStepCapped
  by_cases h1 : (!s.started) = true
  · simp [h1]
  · by_cases h2 : s.remaining = 0
    · simp [h1, h2]
    · by_cases h3 : (!s.awaitingChallenge) = true
      · simp [h1, h2, h3, hs]
      · simp only [h1, h2, h3, ↓reduceIte]
        split_ifs <;> dsimp only <;> omega

private theorem coreStateOfHistory_eq_capped {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (h : Interaction.History) :
    coreStateOfHistory C inst h =
      h.foldl (fun s pair => coreStepCapped C inst s pair.1) coreInit := by
  have hgen : ∀ (s : CoreState), s.remaining ≤ (C inst.index).depth →
      h.foldl (fun s pair => coreStep C inst s pair.1) s =
        h.foldl (fun s pair => coreStepCapped C inst s pair.1) s := by
    induction h with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro s hs
      simp only [List.foldl_cons, ← coreStepCapped_eq_coreStep C inst hs p.1]
      exact ih _ (coreStepCapped_remaining_le C inst hs p.1)
  exact hgen coreInit (Nat.zero_le _)

private theorem coreStateOfHistory_remaining_le {I : Type} (C : I → LayeredCircuit)
    (inst : Instance I) (h : Interaction.History) :
    (coreStateOfHistory C inst h).remaining ≤ (C inst.index).depth := by
  rw [coreStateOfHistory_eq_capped]
  have hgen : ∀ (s : CoreState), s.remaining ≤ (C inst.index).depth →
      (h.foldl (fun s pair => coreStepCapped C inst s pair.1) s).remaining ≤
        (C inst.index).depth := by
    induction h with
    | nil => intro _ hs; exact hs
    | cons p rest ih =>
      intro s hs
      exact ih _ (coreStepCapped_remaining_le C inst hs p.1)
  exact hgen coreInit (Nat.zero_le _)

private theorem computableInPolyTime_coreStepCapped {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (acc : CoreWidthAccess encI C) :
    ComputableInPolyTime
      (fun p : (Instance I × CoreState) × List Bool =>
        let ⟨⟨inst, s⟩, msg⟩ := p; coreStepCapped C inst s msg)
      (encProd (encProd (encInstance I encI) encCoreState) encBits) encCoreState := by
  let encIS := encProd (encInstance I encI) encCoreState
  have his := fst encIS encBits
  have hinst := (fst (encInstance I encI) encCoreState).comp his
  have hs := (snd (encInstance I encI) encCoreState).comp his
  have hmsg := snd encIS encBits
  have hidx := encInstance_index_polyTime I encI hinst
  have hp := encInstance_modulus_polyTime I encI hinst
  have hst := encCoreState_started_polyTime hs
  have hrem := encCoreState_remaining_polyTime hs
  have hpt := encCoreState_point_polyTime hs
  have hch := encCoreState_challenges_polyTime hs
  have hwait := encCoreState_awaitingChallenge_polyTime hs
  have hdep := acc.depth.comp hidx
  have hi := binary_sub' hrem (const 1)
  have hkIn := acc.widthCapped.comp (hidx.prod hi)
  have hr := Decoder.nat.computableInPolyTime.comp hmsg
  have hbr1 := encCoreState_mk_polyTime (const true) hdep
    ((Decoder.list Decoder.nat).computableInPolyTime.comp hmsg) (const []) (const false)
  have hbr3 := encCoreState_mk_polyTime hst hrem hpt hch (const true)
  have hch' := (listAppend encNat).comp (hch.prod ((cons encNat).comp (hr.prod (const []))))
  have hbr4a := encCoreState_mk_polyTime hst hrem hpt hch' (const false)
  have hy := listTakeWithInput hch hkIn
  have hw := listTakeWithInput (listDropWithInput hch hkIn) hkIn
  have hline := computableInPolyTime_lineMod hp hkIn hy hw hr
  have hbr4b := encCoreState_mk_polyTime (const true) hi hline (const []) (const false)
  have hlt := binary_lt' (unary_to_binary.comp ((length_list encNat).comp hch))
    (unary_to_binary.comp (unary_mul' (const 2) hkIn))
  have hbr4 := ite' hlt hbr4a hbr4b
  have hcomb := ite' hst
    (ite' (decide_eq' hrem (const 0)) hs (ite' hwait hbr4 hbr3)) hbr1
  refine hcomb.of_enc_eq fun ⟨⟨inst, s⟩, msg⟩ => congrArg encCoreState ?_
  unfold coreStepCapped
  cases h1 : s.started
  · simp [h1]
  · by_cases h2 : s.remaining = 0
    · simp [h1, h2]
    · cases h3 : s.awaitingChallenge <;> simp [h1, h2, h3]

private theorem length_encNatList_lineMod_le (p k : ℕ) (y w : List ℕ) (t : ℕ) :
    (encNatList (lineMod p k y w t)).length ≤ k * (2 * (encNat p).length + 1) := by
  have hline_len : (lineMod p k y w t).length = k := by
    unfold lineMod; split_ifs <;> simp
  have hmem_le : ∀ v ∈ lineMod p k y w t, (encNat v).length ≤ (encNat p).length := by
    intro v hv
    rcases Nat.eq_zero_or_pos p with hp0 | hpos
    · simp only [lineMod, hp0, ↓reduceIte, List.mem_replicate] at hv
      rw [hv.2]; exact Nat.zero_le _
    · simp only [lineMod, hpos.ne', ↓reduceIte, List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact length_encNat_mono (Nat.mod_lt _ hpos).le
  exact (length_encList_le encNat _ hmem_le).trans (Nat.mul_le_mul_right _ hline_len.le)

private theorem coreStepCapped_inv_preserve {I : Type} (C : I → LayeredCircuit)
    (inst : Instance I) {wBound bPt bElem : ℕ}
    (hW : ∀ r ≤ (C inst.index).depth, (C inst.index).width r ≤ wBound)
    {s : CoreState} {msg : List Bool}
    (hMsgL : (encNatList ((Decoder.list Decoder.nat).decode msg)).length ≤ bPt)
    (hMsgN : (encNat (Decoder.nat.decode msg)).length ≤ bElem)
    (hPtBound : wBound * (2 * (encNat inst.modulus).length + 1) ≤ bPt)
    (hinv : s.remaining ≤ (C inst.index).depth ∧ (encNatList s.point).length ≤ bPt ∧
      s.challenges.length ≤ 2 * wBound ∧ ∀ v ∈ s.challenges, (encNat v).length ≤ bElem) :
    let s' := coreStepCapped C inst s msg
    s'.remaining ≤ (C inst.index).depth ∧ (encNatList s'.point).length ≤ bPt ∧
      s'.challenges.length ≤ 2 * wBound ∧ ∀ v ∈ s'.challenges, (encNat v).length ≤ bElem := by
  refine ⟨coreStepCapped_remaining_le C inst hinv.1 msg, ?_, ?_, ?_⟩
  all_goals unfold coreStepCapped; dsimp only; split_ifs with h1 h2 h3 h4
  · exact hMsgL
  · exact hinv.2.1
  · exact hinv.2.1
  · exact hinv.2.1
  · exact (length_encNatList_lineMod_le inst.modulus _ _ _ _).trans
      ((Nat.mul_le_mul_right _ (hW _ (Nat.min_le_right _ _))).trans hPtBound)
  · exact Nat.zero_le _
  · exact hinv.2.2.1
  · exact hinv.2.2.1
  · have hkw := hW _ (Nat.min_le_right (s.remaining - 1) (C inst.index).depth)
    simp only [List.length_append, List.length_singleton]; omega
  · exact Nat.zero_le _
  · intro _ h; exact absurd h List.not_mem_nil
  · exact hinv.2.2.2
  · exact hinv.2.2.2
  · intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hinv.2.2.2 v hv
    · exact hMsgN
  · intro _ h; exact absurd h List.not_mem_nil

private theorem encCoreState_length_of_inv {d wB bPt bElem : ℕ} {s : CoreState}
    (h1 : s.remaining ≤ d) (h2 : (encNatList s.point).length ≤ bPt)
    (h3 : s.challenges.length ≤ 2 * wB) (h4 : ∀ v ∈ s.challenges, (encNat v).length ≤ bElem) :
    (encCoreState s).length ≤
      2 * (encNat d).length + 2 * bPt + 2 * (2 * wB * (2 * bElem + 1)) + 16 := by
  have hrem := length_encNat_mono h1
  have hch : (encNatList s.challenges).length ≤ 2 * wB * (2 * bElem + 1) :=
    (length_encList_le encNat s.challenges h4).trans (Nat.mul_le_mul_right _ h3)
  simp only [encCoreState_apply, length_encProd, encBool_apply, List.length_singleton]
  omega

private theorem computableInPolyTime_coreStateOfHistory {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (acc : CoreWidthAccess encI C) :
    ComputableInPolyTime (fun p : Instance I × Interaction.History => coreStateOfHistory C p.1 p.2)
      (encProd (encInstance I encI) (encList (encProd encBits encBits))) encCoreState := by
  let encHist := encList (encProd encBits encBits)
  let encIn := encProd (encInstance I encI) encHist
  obtain ⟨pW, hpW, hmW, hWle⟩ := acc.width_le_poly
  obtain ⟨pL, hpL, hmL, hLle⟩ :=
    exists_mono_poly ((Decoder.list Decoder.nat).computableInPolyTime.polyBounded_length)
  obtain ⟨pN, hpN, hmN, hNle⟩ :=
    exists_mono_poly (Decoder.nat.computableInPolyTime.polyBounded_length)
  let bElem (p : Instance I × Interaction.History) : ℕ :=
    (encNat p.1.modulus).length + pN (encHist p.2).length
  let bPt (p : Instance I × Interaction.History) : ℕ :=
    pL (encHist p.2).length + pW (encI p.1.index).length * (2 * (encNat p.1.modulus).length + 1)
  let inv (p : Instance I × Interaction.History) (s : CoreState) : Prop :=
    s.remaining ≤ (C p.1.index).depth ∧ (encNatList s.point).length ≤ bPt p ∧
      s.challenges.length ≤ 2 * pW (encI p.1.index).length ∧
      ∀ v ∈ s.challenges, (encNat v).length ≤ bElem p
  have hstep : ComputableInPolyTime
      (fun u : (Instance I × CoreState) × (List Bool × List Bool) =>
        let ⟨⟨inst, s⟩, pair⟩ := u; coreStepCapped C inst s pair.1)
      (encProd (encProd (encInstance I encI) encCoreState) (encProd encBits encBits))
      encCoreState :=
    (computableInPolyTime_coreStepCapped acc).comp
      ((fst _ _).prod ((fst encBits encBits).comp (snd _ _)))
  have hfold := foldlWith_inv (encA := encProd encBits encBits) (encL := encHist)
    (step := fun inst s pair => coreStepCapped C inst s pair.1)
    (fst (encInstance I encI) encHist) (snd (encInstance I encI) encHist) (const coreInit) hstep inv
    (fun _ => ⟨Nat.zero_le _, by simp [coreInit], Nat.zero_le _,
      fun _ h => absurd h List.not_mem_nil⟩)
    (fun p s pair hmem hinv => by
      have hmlen : pair.1.length ≤ (encHist p.2).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encProd encBits encBits)
          (encL := encHist) p.2 pair hmem
        enc_len at h1 ⊢
      exact coreStepCapped_inv_preserve C p.1 (hWle p.1.index)
        ((hLle pair.1).trans ((hmL hmlen).trans (Nat.le_add_right _ _)))
        ((hNle pair.1).trans ((hmN hmlen).trans (Nat.le_add_left _ _)))
        (Nat.le_add_left _ _) hinv)
    (size := fun p => 2 * (encNat (C p.1.index).depth).length + 2 * bPt p +
      2 * (2 * pW (encI p.1.index).length * (2 * bElem p + 1)) + 16)
    (by
      have hIdx (p : Instance I × Interaction.History) :
          (encI p.1.index).length ≤ (encIn p).length := by
        enc_len [encIn, encInstance_apply, encInstanceFields]
      have hD' : PolyBounded (fun p : Instance I × Interaction.History => (encIn p).length)
          (fun p => (encNat (C p.1.index).depth).length) :=
        acc.depth.polyBounded_length.comp
          (g := fun p : Instance I × Interaction.History => p.1.index)
          (PolyBounded.self.mono hIdx)
      have hMod (p : Instance I × Interaction.History) :
          (encNat p.1.modulus).length ≤ (encIn p).length := by
        enc_len [encIn, encInstance_apply, encInstanceFields]
      have hHB (p : Instance I × Interaction.History) :
          (encHist p.2).length ≤ (encIn p).length := by enc_len [encIn]
      growth_poly [hD', hIdx, hMod, hHB])
    (fun _ _ hinv => encCoreState_length_of_inv hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2)
  exact hfold.of_enc_eq fun p => congrArg encCoreState (coreStateOfHistory_eq_capped C p.1 p.2)

/-! #### Native `ComputableInO` certificates for table evaluation -/

private theorem length_encNat_max_one (p : ℕ) :
    (encNat (max p 1)).length ≤ (encNat p).length + 1 := by
  by_cases h : p = 0
  · simp [h]
  · rw [max_eq_left (Nat.pos_of_ne_zero h)]; omega

private structure InitTableQuery where
  modulus : ℕ
  width : ℕ
  input : List ℕ

private enc_structure encInitTableQuery : InitTableQuery where
  modulus : encNat,
  width : encUnary,
  input : encNatList

private def initLayerTableBody (u : ℕ × (InitTableQuery × List ℕ)) : InitTableQuery × List ℕ :=
  let ⟨idx, ⟨q, acc⟩⟩ := u
  (q, acc ++ [q.input.getD idx 0 % max q.modulus 1])

private theorem initLayerTableBody_run (q : InitTableQuery) (j : ℕ) :
    IndexFold.run initLayerTableBody j (q, []) =
      (j, (q, (List.range j).map fun idx => q.input.getD idx 0 % max q.modulus 1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [IndexFold.run_succ, IndexFold.step, ih, initLayerTableBody, List.range_succ,
      List.map_append, List.map_singleton]

private theorem computableInPolyTime_initLayerTableBody :
    ComputableInPolyTime initLayerTableBody
      (encProd encNat (encProd encInitTableQuery encNatList))
      (encProd encInitTableQuery encNatList) := by
  have hj := fst encNat (encProd encInitTableQuery encNatList)
  have hpair := snd encNat (encProd encInitTableQuery encNatList)
  have hq := (fst encInitTableQuery encNatList).comp hpair
  have hacc := (snd encInitTableQuery encNatList).comp hpair
  have hval := binary_mod' (listGetD_binary_nat (encInitTableQuery_input_polyTime hq) hj)
    (binary_max' (encInitTableQuery_modulus_polyTime hq) (const 1))
  exact hq.prod ((listAppend encNat).comp (hacc.prod ((cons encNat).comp (hval.prod (const [])))))

private theorem initLayerTableBody_acc_len (q : InitTableQuery) (j : ℕ) (hj : j ≤ 2 ^ q.width) :
    (encProd encInitTableQuery encNatList (IndexFold.run initLayerTableBody j (q, [])).2).length ≤
      2 * (encInitTableQuery q).length + 1 +
        2 ^ q.width * (2 * ((encNat q.modulus).length + 1) + 1) := by
  rw [initLayerTableBody_run q j]
  have hlt : ∀ v ∈ (List.range j).map (fun idx => q.input.getD idx 0 % max q.modulus 1),
      (encNat v).length ≤ (encNat q.modulus).length + 1 := by
    intro v hv; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact (length_encNat_mono (Nat.mod_lt _ (by omega)).le).trans (length_encNat_max_one _)
  have hll : (encNatList ((List.range j).map
      (fun idx => q.input.getD idx 0 % max q.modulus 1))).length ≤
      2 ^ q.width * (2 * ((encNat q.modulus).length + 1) + 1) := by
    have h1 := length_encList_le encNat _ hlt
    simpa only [List.length_map, List.length_range] using
      h1.trans (Nat.mul_le_mul_right _ (by simpa using hj))
  simp only [length_encProd]; omega

private theorem exists_cert_initLayerTable :
    ∃ (c : NativeCertificate
        (fun q : InitTableQuery => initLayerTable q.modulus q.width q.input)
        encInitTableQuery encNatList)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q, c.time q ≤ P (2 ^ q.width + (encInitTableQuery q).length) ∧
        c.space q ≤ P (2 ^ q.width + (encInitTableQuery q).length) := by
  have hcount_pt : ComputableInPolyTime (fun q : InitTableQuery => 2 ^ q.width)
      encInitTableQuery encNat :=
    binary_two_pow.comp (encInitTableQuery_width_polyTime id')
  have hinit_pt : ComputableInPolyTime (fun q : InitTableQuery => (q, ([] : List ℕ)))
      encInitTableQuery (encProd encInitTableQuery encNatList) := id'.prod (const [])
  obtain ⟨pCb, hpCb, hmCb, hbCb⟩ := exists_mono_poly_cert computableInPolyTime_initLayerTableBody
  let B (q : InitTableQuery) : ℕ :=
    2 * (encInitTableQuery q).length + 1 +
      2 ^ q.width * (2 * ((encNat q.modulus).length + 1) + 1)
  let S (q : InitTableQuery) : ℕ := 2 * (encNat (2 ^ q.width)).length + 1 + B q
  have hloop := IndexFold.computableInO (NativeCertificate.ofPolyTime hcount_pt)
    (NativeCertificate.ofPolyTime hinit_pt)
    (NativeCertificate.ofPolyTime computableInPolyTime_initLayerTableBody)
    (fun q => pCb (S q)) (fun q => pCb (S q)) B
    (fun q j hj => (hbCb _).1.trans (hmCb (IndexFold.length_run_le _ _ hj
      (initLayerTableBody_acc_len q j hj))))
    (fun q j hj => (hbCb _).2.trans (hmCb (IndexFold.length_run_le _ _ hj
      (initLayerTableBody_acc_len q j hj))))
    initLayerTableBody_acc_len
  have hout : ComputableInO (fun q : InitTableQuery => initLayerTable q.modulus q.width q.input)
      encInitTableQuery encNatList _ _ :=
    ((ComputableInO.snd encInitTableQuery encNatList).comp_linear
      ((ComputableInO.snd encNat (encProd encInitTableQuery encNatList)).comp_linear
        hloop)).of_enc_eq fun q => by
      dsimp only [Function.comp_apply]
      rw [initLayerTableBody_run q (2 ^ q.width), initLayerTable_eq_map]
  let c : NativeCertificate (fun q : InitTableQuery => initLayerTable q.modulus q.width q.input)
      encInitTableQuery encNatList := ⟨_, _, hout⟩
  let sz (q : InitTableQuery) : ℕ := 2 ^ q.width + (encInitTableQuery q).length
  have hpb : PolyBounded sz (fun q => c.time q + c.space q) := by
    dsimp only [c, S, B]
    have hpow : PolyBounded sz (fun q => 2 ^ q.width) :=
      PolyBounded.self.mono fun _ => Nat.le_add_right _ _
    have hL : PolyBounded sz (fun q => (encInitTableQuery q).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    have h1 := (NativeCertificate.ofPolyTime_isPolynomial hcount_pt).1.comp hL
    have h2 := (NativeCertificate.ofPolyTime_isPolynomial hcount_pt).2.comp hL
    have h3 := (NativeCertificate.ofPolyTime_isPolynomial hinit_pt).1.comp hL
    have h4 := (NativeCertificate.ofPolyTime_isPolynomial hinit_pt).2.comp hL
    have hm (q : InitTableQuery) : (encNat q.modulus).length ≤ (encInitTableQuery q).length := by
      enc_len [encInitTableQuery_apply, encInitTableQueryFields]
    have hcnt (q : InitTableQuery) : (encNat (2 ^ q.width)).length ≤ 2 ^ q.width + 1 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        (Nat.size_le_self _).trans (Nat.le_succ _)
    growth_poly [hpow, hL, h1, h2, h3, h4, hm, hcnt]
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  dsimp only [sz] at hle
  exact ⟨c, P, hP, hmP, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

private theorem gatePairTermQuery_polyTime {I : Type} {encI : I ↪ List Bool} (g : Gate) :
    ComputableInPolyTime
      (fun u : GateEvalQuery I × ℕ =>
        (⟨u.1.index, g, u.1.layer, u.1.outGate, binaryWord u.1.kIn (u.2 / 2 ^ u.1.kIn),
          binaryWord u.1.kIn (u.2 % 2 ^ u.1.kIn)⟩ : WiringQuery I))
      (encProd (encGateEvalQuery I encI) encNat) (encWiringQuery I encI encNat) := by
  have hq := fst (encGateEvalQuery I encI) encNat
  have ht := snd (encGateEvalQuery I encI) encNat
  have hk := encGateEvalQuery_kIn_polyTime I encI hq
  have hn := binary_two_pow.comp hk
  exact encWiringQuery_mk_polyTime I encI encNat (encGateEvalQuery_index_polyTime I encI hq)
    (const g) (encGateEvalQuery_layer_polyTime I encI hq)
    (encGateEvalQuery_outGate_polyTime I encI hq)
    (binaryWord_polyTime hk (binary_div' ht hn)) (binaryWord_polyTime hk (binary_mod' ht hn))

private theorem gatePairTermPost_polyTime {I : Type} {encI : I ↪ List Bool} :
    ComputableInPolyTime
      (fun u : (GateEvalQuery I × ℕ) × (Bool × Bool) =>
        let ⟨⟨q, t⟩, ⟨bAdd, bMul⟩⟩ := u
        let n := 2 ^ q.kIn; let m := max q.modulus 1
        let wb := q.prevTable.getD (t / n) 0; let wc := q.prevTable.getD (t % n) 0
        ((if bAdd then (wb + wc) % m else 0) + (if bMul then (wb * wc) % m else 0)) % m)
      (encProd (encProd (encGateEvalQuery I encI) encNat) (encProd encBool encBool)) encNat := by
  let encIn := encProd (encGateEvalQuery I encI) encNat
  have hu1 := fst encIn (encProd encBool encBool)
  have hu2 := snd encIn (encProd encBool encBool)
  have hq := (fst (encGateEvalQuery I encI) encNat).comp hu1
  have ht := (snd (encGateEvalQuery I encI) encNat).comp hu1
  have hn := binary_two_pow.comp (encGateEvalQuery_kIn_polyTime I encI hq)
  have hm := binary_max' (encGateEvalQuery_modulus_polyTime I encI hq) (const 1)
  have htab := encGateEvalQuery_prevTable_polyTime I encI hq
  have hwb := listGetD_binary_nat htab (binary_div' ht hn)
  have hwc := listGetD_binary_nat htab (binary_mod' ht hn)
  exact binary_mod' (binary_add'
    (ite' ((fst encBool encBool).comp hu2) (binary_mod' (binary_add' hwb hwc) hm) (const 0))
    (ite' ((snd encBool encBool).comp hu2) (binary_mod' (binary_mul' hwb hwc) hm) (const 0))) hm

private theorem exists_cert_gatePairTerm {I : Type} {encI : I ↪ List Bool}
    {wiring : WiringQuery I → Bool} (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    ∃ (c : NativeCertificate (fun u : GateEvalQuery I × ℕ => gatePairTerm wiring u.1 u.2)
        (encProd (encGateEvalQuery I encI) encNat) encNat)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ u, c.time u ≤ P (W u.1.index + u.1.layer +
          (encProd (encGateEvalQuery I encI) encNat u).length) ∧
        c.space u ≤ P (W u.1.index + u.1.layer +
          (encProd (encGateEvalQuery I encI) encNat u).length) := by
  let encIn := encProd (encGateEvalQuery I encI) encNat
  have hqAdd_pt := gatePairTermQuery_polyTime (I := I) (encI := encI) .add
  have hqMul_pt := gatePairTermQuery_polyTime (I := I) (encI := encI) .mul
  have hpost_pt := gatePairTermPost_polyTime (I := I) (encI := encI)
  let cTerm : NativeCertificate (fun u : GateEvalQuery I × ℕ => gatePairTerm wiring u.1 u.2)
      encIn encNat :=
    ((NativeCertificate.ofPolyTime hpost_pt).comp
      ((NativeCertificate.ofPolyTime (id' (encIn := encIn))).prod
        ((cw.comp (NativeCertificate.ofPolyTime hqAdd_pt)).prod
          (cw.comp (NativeCertificate.ofPolyTime hqMul_pt))))).congr fun _ => rfl
  obtain ⟨pA, hpA, hmA, hbA⟩ := exists_mono_poly_cert hqAdd_pt
  obtain ⟨pM, hpM, hmM, hbM⟩ := exists_mono_poly_cert hqMul_pt
  obtain ⟨pP, hpP, hmP, hbP⟩ := exists_mono_poly_cert hpost_pt
  obtain ⟨pI, hpI, hmI, hbI⟩ := exists_mono_poly_cert (id' (encIn := encIn))
  obtain ⟨pLA, hpLA, hmLA, hbLA⟩ := exists_mono_poly hqAdd_pt.polyBounded_length
  obtain ⟨pLM, hpLM, hmLM, hbLM⟩ := exists_mono_poly hqMul_pt.polyBounded_length
  let B (u : GateEvalQuery I × ℕ) : ℕ :=
    let L := (encIn u).length
    pI L + pA L + pM L + pP (2 * L + 5) +
      pw (W u.1.index + u.1.layer + pLA L) + pw (W u.1.index + u.1.layer + pLM L)
  have hleB (u : GateEvalQuery I × ℕ) : cTerm.time u ≤ B u ∧ cTerm.space u ≤ B u := by
    let bPair : Bool × Bool :=
      (wiring ⟨u.1.index, .add, u.1.layer, u.1.outGate, binaryWord u.1.kIn (u.2 / 2 ^ u.1.kIn),
          binaryWord u.1.kIn (u.2 % 2 ^ u.1.kIn)⟩,
        wiring ⟨u.1.index, .mul, u.1.layer, u.1.outGate, binaryWord u.1.kIn (u.2 / 2 ^ u.1.kIn),
          binaryWord u.1.kIn (u.2 % 2 ^ u.1.kIn)⟩)
    have hsp : (encProd encIn (encProd encBool encBool) (u, bPair)).length ≤
        2 * (encIn u).length + 5 := by
      simp only [length_encProd, encBool_apply, List.length_singleton]
      omega
    have h4 := (hbP (u, bPair)).imp (·.trans (hmP hsp)) (·.trans (hmP hsp))
    have h5 := (hcw ⟨u.1.index, .add, u.1.layer, u.1.outGate,
        binaryWord u.1.kIn (u.2 / 2 ^ u.1.kIn), binaryWord u.1.kIn (u.2 % 2 ^ u.1.kIn)⟩).imp
      (·.trans (hmw (Nat.add_le_add_left (hbLA u) _)))
      (·.trans (hmw (Nat.add_le_add_left (hbLA u) _)))
    have h6 := (hcw ⟨u.1.index, .mul, u.1.layer, u.1.outGate,
        binaryWord u.1.kIn (u.2 / 2 ^ u.1.kIn), binaryWord u.1.kIn (u.2 % 2 ^ u.1.kIn)⟩).imp
      (·.trans (hmw (Nat.add_le_add_left (hbLM u) _)))
      (·.trans (hmw (Nat.add_le_add_left (hbLM u) _)))
    have h1 := hbI u
    have h2 := hbA u
    have h3 := hbM u
    dsimp only [encIn, bPair] at h1 h2 h3 h4 h5 h6
    dsimp only [cTerm, NativeCertificate.congr, NativeCertificate.comp, NativeCertificate.prod,
      Function.comp_apply, B, encIn]
    exact ⟨by omega, by omega⟩
  let sz (u : GateEvalQuery I × ℕ) : ℕ := W u.1.index + u.1.layer + (encIn u).length
  have hpb : PolyBounded sz (fun u => B u) := by
    have hL : PolyBounded sz (fun u => (encIn u).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    have hW : PolyBounded sz (fun u => W u.1.index + u.1.layer) :=
      PolyBounded.self.mono fun _ => Nat.le_add_right _ _
    dsimp only [B]
    growth_poly [hL, hW]
  obtain ⟨P, hP, hmP, hPle⟩ := exists_mono_poly hpb
  exact ⟨cTerm, P, hP, hmP, fun u =>
    ⟨(hleB u).1.trans (hPle u), (hleB u).2.trans (hPle u)⟩⟩

private theorem exists_cert_evalGateMod {I : Type} {encI : I ↪ List Bool}
    {wiring : WiringQuery I → Bool} (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    ∃ (c : NativeCertificate (evalGateMod wiring) (encGateEvalQuery I encI) encNat)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q, c.time q ≤ P (2 ^ q.kIn + W q.index + q.layer + (encGateEvalQuery I encI q).length) ∧
        c.space q ≤ P (2 ^ q.kIn + W q.index + q.layer + (encGateEvalQuery I encI q).length) := by
  let encQ := encGateEvalQuery I encI
  obtain ⟨cTerm, pT, hpT, hmT, hbT⟩ := exists_cert_gatePairTerm W cw hpw hmw hcw
  have hmod_pt : ComputableInPolyTime (fun q : GateEvalQuery I => max q.modulus 1) encQ encNat :=
    binary_max' (encGateEvalQuery_modulus_polyTime I encI id') (const 1)
  have hcnt_pt : ComputableInPolyTime (fun q : GateEvalQuery I => 2 ^ q.kIn * 2 ^ q.kIn)
      encQ encNat :=
    binary_mul' (binary_two_pow.comp (encGateEvalQuery_kIn_polyTime I encI id'))
      (binary_two_pow.comp (encGateEvalQuery_kIn_polyTime I encI id'))
  let R (q : GateEvalQuery I) : ℕ :=
    pT (W q.index + q.layer + 2 * (encQ q).length + 1 + (encNat (2 ^ q.kIn * 2 ^ q.kIn)).length)
  have hbd (q : GateEvalQuery I) (t : ℕ) (ht : t < 2 ^ q.kIn * 2 ^ q.kIn) :
      cTerm.time (q, t) ≤ R q ∧ cTerm.space (q, t) ≤ R q := by
    have hsl : (encProd (encGateEvalQuery I encI) encNat (q, t)).length ≤
        2 * (encQ q).length + 1 + (encNat (2 ^ q.kIn * 2 ^ q.kIn)).length := by
      simp only [length_encProd, encQ]; have := length_encNat_mono ht.le; omega
    have hle_arg : W q.index + q.layer + (encProd (encGateEvalQuery I encI) encNat (q, t)).length ≤
        W q.index + q.layer + 2 * (encQ q).length + 1 +
          (encNat (2 ^ q.kIn * 2 ^ q.kIn)).length := by omega
    exact ⟨(hbT (q, t)).1.trans (hmT hle_arg), (hbT (q, t)).2.trans (hmT hle_arg)⟩
  obtain ⟨a, d, hev⟩ := exists_computableInO_modSum hmod_pt hcnt_pt cTerm (fun _ => by omega)
    (fun q t _ => by unfold gatePairTerm; exact Nat.mod_lt _ (by omega)) R R
    (fun q t ht => (hbd q t ht).1) (fun q t ht => (hbd q t ht).2)
  let c : NativeCertificate (evalGateMod wiring) (encGateEvalQuery I encI) encNat := ⟨_, _, hev⟩
  let sz (q : GateEvalQuery I) : ℕ :=
    2 ^ q.kIn + W q.index + q.layer + (encGateEvalQuery I encI q).length
  have hpb : PolyBounded sz (fun q => c.time q + c.space q) := by
    dsimp only [c, R, encQ]
    have hpow : PolyBounded sz (fun q => 2 ^ q.kIn) :=
      PolyBounded.self.mono fun _ =>
        (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hWL : PolyBounded sz (fun q => W q.index + q.layer) :=
      PolyBounded.self.mono fun q =>
        (Nat.add_le_add_right (Nat.le_add_left (W q.index) (2 ^ q.kIn)) q.layer).trans
          (Nat.le_add_right _ _)
    have hL : PolyBounded sz (fun q => (encGateEvalQuery I encI q).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    have hcnt (q : GateEvalQuery I) : (encNat (2 ^ q.kIn * 2 ^ q.kIn)).length ≤
        2 ^ q.kIn * 2 ^ q.kIn + 1 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        (Nat.size_le_self _).trans (Nat.le_succ _)
    growth_poly [hpow, hWL, hL, hcnt]
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  dsimp only [sz] at hle
  exact ⟨c, P, hP, hmP, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

private structure StepLayerQuery (I : Type) where
  index : I
  layer : ℕ
  modulus : ℕ
  prevTable : List ℕ

private enc_structure encStepLayerQuery (I : Type) (encI : I ↪ List Bool) :
    StepLayerQuery I where
  index : encI,
  layer : encNat,
  modulus : encNat,
  prevTable : encNatList

private def stepLayerTableCapped {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : StepLayerQuery I) : List ℕ :=
  let kIn := (C q.index).width (min q.layer (C q.index).depth)
  let kOut := (C q.index).width (min (q.layer + 1) (C q.index).depth)
  (List.range (2 ^ kOut)).map fun aIdx =>
    evalGateMod wiring ⟨q.index, q.layer, kIn, q.modulus, q.prevTable, binaryWord kOut aIdx⟩

private theorem stepLayerTableCapped_eq {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : StepLayerQuery I) (hq : q.layer < (C q.index).depth) :
    stepLayerTableCapped C wiring q =
      stepLayerTable C wiring q.index q.layer q.modulus q.prevTable := by
  rw [stepLayerTable_eq_map, stepLayerTableCapped, Nat.min_eq_left hq.le,
    Nat.min_eq_left (by omega : q.layer + 1 ≤ (C q.index).depth)]

private def stepLayerMkGQ {I : Type} (C : I → LayeredCircuit)
    (u : ℕ × (StepLayerQuery I × List ℕ)) : GateEvalQuery I :=
  let ⟨aIdx, ⟨q, _⟩⟩ := u
  let kIn := (C q.index).width (min q.layer (C q.index).depth)
  let kOut := (C q.index).width (min (q.layer + 1) (C q.index).depth)
  ⟨q.index, q.layer, kIn, q.modulus, q.prevTable, binaryWord kOut aIdx⟩

private def stepLayerBody {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (u : ℕ × (StepLayerQuery I × List ℕ)) : StepLayerQuery I × List ℕ :=
  let ⟨_, ⟨q, tbl⟩⟩ := u
  (q, tbl ++ [evalGateMod wiring (stepLayerMkGQ C u)])

private theorem stepLayerBody_run {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : StepLayerQuery I) (j : ℕ) :
    IndexFold.run (stepLayerBody C wiring) j (q, []) =
      (j, (q, (List.range j).map fun aIdx =>
        evalGateMod wiring (stepLayerMkGQ C (aIdx, (q, []))))) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [IndexFold.run_succ, IndexFold.step, ih, stepLayerBody, stepLayerMkGQ,
      List.range_succ, List.map_append, List.map_singleton]

private theorem stepLayerMkGQ_polyTime {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (acc : CoreWidthAccess encI C) :
    ComputableInPolyTime (stepLayerMkGQ C)
      (encProd encNat (encProd (encStepLayerQuery I encI) encNatList))
      (encGateEvalQuery I encI) := by
  let encQ := encStepLayerQuery I encI
  let encAcc := encProd encQ encNatList
  have hj := fst encNat encAcc
  have hq := (fst encQ encNatList).comp (snd encNat encAcc)
  have hidx := encStepLayerQuery_index_polyTime I encI hq
  have hlay := encStepLayerQuery_layer_polyTime I encI hq
  have hkIn := acc.widthCapped.comp (hidx.prod hlay)
  have hkOut := acc.widthCapped.comp (hidx.prod (binary_add' hlay (const 1)))
  exact encGateEvalQuery_mk_polyTime I encI hidx hlay hkIn
    (encStepLayerQuery_modulus_polyTime I encI hq)
    (encStepLayerQuery_prevTable_polyTime I encI hq) (binaryWord_polyTime hkOut hj)

private theorem stepLayerBody_acc_len {I : Type} {encI : I ↪ List Bool} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : StepLayerQuery I) (j : ℕ)
    (hj : j ≤ 2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth)) :
    (encProd (encStepLayerQuery I encI) encNatList
        (IndexFold.run (stepLayerBody C wiring) j (q, [])).2).length ≤
      2 * (encStepLayerQuery I encI q).length + 1 +
        2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) *
          (2 * ((encNat q.modulus).length + 1) + 1) := by
  rw [stepLayerBody_run C wiring q j]
  have hlt : ∀ v ∈ (List.range j).map
      (fun aIdx => evalGateMod wiring (stepLayerMkGQ C (aIdx, (q, [])))),
      (encNat v).length ≤ (encNat q.modulus).length + 1 := by
    intro v hv; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact (length_encNat_mono (evalGateMod_lt wiring _).le).trans (length_encNat_max_one _)
  have hll : (encNatList ((List.range j).map
      (fun aIdx => evalGateMod wiring (stepLayerMkGQ C (aIdx, (q, [])))))).length ≤
      2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) *
        (2 * ((encNat q.modulus).length + 1) + 1) :=
    (length_encList_le encNat _ hlt).trans (by
      simp only [List.length_map, List.length_range]; exact Nat.mul_le_mul_right _ hj)
  simp only [length_encProd]; omega

private theorem snocPair_polyTime {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => let ⟨⟨a, xs⟩, v⟩ := p; (a, xs ++ [v]))
      (encProd (encProd encA encNatList) encNat) (encProd encA encNatList) :=
  ((fst encA encNatList).comp (fst (encProd encA encNatList) encNat)).prod
    ((listAppend encNat).comp
      (((snd encA encNatList).comp (fst (encProd encA encNatList) encNat)).prod
        ((cons encNat).comp ((snd (encProd encA encNatList) encNat).prod (const [])))))

private theorem stepLayerBody_polyBounded_R {I : Type} {encI : I ↪ List Bool}
    (C : I → LayeredCircuit) (W : I → ℕ) {pR pM pML pG pS : ℕ → ℕ}
    (hpR : Cslib.PolynomiallyBounded pR) (hpM : Cslib.PolynomiallyBounded pM)
    (hpML : Cslib.PolynomiallyBounded pML) (hpG : Cslib.PolynomiallyBounded pG)
    (hpS : Cslib.PolynomiallyBounded pS) :
    let encQ := encStepLayerQuery I encI
    let B (q : StepLayerQuery I) : ℕ :=
      2 * (encQ q).length + 1 +
        2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) *
          (2 * ((encNat q.modulus).length + 1) + 1)
    let S (q : StepLayerQuery I) : ℕ :=
      2 * (encNat (2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth))).length + 1 + B q
    PolyBounded
      (fun q : StepLayerQuery I =>
        2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) +
          2 ^ (C q.index).width (min q.layer (C q.index).depth) +
          W q.index + q.layer + (encQ q).length)
      (fun q : StepLayerQuery I =>
        pR (S q) + pM (S q) +
          pG (2 ^ (C q.index).width (min q.layer (C q.index).depth) +
            W q.index + q.layer + pML (S q)) +
          pS (2 * B q + 1 + ((encNat q.modulus).length + 1))) := by
  intro encQ B S
  let sz (q : StepLayerQuery I) : ℕ :=
    2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) +
      2 ^ (C q.index).width (min q.layer (C q.index).depth) +
      W q.index + q.layer + (encQ q).length
  dsimp only [S, B]
  have hpo : PolyBounded sz (fun q =>
      2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth)) :=
    PolyBounded.self.mono fun _ => (Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hpi : PolyBounded sz (fun q => 2 ^ (C q.index).width (min q.layer (C q.index).depth)) :=
    PolyBounded.self.mono fun _ => (Nat.le_add_left _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hW : PolyBounded sz (fun q => W q.index) :=
    PolyBounded.self.mono fun _ =>
      (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hLay : PolyBounded sz (fun q => q.layer) :=
    PolyBounded.self.mono fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hL : PolyBounded sz (fun q => (encQ q).length) :=
    PolyBounded.self.mono fun _ => Nat.le_add_left _ _
  have hm (q : StepLayerQuery I) : (encNat q.modulus).length ≤ (encQ q).length := by
    enc_len [encQ, encStepLayerQuery_apply, encStepLayerQueryFields]
  have hcnt (q : StepLayerQuery I) :
      (encNat (2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth))).length ≤
        2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) + 1 := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using
      (Nat.size_le_self _).trans (Nat.le_succ _)
  growth_poly [hpo, hpi, hW, hLay, hL, hm, hcnt]

private theorem exists_cert_stepLayerBody {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool}
    (acc : CoreWidthAccess encI C) (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    let encQ := encStepLayerQuery I encI
    let encAcc := encProd encQ encNatList
    ∃ (cb : NativeCertificate (stepLayerBody C wiring) (encProd encNat encAcc) encAcc)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q j, j ≤ 2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) →
        let kIn := (C q.index).width (min q.layer (C q.index).depth)
        let kOut := (C q.index).width (min (q.layer + 1) (C q.index).depth)
        let sz := 2 ^ kOut + 2 ^ kIn + W q.index + q.layer + (encQ q).length
        cb.time (IndexFold.run (stepLayerBody C wiring) j (q, [])) ≤ P sz ∧
          cb.space (IndexFold.run (stepLayerBody C wiring) j (q, [])) ≤ P sz := by
  intro encQ encAcc
  let encSt := encProd encNat encAcc
  obtain ⟨cGate, pG, hpG, hmG, hbG⟩ := exists_cert_evalGateMod W cw hpw hmw hcw
  have hmk_pt := stepLayerMkGQ_polyTime acc
  have hsnoc_pt := snocPair_polyTime encQ
  let cb : NativeCertificate (stepLayerBody C wiring) encSt encAcc :=
    ((NativeCertificate.ofPolyTime hsnoc_pt).comp
      ((NativeCertificate.ofPolyTime (snd encNat encAcc)).prod
        (cGate.comp (NativeCertificate.ofPolyTime hmk_pt)))).congr fun _ => rfl
  obtain ⟨pM, hpM, hmM, hbM⟩ := exists_mono_poly_cert hmk_pt
  obtain ⟨pML, hpML, hmML, hbML⟩ := exists_mono_poly hmk_pt.polyBounded_length
  obtain ⟨pS, hpS, hmS, hbS⟩ := exists_mono_poly_cert hsnoc_pt
  obtain ⟨pR, hpR, hmR, hbR⟩ := exists_mono_poly_cert (snd encNat encAcc)
  let B (q : StepLayerQuery I) : ℕ :=
    2 * (encQ q).length + 1 +
      2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) *
        (2 * ((encNat q.modulus).length + 1) + 1)
  let S (q : StepLayerQuery I) : ℕ :=
    2 * (encNat (2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth))).length + 1 + B q
  let R (q : StepLayerQuery I) : ℕ :=
    pR (S q) + pM (S q) +
      pG (2 ^ (C q.index).width (min q.layer (C q.index).depth) + W q.index + q.layer + pML (S q)) +
      pS (2 * B q + 1 + ((encNat q.modulus).length + 1))
  have hcb_b (q : StepLayerQuery I) (j : ℕ)
      (hj : j ≤ 2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth)) :
      cb.time (IndexFold.run (stepLayerBody C wiring) j (q, [])) ≤ R q ∧
        cb.space (IndexFold.run (stepLayerBody C wiring) j (q, [])) ≤ R q := by
    have hacc := stepLayerBody_acc_len (encI := encI) C wiring q j hj
    have hst' : (encSt (IndexFold.run (stepLayerBody C wiring) j (q, []))).length ≤ S q :=
      IndexFold.length_run_le (stepLayerBody C wiring) (q, []) hj hacc
    have hval_le : (encNat (evalGateMod wiring
        (stepLayerMkGQ C (IndexFold.run (stepLayerBody C wiring) j (q, []))))).length ≤
        (encNat q.modulus).length + 1 := by
      rw [stepLayerBody_run C wiring q j]
      exact (length_encNat_mono (evalGateMod_lt wiring _).le).trans (length_encNat_max_one _)
    have hpair_le : (encProd encAcc encNat
        ((IndexFold.run (stepLayerBody C wiring) j (q, [])).2,
          evalGateMod wiring
            (stepLayerMkGQ C (IndexFold.run (stepLayerBody C wiring) j (q, []))))).length ≤
        2 * B q + 1 + ((encNat q.modulus).length + 1) := by
      rw [length_encProd]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hacc) 1) hval_le
    have h1 := (hbR _).imp (·.trans (hmR hst')) (·.trans (hmR hst'))
    have h2 := (hbM _).imp (·.trans (hmM hst')) (·.trans (hmM hst'))
    have h3 := (hbS _).imp (·.trans (hmS hpair_le)) (·.trans (hmS hpair_le))
    have hgq_len : (encGateEvalQuery I encI (stepLayerMkGQ C
        (IndexFold.run (stepLayerBody C wiring) j (q, [])))).length ≤ pML (S q) :=
      (hbML _).trans (hmML hst')
    have h4 := hbG (stepLayerMkGQ C (IndexFold.run (stepLayerBody C wiring) j (q, [])))
    rw [stepLayerBody_run C wiring q j] at h1 h2 h3 h4 hgq_len ⊢
    dsimp only [stepLayerMkGQ] at h1 h2 h3 h4 hgq_len
    have h4' := h4.imp (·.trans (hmG (Nat.add_le_add_left hgq_len _)))
      (·.trans (hmG (Nat.add_le_add_left hgq_len _)))
    dsimp only [cb, NativeCertificate.congr, NativeCertificate.comp, NativeCertificate.prod,
      Function.comp_apply, stepLayerMkGQ, R]
    exact ⟨by omega, by omega⟩
  obtain ⟨P, hP, hmP, hPle⟩ :=
    exists_mono_poly (stepLayerBody_polyBounded_R (encI := encI) C W hpR hpM hpML hpG hpS)
  exact ⟨cb, P, hP, hmP, fun q j hj =>
    ⟨(hcb_b q j hj).1.trans (hPle q), (hcb_b q j hj).2.trans (hPle q)⟩⟩

private theorem exists_cert_stepLayerTableCapped {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool}
    (acc : CoreWidthAccess encI C) (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    ∃ (c : NativeCertificate (stepLayerTableCapped C wiring) (encStepLayerQuery I encI) encNatList)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q, let kIn := (C q.index).width (min q.layer (C q.index).depth)
        let kOut := (C q.index).width (min (q.layer + 1) (C q.index).depth)
        c.time q ≤ P (2 ^ kOut + 2 ^ kIn + W q.index + q.layer +
          (encStepLayerQuery I encI q).length) ∧
        c.space q ≤ P (2 ^ kOut + 2 ^ kIn + W q.index + q.layer +
          (encStepLayerQuery I encI q).length) := by
  let encQ := encStepLayerQuery I encI
  let encAcc := encProd encQ encNatList
  obtain ⟨cb, pB, hpB, hmB, hbB⟩ := exists_cert_stepLayerBody acc W cw hpw hmw hcw
  have hcnt_pt : ComputableInPolyTime
      (fun q : StepLayerQuery I => 2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth))
      encQ encNat :=
    binary_two_pow.comp (acc.widthCapped.comp ((encStepLayerQuery_index_polyTime I encI id').prod
      (binary_add' (encStepLayerQuery_layer_polyTime I encI id') (const 1))))
  have hinit_pt : ComputableInPolyTime (fun q : StepLayerQuery I => (q, ([] : List ℕ)))
      encQ encAcc := id'.prod (const [])
  let sz (q : StepLayerQuery I) : ℕ :=
    2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) +
      2 ^ (C q.index).width (min q.layer (C q.index).depth) +
      W q.index + q.layer + (encQ q).length
  let B (q : StepLayerQuery I) : ℕ :=
    2 * (encQ q).length + 1 +
      2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) *
        (2 * ((encNat q.modulus).length + 1) + 1)
  have hloop := IndexFold.computableInO (NativeCertificate.ofPolyTime hcnt_pt)
    (NativeCertificate.ofPolyTime hinit_pt) cb (fun q => pB (sz q)) (fun q => pB (sz q)) B
    (fun q j hj => (hbB q j hj).1) (fun q j hj => (hbB q j hj).2)
    (fun q j hj => stepLayerBody_acc_len C wiring q j hj)
  have hout : ComputableInO (stepLayerTableCapped C wiring) (encStepLayerQuery I encI) encNatList
      _ _ :=
    ((ComputableInO.snd encQ encNatList).comp_linear
      ((ComputableInO.snd encNat encAcc).comp_linear hloop)).of_enc_eq fun q => by
      dsimp only [Function.comp_apply]
      rw [stepLayerBody_run C wiring q _, stepLayerTableCapped]
      rfl
  let c : NativeCertificate (stepLayerTableCapped C wiring) (encStepLayerQuery I encI) encNatList :=
    ⟨_, _, hout⟩
  have hpb : PolyBounded sz (fun q => c.time q + c.space q) := by
    dsimp only [c, B]
    have hpo : PolyBounded sz (fun q =>
        2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth)) :=
      PolyBounded.self.mono fun _ => (Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    have hL : PolyBounded sz (fun q => (encQ q).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    have h1 := (NativeCertificate.ofPolyTime_isPolynomial hcnt_pt).1.comp hL
    have h2 := (NativeCertificate.ofPolyTime_isPolynomial hcnt_pt).2.comp hL
    have h3 := (NativeCertificate.ofPolyTime_isPolynomial hinit_pt).1.comp hL
    have h4 := (NativeCertificate.ofPolyTime_isPolynomial hinit_pt).2.comp hL
    have hm (q : StepLayerQuery I) : (encNat q.modulus).length ≤ (encQ q).length := by
      enc_len [encQ, encStepLayerQuery_apply, encStepLayerQueryFields]
    have hcnt (q : StepLayerQuery I) :
        (encNat (2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth))).length ≤
          2 ^ (C q.index).width (min (q.layer + 1) (C q.index).depth) + 1 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        (Nat.size_le_self _).trans (Nat.le_succ _)
    growth_poly [hpo, hL, h1, h2, h3, h4, hm, hcnt]
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  dsimp only [sz, encQ] at hle
  exact ⟨c, P, hP, hmP, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

private structure EvalLayerQuery (I : Type) where
  index : I
  modulus : ℕ
  input : List ℕ
  target : ℕ

private enc_structure encEvalLayerQuery (I : Type) (encI : I ↪ List Bool) :
    EvalLayerQuery I where
  index : encI,
  modulus : encNat,
  input : encNatList,
  target : encNat

private def evalLayerTableCapped {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : EvalLayerQuery I) : List ℕ :=
  (IndexFold.run (fun u : ℕ × List ℕ =>
      stepLayerTableCapped C wiring ⟨q.index, u.1, q.modulus, u.2⟩)
    (min q.target (C q.index).depth)
    (initLayerTable q.modulus ((C q.index).width (min 0 (C q.index).depth)) q.input)).2

private theorem evalLayerTableCapped_eq {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : EvalLayerQuery I) (hq : q.target ≤ (C q.index).depth) :
    evalLayerTableCapped C wiring q =
      evalLayerTable C wiring q.index q.modulus q.input q.target := by
  unfold evalLayerTableCapped evalLayerTable
  rw [Nat.min_eq_left hq, Nat.min_eq_left (Nat.zero_le _)]
  have hgen : ∀ j, j ≤ (C q.index).depth →
      (IndexFold.run (fun u : ℕ × List ℕ =>
          stepLayerTableCapped C wiring ⟨q.index, u.1, q.modulus, u.2⟩)
        j (initLayerTable q.modulus ((C q.index).width 0) q.input)).2 =
      (IndexFold.run (fun u : ℕ × List ℕ =>
          stepLayerTable C wiring q.index u.1 q.modulus u.2)
        j (initLayerTable q.modulus ((C q.index).width 0) q.input)).2 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [IndexFold.run_succ, IndexFold.step, IndexFold.run_index, ih (by omega)]
      exact stepLayerTableCapped_eq C wiring ⟨q.index, j, q.modulus, _⟩
        (show j < (C q.index).depth by omega)
  exact hgen q.target hq

private def evalLayerInitFn {I : Type} (C : I → LayeredCircuit) (q : EvalLayerQuery I) :
    EvalLayerQuery I × List ℕ :=
  (q, initLayerTable q.modulus ((C q.index).width (min 0 (C q.index).depth)) q.input)

private def evalLayerBody {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (u : ℕ × (EvalLayerQuery I × List ℕ)) : EvalLayerQuery I × List ℕ :=
  let ⟨r, ⟨q, tbl⟩⟩ := u
  (q, stepLayerTableCapped C wiring ⟨q.index, r, q.modulus, tbl⟩)

private theorem evalLayerBody_run {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : EvalLayerQuery I) (j : ℕ) (hj : j ≤ (C q.index).depth) :
    IndexFold.run (evalLayerBody C wiring) j (evalLayerInitFn C q) =
      (j, (q, evalLayerTable C wiring q.index q.modulus q.input j)) := by
  induction j with
  | zero => simp [evalLayerInitFn, evalLayerTable_zero]
  | succ j ih =>
    rw [IndexFold.run_succ, ih (by omega), evalLayerTable_succ]
    simp only [IndexFold.step, evalLayerBody]
    rw [stepLayerTableCapped_eq C wiring ⟨q.index, j, q.modulus, _⟩
      (show j < (C q.index).depth by omega)]

private theorem evalLayerBody_acc_len {I : Type} {encI : I ↪ List Bool} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : EvalLayerQuery I) (j : ℕ)
    (hj : j ≤ min q.target (C q.index).depth) :
    (encProd (encEvalLayerQuery I encI) encNatList
        (IndexFold.run (evalLayerBody C wiring) j (evalLayerInitFn C q)).2).length ≤
      2 * (encEvalLayerQuery I encI q).length + 1 +
        (C q.index).sizeBound * (2 * ((encNat q.modulus).length + 1) + 1) := by
  have hjD : j ≤ (C q.index).depth := hj.trans (Nat.min_le_right _ _)
  rw [evalLayerBody_run C wiring q j hjD]
  have hlt : ∀ v ∈ evalLayerTable C wiring q.index q.modulus q.input j,
      (encNat v).length ≤ (encNat q.modulus).length + 1 := fun v hv =>
    (length_encNat_mono (mem_evalLayerTable_lt C wiring q.index q.modulus q.input j hv).le).trans
      (length_encNat_max_one _)
  have hll : (encNatList (evalLayerTable C wiring q.index q.modulus q.input j)).length ≤
      (C q.index).sizeBound * (2 * ((encNat q.modulus).length + 1) + 1) :=
    (length_encList_le encNat _ hlt).trans (by
      rw [length_evalLayerTable]
      exact Nat.mul_le_mul_right _ (LayeredCircuit.two_pow_width_le_sizeBound (C q.index) hjD))
  simp only [length_encProd]; omega

private theorem exists_cert_evalLayerInit {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (acc : CoreWidthAccess encI C) :
    ∃ (c : NativeCertificate (evalLayerInitFn C) (encEvalLayerQuery I encI)
          (encProd (encEvalLayerQuery I encI) encNatList))
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q, c.time q ≤ P ((C q.index).sizeBound + (encEvalLayerQuery I encI q).length) ∧
        c.space q ≤ P ((C q.index).sizeBound + (encEvalLayerQuery I encI q).length) := by
  let encQ := encEvalLayerQuery I encI
  obtain ⟨cInit, pIn, hpIn, hmIn, hbIn⟩ := exists_cert_initLayerTable
  have hmkInit_pt : ComputableInPolyTime
      (fun q : EvalLayerQuery I =>
        (⟨q.modulus, (C q.index).width (min 0 (C q.index).depth), q.input⟩ : InitTableQuery))
      encQ encInitTableQuery :=
    encInitTableQuery_mk_polyTime (encEvalLayerQuery_modulus_polyTime I encI id')
      (acc.widthCapped.comp ((encEvalLayerQuery_index_polyTime I encI id').prod (const 0)))
      (encEvalLayerQuery_input_polyTime I encI id')
  let c : NativeCertificate (evalLayerInitFn C) encQ (encProd encQ encNatList) :=
    (NativeCertificate.ofPolyTime (id' (encIn := encQ))).prod
      (cInit.comp (NativeCertificate.ofPolyTime hmkInit_pt))
  obtain ⟨pI, hpI, hmI, hbI⟩ := exists_mono_poly_cert (id' (encIn := encQ))
  obtain ⟨pMI, hpMI, hmMI, hbMI⟩ := exists_mono_poly_cert hmkInit_pt
  obtain ⟨pMIL, hpMIL, hmMIL, hbMIL⟩ := exists_mono_poly hmkInit_pt.polyBounded_length
  let sz (q : EvalLayerQuery I) : ℕ := (C q.index).sizeBound + (encQ q).length
  have hbd (q : EvalLayerQuery I) : c.time q + c.space q ≤
      2 * (pI (encQ q).length + pMI (encQ q).length +
        pIn ((C q.index).sizeBound + pMIL (encQ q).length)) := by
    have h0 := hbIn ⟨q.modulus, (C q.index).width (min 0 (C q.index).depth), q.input⟩
    dsimp only at h0
    have hw0 : 2 ^ (C q.index).width (min 0 (C q.index).depth) ≤ (C q.index).sizeBound :=
      LayeredCircuit.two_pow_width_le_sizeBound _ (Nat.min_le_right _ _)
    have h0t := h0.1.trans (hmIn (Nat.add_le_add hw0 (hbMIL q)))
    have h0s := h0.2.trans (hmIn (Nat.add_le_add hw0 (hbMIL q)))
    have h1 := hbI q; have h2 := hbMI q
    dsimp only [c, NativeCertificate.prod, NativeCertificate.comp, Function.comp_apply]
    omega
  have hpb : PolyBounded sz (fun q => c.time q + c.space q) := by
    have hSB : PolyBounded sz (fun q => (C q.index).sizeBound) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have hL : PolyBounded sz (fun q => (encQ q).length) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have hR : PolyBounded sz (fun q => 2 * (pI (encQ q).length + pMI (encQ q).length +
        pIn ((C q.index).sizeBound + pMIL (encQ q).length))) := by growth_poly [hSB, hL]
    exact hR.mono hbd
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  dsimp only [sz, encQ] at hle
  exact ⟨c, P, hP, hmP, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

private theorem evalLayerMkStep_polyTime {I : Type} {encI : I ↪ List Bool} :
    ComputableInPolyTime
      (fun u : ℕ × (EvalLayerQuery I × List ℕ) =>
        let ⟨r, ⟨q, tbl⟩⟩ := u; (⟨q.index, r, q.modulus, tbl⟩ : StepLayerQuery I))
      (encProd encNat (encProd (encEvalLayerQuery I encI) encNatList))
      (encStepLayerQuery I encI) := by
  let encQ := encEvalLayerQuery I encI
  let encAcc := encProd encQ encNatList
  have hq := (fst encQ encNatList).comp (snd encNat encAcc)
  exact encStepLayerQuery_mk_polyTime I encI (encEvalLayerQuery_index_polyTime I encI hq)
    (fst encNat encAcc) (encEvalLayerQuery_modulus_polyTime I encI hq)
    ((snd encQ encNatList).comp (snd encNat encAcc))

private theorem evalLayerBody_polyBounded_R {I : Type} {encI : I ↪ List Bool}
    (C : I → LayeredCircuit) (W : I → ℕ) {pQ pMS pMSL pSt : ℕ → ℕ}
    (hpQ : Cslib.PolynomiallyBounded pQ) (hpMS : Cslib.PolynomiallyBounded pMS)
    (hpMSL : Cslib.PolynomiallyBounded pMSL) (hpSt : Cslib.PolynomiallyBounded pSt) :
    let encQ := encEvalLayerQuery I encI
    let B (q : EvalLayerQuery I) : ℕ :=
      2 * (encQ q).length + 1 + (C q.index).sizeBound * (2 * ((encNat q.modulus).length + 1) + 1)
    let S (q : EvalLayerQuery I) : ℕ := 2 * (encNat (C q.index).sizeBound).length + 1 + B q
    PolyBounded (fun q : EvalLayerQuery I => W q.index + (C q.index).sizeBound + (encQ q).length)
      (fun q : EvalLayerQuery I =>
        pQ (S q) + pMS (S q) +
          pSt (2 * (C q.index).sizeBound + W q.index + (C q.index).sizeBound + pMSL (S q))) := by
  intro encQ B S
  let sz (q : EvalLayerQuery I) : ℕ := W q.index + (C q.index).sizeBound + (encQ q).length
  dsimp only [S, B]
  have hW : PolyBounded sz (fun q => W q.index) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hSB : PolyBounded sz (fun q => (C q.index).sizeBound) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun q => (encQ q).length) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hm (q : EvalLayerQuery I) : (encNat q.modulus).length ≤ (encQ q).length := by
    enc_len [encQ, encEvalLayerQuery_apply, encEvalLayerQueryFields]
  have hsb_len : PolyBounded sz (fun q => (encNat (C q.index).sizeBound).length) :=
    (hSB.add (.const 1)).mono fun q => by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        (Nat.size_le_self _).trans (Nat.le_succ _)
  growth_poly [hW, hSB, hL, hm, hsb_len]

private theorem exists_cert_evalLayerBody {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool}
    (acc : CoreWidthAccess encI C) (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    let encQ := encEvalLayerQuery I encI
    let encAcc := encProd encQ encNatList
    ∃ (cb : NativeCertificate (evalLayerBody C wiring) (encProd encNat encAcc) encAcc)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q j, j ≤ min q.target (C q.index).depth →
        let sz := W q.index + (C q.index).sizeBound + (encQ q).length
        cb.time (IndexFold.run (evalLayerBody C wiring) j (evalLayerInitFn C q)) ≤ P sz ∧
          cb.space (IndexFold.run (evalLayerBody C wiring) j (evalLayerInitFn C q)) ≤ P sz := by
  intro encQ encAcc
  let encSt := encProd encNat encAcc
  obtain ⟨cStep, pSt, hpSt, hmSt, hbSt⟩ := exists_cert_stepLayerTableCapped acc W cw hpw hmw hcw
  have hmkStep_pt := evalLayerMkStep_polyTime (I := I) (encI := encI)
  let cb : NativeCertificate (evalLayerBody C wiring) encSt encAcc :=
    ((NativeCertificate.ofPolyTime ((fst encQ encNatList).comp (snd encNat encAcc))).prod
      (cStep.comp (NativeCertificate.ofPolyTime hmkStep_pt))).congr fun _ => rfl
  obtain ⟨pMS, hpMS, hmMS, hbMS⟩ := exists_mono_poly_cert hmkStep_pt
  obtain ⟨pMSL, hpMSL, hmMSL, hbMSL⟩ := exists_mono_poly hmkStep_pt.polyBounded_length
  obtain ⟨pQ, hpQ, hmQ, hbQ⟩ := exists_mono_poly_cert
    ((fst encQ encNatList).comp (snd encNat encAcc))
  let B (q : EvalLayerQuery I) : ℕ :=
    2 * (encQ q).length + 1 + (C q.index).sizeBound * (2 * ((encNat q.modulus).length + 1) + 1)
  let S (q : EvalLayerQuery I) : ℕ := 2 * (encNat (C q.index).sizeBound).length + 1 + B q
  let R (q : EvalLayerQuery I) : ℕ :=
    pQ (S q) + pMS (S q) + pSt (2 * (C q.index).sizeBound + W q.index + (C q.index).sizeBound +
      pMSL (S q))
  have hcb_b (q : EvalLayerQuery I) (j : ℕ) (hj : j ≤ min q.target (C q.index).depth) :
      cb.time (IndexFold.run (evalLayerBody C wiring) j (evalLayerInitFn C q)) ≤ R q ∧
        cb.space (IndexFold.run (evalLayerBody C wiring) j (evalLayerInitFn C q)) ≤ R q := by
    have hjD : j ≤ (C q.index).depth := hj.trans (Nat.min_le_right _ _)
    have hcnt_le : min q.target (C q.index).depth ≤ (C q.index).sizeBound :=
      (Nat.min_le_right _ _).trans (LayeredCircuit.depth_le_sizeBound _)
    have hst' : (encSt (IndexFold.run (evalLayerBody C wiring) j (evalLayerInitFn C q))).length ≤
        S q :=
      (IndexFold.length_run_le (evalLayerBody C wiring) (evalLayerInitFn C q) hj
        (evalLayerBody_acc_len C wiring q j hj)).trans (by
        have := length_encNat_mono hcnt_le; dsimp only [S, B, encQ]; omega)
    have h1 := (hbQ _).imp (·.trans (hmQ hst')) (·.trans (hmQ hst'))
    have h2 := (hbMS _).imp (·.trans (hmMS hst')) (·.trans (hmMS hst'))
    have hsl := (hbMSL _).trans (hmMSL hst')
    have h3 := hbSt ⟨q.index, j, q.modulus,
      (IndexFold.run (evalLayerBody C wiring) j (evalLayerInitFn C q)).2.2⟩
    have hw1 : 2 ^ (C q.index).width (min j (C q.index).depth) ≤ (C q.index).sizeBound :=
      LayeredCircuit.two_pow_width_le_sizeBound _ (Nat.min_le_right _ _)
    have hw2 : 2 ^ (C q.index).width (min (j + 1) (C q.index).depth) ≤ (C q.index).sizeBound :=
      LayeredCircuit.two_pow_width_le_sizeBound _ (Nat.min_le_right _ _)
    have hjS : j ≤ (C q.index).sizeBound := hjD.trans (LayeredCircuit.depth_le_sizeBound _)
    rw [evalLayerBody_run C wiring q j hjD] at h1 h2 hsl h3 ⊢
    dsimp only at hsl h3
    have harg : 2 ^ (C q.index).width (min (j + 1) (C q.index).depth) +
        2 ^ (C q.index).width (min j (C q.index).depth) + W q.index + j +
        (encStepLayerQuery I encI ⟨q.index, j, q.modulus,
          evalLayerTable C wiring q.index q.modulus q.input j⟩).length ≤
        2 * (C q.index).sizeBound + W q.index + (C q.index).sizeBound + pMSL (S q) := by omega
    have h3t := h3.1.trans (hmSt harg); have h3s := h3.2.trans (hmSt harg)
    dsimp only [cb, NativeCertificate.congr, NativeCertificate.comp, NativeCertificate.prod,
      Function.comp_apply, R]
    exact ⟨by omega, by omega⟩
  obtain ⟨P, hP, hmP, hPle⟩ :=
    exists_mono_poly (evalLayerBody_polyBounded_R (encI := encI) C W hpQ hpMS hpMSL hpSt)
  exact ⟨cb, P, hP, hmP, fun q j hj =>
    ⟨(hcb_b q j hj).1.trans (hPle q), (hcb_b q j hj).2.trans (hPle q)⟩⟩

private theorem exists_cert_evalLayerTableCapped {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool}
    (acc : CoreWidthAccess encI C) (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    ∃ (c : NativeCertificate (evalLayerTableCapped C wiring) (encEvalLayerQuery I encI) encNatList)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q, c.time q ≤ P (W q.index + (C q.index).sizeBound +
          (encEvalLayerQuery I encI q).length) ∧
        c.space q ≤ P (W q.index + (C q.index).sizeBound +
          (encEvalLayerQuery I encI q).length) := by
  let encQ := encEvalLayerQuery I encI
  let encAcc := encProd encQ encNatList
  obtain ⟨cInitAcc, pIn, hpIn, hmIn, hbIn⟩ := exists_cert_evalLayerInit acc
  obtain ⟨cb, pB, hpB, hmB, hbB⟩ := exists_cert_evalLayerBody acc W cw hpw hmw hcw
  have hcnt_pt : ComputableInPolyTime (fun q : EvalLayerQuery I => min q.target (C q.index).depth)
      encQ encNat :=
    binary_min' (encEvalLayerQuery_target_polyTime I encI id')
      (acc.depth.comp (encEvalLayerQuery_index_polyTime I encI id'))
  let sz (q : EvalLayerQuery I) : ℕ := W q.index + (C q.index).sizeBound + (encQ q).length
  let B (q : EvalLayerQuery I) : ℕ :=
    2 * (encQ q).length + 1 + (C q.index).sizeBound * (2 * ((encNat q.modulus).length + 1) + 1)
  have hloop := IndexFold.computableInO (NativeCertificate.ofPolyTime hcnt_pt) cInitAcc cb
    (fun q => pB (sz q)) (fun q => pB (sz q)) B
    (fun q j hj => (hbB q j hj).1) (fun q j hj => (hbB q j hj).2)
    (fun q j hj => evalLayerBody_acc_len C wiring q j hj)
  have hout : ComputableInO (evalLayerTableCapped C wiring) (encEvalLayerQuery I encI) encNatList
      _ _ :=
    ((ComputableInO.snd encQ encNatList).comp_linear
      ((ComputableInO.snd encNat encAcc).comp_linear hloop)).of_enc_eq fun q => by
      dsimp only [Function.comp_apply]
      rw [evalLayerBody_run C wiring q _ (Nat.min_le_right _ _)]
      have hcap := evalLayerTableCapped_eq C wiring ⟨q.index, q.modulus, q.input,
        min q.target (C q.index).depth⟩ (Nat.min_le_right _ _)
      dsimp only [evalLayerTableCapped] at hcap ⊢
      rw [Nat.min_eq_left (Nat.min_le_right _ _)] at hcap
      exact congrArg encNatList hcap
  let c : NativeCertificate (evalLayerTableCapped C wiring) (encEvalLayerQuery I encI) encNatList :=
    ⟨_, _, hout⟩
  have hpb : PolyBounded sz (fun q => c.time q + c.space q) := by
    dsimp only [c, B]
    have hSB : PolyBounded sz (fun q => (C q.index).sizeBound) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have hL : PolyBounded sz (fun q => (encQ q).length) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have h1 := (NativeCertificate.ofPolyTime_isPolynomial hcnt_pt).1.comp hL
    have h2 := (NativeCertificate.ofPolyTime_isPolynomial hcnt_pt).2.comp hL
    have hm (q : EvalLayerQuery I) : (encNat q.modulus).length ≤ (encQ q).length := by
      enc_len [encQ, encEvalLayerQuery_apply, encEvalLayerQueryFields]
    have hmin_le : PolyBounded sz (fun q => min q.target (C q.index).depth) :=
      hSB.mono fun q => (Nat.min_le_right _ _).trans (LayeredCircuit.depth_le_sizeBound _)
    have hcnt_len : PolyBounded sz (fun q => (encNat (min q.target (C q.index).depth)).length) :=
      (hSB.add (.const 1)).mono fun q =>
        (length_encNat_mono
          ((Nat.min_le_right _ _).trans (LayeredCircuit.depth_le_sizeBound _))).trans
          (by simpa only [encNat_apply, Nat.size_eq_bits_len] using
            (Nat.size_le_self _).trans (Nat.le_succ _))
    have hit (q : EvalLayerQuery I) := (hbIn q).1
    have his (q : EvalLayerQuery I) := (hbIn q).2
    growth_poly [hSB, hL, h1, h2, hm, hmin_le, hcnt_len, hit, his]
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  dsimp only [sz, encQ] at hle
  exact ⟨c, P, hP, hmP, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

/-! #### Native `ComputableInO` certificates for sumcheck and line polynomials -/

private theorem sumcheckTripleQuery_polyTime {I : Type} {encI : I ↪ List Bool} (g : Gate) :
    ComputableInPolyTime
      (fun u : SumcheckRoundQuery I × ℕ =>
        let n := 2 ^ u.1.kIn
        (⟨u.1.index, g, u.1.layer, binaryWord u.1.kOut (u.2 / n / n),
          binaryWord u.1.kIn (u.2 / n % n), binaryWord u.1.kIn (u.2 % n)⟩ : WiringQuery I))
      (encProd (encSumcheckRoundQuery I encI) encNat) (encWiringQuery I encI encNat) := by
  have hq := fst (encSumcheckRoundQuery I encI) encNat
  have ht := snd (encSumcheckRoundQuery I encI) encNat
  have hkIn := encSumcheckRoundQuery_kIn_polyTime I encI hq
  have hkOut := encSumcheckRoundQuery_kOut_polyTime I encI hq
  have hn := binary_two_pow.comp hkIn
  exact encWiringQuery_mk_polyTime I encI encNat (encSumcheckRoundQuery_index_polyTime I encI hq)
    (const g) (encSumcheckRoundQuery_layer_polyTime I encI hq)
    (binaryWord_polyTime hkOut (binary_div' (binary_div' ht hn) hn))
    (binaryWord_polyTime hkIn (binary_mod' (binary_div' ht hn) hn))
    (binaryWord_polyTime hkIn (binary_mod' ht hn))

private def sumcheckTripleEvals {I : Type} (u : SumcheckRoundQuery I × ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  let ⟨q, t⟩ := u
  let n := 2 ^ q.kIn; let m := max q.modulus 1
  let uBits := binaryWord q.kIn (t / n % n); let vBits := binaryWord q.kIn (t % n)
  let j := q.challenges.length
  let L0 := if j < q.kIn then evalTableMLEMod q.modulus q.kIn q.table
    (q.challenges ++ 0 :: (uBits.drop (j + 1)).map Bool.toNat)
    else evalTableMLEMod q.modulus q.kIn q.table (q.challenges.take q.kIn)
  let L1 := if j < q.kIn then subModNat q.modulus
    (evalTableMLEMod q.modulus q.kIn q.table
      (q.challenges ++ 1 :: (uBits.drop (j + 1)).map Bool.toNat)) L0 else 0
  let R0 := if j < q.kIn then q.table.getD (t % n) 0 % m
    else evalTableMLEMod q.modulus q.kIn q.table
      (q.challenges.drop q.kIn ++ 0 :: (vBits.drop (j - q.kIn + 1)).map Bool.toNat)
  let R1 := if j < q.kIn then 0 else subModNat q.modulus
    (evalTableMLEMod q.modulus q.kIn q.table
      (q.challenges.drop q.kIn ++ 1 :: (vBits.drop (j - q.kIn + 1)).map Bool.toNat)) R0
  ((L0, L1), (R0, R1))

private theorem sumcheckTripleEvals_polyTime {I : Type} {encI : I ↪ List Bool} :
    ComputableInPolyTime (sumcheckTripleEvals (I := I))
      (encProd (encSumcheckRoundQuery I encI) encNat)
      (encProd (encProd encNat encNat) (encProd encNat encNat)) := by
  let encQ := encSumcheckRoundQuery I encI
  let encIn := encProd encQ encNat
  have hq := fst encQ encNat; have ht := snd encQ encNat
  have hkIn := encSumcheckRoundQuery_kIn_polyTime I encI hq
  have hp := encSumcheckRoundQuery_modulus_polyTime I encI hq
  have htab := encSumcheckRoundQuery_table_polyTime I encI hq
  have hch := encSumcheckRoundQuery_challenges_polyTime I encI hq
  have hn := binary_two_pow.comp hkIn
  have huBits := binaryWord_polyTime hkIn (binary_mod' (binary_div' ht hn) hn)
  have hvIdx := binary_mod' ht hn
  have hvBits := binaryWord_polyTime hkIn hvIdx
  have hm := binary_max' hp (const 1)
  have hj := (length_list encNat).comp hch
  have hlt := binary_lt' (unary_to_binary.comp hj) (unary_to_binary.comp hkIn)
  have hBoolToNat : ComputableInPolyTime
      (fun p : (SumcheckRoundQuery I × ℕ) × Bool => p.2.toNat) (encProd encIn encBool) encNat :=
    (ite' (snd encIn encBool) (const (encOut := encNat) 1) (const (encOut := encNat) 0)).of_enc_eq
      fun ⟨_, b⟩ => by cases b <;> rfl
  have hDropU := mapWithInput (f := fun _ b => b.toNat)
    (bitsToList.comp (bitsDropWithInput huBits (unary_add' hj (const 1)))) hBoolToNat
  have hDropV := mapWithInput (f := fun _ b => b.toNat)
    (bitsToList.comp (bitsDropWithInput hvBits (unary_add' (unary_sub' hj hkIn) (const 1))))
    hBoolToNat
  have evalMLE {r : SumcheckRoundQuery I × ℕ → List ℕ}
      (hr : ComputableInPolyTime r encIn encNatList) :
      ComputableInPolyTime (fun x => evalTableMLEMod x.1.modulus x.1.kIn x.1.table (r x))
        encIn encNat :=
    computableInPolyTime_evalTableMLEMod.comp ((encTablePoint_mk_polyTime hp hkIn hr).prod htab)
  have hL0 := ite' hlt
    (evalMLE ((listAppend encNat).comp (hch.prod ((cons encNat).comp ((const 0).prod hDropU)))))
    (evalMLE (listTakeWithInput hch hkIn))
  have hL1 := ite' hlt
    (computableInPolyTime_subModNat hp
      (evalMLE ((listAppend encNat).comp (hch.prod ((cons encNat).comp ((const 1).prod hDropU)))))
      hL0)
    (const 0)
  have hChDrop := listDropWithInput hch hkIn
  have hR0 := ite' hlt (binary_mod' (listGetD_binary_nat htab hvIdx) hm)
    (evalMLE ((listAppend encNat).comp (hChDrop.prod ((cons encNat).comp ((const 0).prod hDropV)))))
  have hR1 := ite' hlt (const 0)
    (computableInPolyTime_subModNat hp
      (evalMLE ((listAppend encNat).comp
        (hChDrop.prod ((cons encNat).comp ((const 1).prod hDropV))))) hR0)
  exact ((hL0.prod hL1).prod (hR0.prod hR1)).of_enc_eq fun ⟨q, t⟩ => by
    dsimp only [Function.comp_apply, sumcheckTripleEvals]
    congr 1; simp [decide_eq_true_eq]

private def sumcheckTriplePost {I : Type} (p : (SumcheckRoundQuery I × ℕ) × (Bool × Bool)) : ℕ :=
  let ⟨⟨q, t⟩, ⟨isAdd, isMul⟩⟩ := p
  if !(isAdd || isMul) then 0
  else
    let n := 2 ^ q.kIn; let m := max q.modulus 1
    let aBits := binaryWord q.kOut (t / n / n)
    let uvBits := binaryWord q.kIn (t / n % n) ++ binaryWord q.kIn (t % n)
    let j := q.challenges.length
    let weight := (evalIndicatorMod q.modulus aBits q.point *
      evalIndicatorMod q.modulus (uvBits.take j) q.challenges) % m
    let ⟨⟨L0, L1⟩, ⟨R0, R1⟩⟩ := sumcheckTripleEvals (q, t)
    let A0 := ((if isAdd then (L0 + R0) % m else 0) + (if isMul then (L0 * R0) % m else 0)) % m
    let A1 := ((if isAdd then (L1 + R1) % m else 0) +
      (if isMul then (L0 * R1 + L1 * R0) % m else 0)) % m
    if uvBits.getD j false then
      match q.coeffIdx with | 0 => 0 | 1 => (weight * A0) % m | _ => (weight * A1) % m
    else
      match q.coeffIdx with
      | 0 => (weight * A0) % m
      | 1 => (weight * subModNat q.modulus A1 A0) % m
      | _ => (weight * subModNat q.modulus 0 A1) % m

private theorem sumcheckTriplePost_polyTime {I : Type} {encI : I ↪ List Bool} :
    ComputableInPolyTime (sumcheckTriplePost (I := I))
      (encProd (encProd (encSumcheckRoundQuery I encI) encNat) (encProd encBool encBool))
      encNat := by
  let encQ := encSumcheckRoundQuery I encI
  let encIn := encProd encQ encNat
  have hu1 := fst encIn (encProd encBool encBool)
  have hu2 := snd encIn (encProd encBool encBool)
  have hq := (fst encQ encNat).comp hu1; have ht := (snd encQ encNat).comp hu1
  have hkIn := encSumcheckRoundQuery_kIn_polyTime I encI hq
  have hkOut := encSumcheckRoundQuery_kOut_polyTime I encI hq
  have hp := encSumcheckRoundQuery_modulus_polyTime I encI hq
  have hz := encSumcheckRoundQuery_point_polyTime I encI hq
  have hch := encSumcheckRoundQuery_challenges_polyTime I encI hq
  have hci := encSumcheckRoundQuery_coeffIdx_polyTime I encI hq
  have hn := binary_two_pow.comp hkIn; have hm := binary_max' hp (const 1)
  have haBits := binaryWord_polyTime hkOut (binary_div' (binary_div' ht hn) hn)
  have huv := bitsAppend (binaryWord_polyTime hkIn (binary_mod' (binary_div' ht hn) hn))
    (binaryWord_polyTime hkIn (binary_mod' ht hn))
  have hj := (length_list encNat).comp hch
  have hW := binary_mod' (binary_mul' (computableInPolyTime_evalIndicatorMod hp haBits hz)
    (computableInPolyTime_evalIndicatorMod hp (bitsTakeWithInput huv hj) hch)) hm
  have hEv := (sumcheckTripleEvals_polyTime (I := I) (encI := encI)).comp hu1
  let encP2 := encProd encNat encNat
  have hL0 := (fst encNat encNat).comp ((fst encP2 encP2).comp hEv)
  have hL1 := (snd encNat encNat).comp ((fst encP2 encP2).comp hEv)
  have hR0 := (fst encNat encNat).comp ((snd encP2 encP2).comp hEv)
  have hR1 := (snd encNat encNat).comp ((snd encP2 encP2).comp hEv)
  have hbAdd := (fst encBool encBool).comp hu2; have hbMul := (snd encBool encBool).comp hu2
  have hA0 := binary_mod' (binary_add'
    (ite' hbAdd (binary_mod' (binary_add' hL0 hR0) hm) (const 0))
    (ite' hbMul (binary_mod' (binary_mul' hL0 hR0) hm) (const 0))) hm
  have hA1 := binary_mod' (binary_add'
    (ite' hbAdd (binary_mod' (binary_add' hL1 hR1) hm) (const 0))
    (ite' hbMul (binary_mod' (binary_add' (binary_mul' hL0 hR1) (binary_mul' hL1 hR0)) hm)
      (const 0))) hm
  have hTrue := ite' (decide_eq' hci (const 0)) (const 0)
    (ite' (decide_eq' hci (const 1)) (binary_mod' (binary_mul' hW hA0) hm)
      (binary_mod' (binary_mul' hW hA1) hm))
  have hFalse := ite' (decide_eq' hci (const 0)) (binary_mod' (binary_mul' hW hA0) hm)
    (ite' (decide_eq' hci (const 1))
      (binary_mod' (binary_mul' hW (computableInPolyTime_subModNat hp hA1 hA0)) hm)
      (binary_mod' (binary_mul' hW (computableInPolyTime_subModNat hp (const 0) hA1)) hm))
  have hcomb := ite' (bool_or.comp (hbAdd.prod hbMul))
    (ite' (bitsGetDWithInput huv hj false) hTrue hFalse) (const 0)
  refine hcomb.of_enc_eq fun ⟨⟨q, t⟩, ⟨isAdd, isMul⟩⟩ => congrArg encNat ?_
  rcases q with ⟨idx, lay, kIn, kOut, p, tbl, pt, ch, ci⟩
  dsimp only [Function.comp_apply, sumcheckTriplePost]
  cases isAdd <;> cases isMul
  · simp
  all_goals
    simp only [Bool.true_or, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hbit : (binaryWord kIn (t / 2 ^ kIn % 2 ^ kIn) ++
        binaryWord kIn (t % 2 ^ kIn)).getD ch.length false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ci with | zero => simp | succ d => cases d <;> simp
    · simp only [↓reduceIte]
      cases ci with | zero => simp | succ d => cases d <;> simp

private theorem exists_cert_sumcheckTripleCoeff {I : Type} {encI : I ↪ List Bool}
    {wiring : WiringQuery I → Bool} (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    ∃ (c : NativeCertificate
          (fun u : SumcheckRoundQuery I × ℕ => sumcheckTripleCoeff wiring u.1 u.2)
        (encProd (encSumcheckRoundQuery I encI) encNat) encNat)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ u, c.time u ≤ P (W u.1.index + u.1.layer +
          (encProd (encSumcheckRoundQuery I encI) encNat u).length) ∧
        c.space u ≤ P (W u.1.index + u.1.layer +
          (encProd (encSumcheckRoundQuery I encI) encNat u).length) := by
  let encIn := encProd (encSumcheckRoundQuery I encI) encNat
  have hqAdd_pt := sumcheckTripleQuery_polyTime (I := I) (encI := encI) .add
  have hqMul_pt := sumcheckTripleQuery_polyTime (I := I) (encI := encI) .mul
  have hpost_pt := sumcheckTriplePost_polyTime (I := I) (encI := encI)
  let cTerm : NativeCertificate
      (fun u : SumcheckRoundQuery I × ℕ => sumcheckTripleCoeff wiring u.1 u.2) encIn encNat :=
    ((NativeCertificate.ofPolyTime hpost_pt).comp
      ((NativeCertificate.ofPolyTime (id' (encIn := encIn))).prod
        ((cw.comp (NativeCertificate.ofPolyTime hqAdd_pt)).prod
          (cw.comp (NativeCertificate.ofPolyTime hqMul_pt))))).congr fun _ => rfl
  obtain ⟨pA, hpA, hmA, hbA⟩ := exists_mono_poly_cert hqAdd_pt
  obtain ⟨pM, hpM, hmM, hbM⟩ := exists_mono_poly_cert hqMul_pt
  obtain ⟨pP, hpP, hmP, hbP⟩ := exists_mono_poly_cert hpost_pt
  obtain ⟨pI, hpI, hmI, hbI⟩ := exists_mono_poly_cert (id' (encIn := encIn))
  obtain ⟨pLA, hpLA, hmLA, hbLA⟩ := exists_mono_poly hqAdd_pt.polyBounded_length
  obtain ⟨pLM, hpLM, hmLM, hbLM⟩ := exists_mono_poly hqMul_pt.polyBounded_length
  let B (u : SumcheckRoundQuery I × ℕ) : ℕ :=
    let L := (encIn u).length
    pI L + pA L + pM L + pP (2 * L + 5) +
      pw (W u.1.index + u.1.layer + pLA L) + pw (W u.1.index + u.1.layer + pLM L)
  have hleB (u : SumcheckRoundQuery I × ℕ) : cTerm.time u ≤ B u ∧ cTerm.space u ≤ B u := by
    let n := 2 ^ u.1.kIn
    let qA : WiringQuery I := ⟨u.1.index, .add, u.1.layer, binaryWord u.1.kOut (u.2 / n / n),
      binaryWord u.1.kIn (u.2 / n % n), binaryWord u.1.kIn (u.2 % n)⟩
    let qM : WiringQuery I := ⟨u.1.index, .mul, u.1.layer, binaryWord u.1.kOut (u.2 / n / n),
      binaryWord u.1.kIn (u.2 / n % n), binaryWord u.1.kIn (u.2 % n)⟩
    have hsp : (encProd encIn (encProd encBool encBool) (u, (wiring qA, wiring qM))).length ≤
        2 * (encIn u).length + 5 := by
      simp only [length_encProd, encBool_apply, List.length_singleton]; omega
    have h4 := (hbP (u, (wiring qA, wiring qM))).imp (·.trans (hmP hsp)) (·.trans (hmP hsp))
    have h5 := hcw qA; have h6 := hcw qM
    have h5t := h5.1.trans (hmw (Nat.add_le_add_left (hbLA u) _))
    have h5s := h5.2.trans (hmw (Nat.add_le_add_left (hbLA u) _))
    have h6t := h6.1.trans (hmw (Nat.add_le_add_left (hbLM u) _))
    have h6s := h6.2.trans (hmw (Nat.add_le_add_left (hbLM u) _))
    have h1 := hbI u; have h2 := hbA u; have h3 := hbM u
    dsimp only [qA, qM, n, encIn] at h1 h2 h3 h4 h5t h5s h6t h6s
    dsimp only [cTerm, NativeCertificate.congr, NativeCertificate.comp, NativeCertificate.prod,
      Function.comp_apply, B, encIn]
    exact ⟨by omega, by omega⟩
  let sz (u : SumcheckRoundQuery I × ℕ) : ℕ := W u.1.index + u.1.layer + (encIn u).length
  have hpb : PolyBounded sz B := by
    have hL : PolyBounded sz (fun u => (encIn u).length) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have hW : PolyBounded sz (fun u => W u.1.index + u.1.layer) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    dsimp only [B]; growth_poly [hL, hW]
  obtain ⟨P, hP, hmP, hPle⟩ := exists_mono_poly hpb
  dsimp only [sz] at hPle
  exact ⟨cTerm, P, hP, hmP, fun u => ⟨(hleB u).1.trans (hPle u), (hleB u).2.trans (hPle u)⟩⟩

private theorem sumcheckTripleCoeff_lt {I : Type} (wiring : WiringQuery I → Bool)
    (q : SumcheckRoundQuery I) (t : ℕ) :
    sumcheckTripleCoeff wiring q t < max q.modulus 1 := by
  rcases q with ⟨idx, lay, kIn, kOut, p, tbl, pt, ch, ci⟩
  unfold sumcheckTripleCoeff; dsimp only
  set isAdd := wiring ⟨idx, .add, lay, binaryWord kOut (t / 2 ^ kIn / 2 ^ kIn),
    binaryWord kIn (t / 2 ^ kIn % 2 ^ kIn), binaryWord kIn (t % 2 ^ kIn)⟩
  set isMul := wiring ⟨idx, .mul, lay, binaryWord kOut (t / 2 ^ kIn / 2 ^ kIn),
    binaryWord kIn (t / 2 ^ kIn % 2 ^ kIn), binaryWord kIn (t % 2 ^ kIn)⟩
  cases h0 : !(isAdd || isMul)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hb : (binaryWord kIn (t / 2 ^ kIn % 2 ^ kIn) ++
        binaryWord kIn (t % 2 ^ kIn)).getD ch.length false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ci with
      | zero => exact Nat.mod_lt _ (by omega)
      | succ d => cases d <;> exact Nat.mod_lt _ (by omega)
    · simp only [↓reduceIte]
      cases ci with
      | zero => change 0 < max p 1; omega
      | succ d => cases d <;> exact Nat.mod_lt _ (by omega)
  · simp only [↓reduceIte]; omega

private theorem exists_cert_sumcheckRoundCoeffQuery {I : Type} {encI : I ↪ List Bool}
    {wiring : WiringQuery I → Bool} (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    ∃ (c : NativeCertificate
        (fun q : SumcheckRoundQuery I =>
          modSum (fun u : SumcheckRoundQuery I × ℕ => sumcheckTripleCoeff wiring u.1 u.2)
            (fun q => max q.modulus 1) (fun q => 2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn) q)
        (encSumcheckRoundQuery I encI) encNat)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q, c.time q ≤ P (2 ^ q.kOut + 2 ^ q.kIn + W q.index + q.layer +
          (encSumcheckRoundQuery I encI q).length) ∧
        c.space q ≤ P (2 ^ q.kOut + 2 ^ q.kIn + W q.index + q.layer +
          (encSumcheckRoundQuery I encI q).length) := by
  let encQ := encSumcheckRoundQuery I encI
  obtain ⟨cTerm, pT, hpT, hmT, hbT⟩ := exists_cert_sumcheckTripleCoeff W cw hpw hmw hcw
  have hmod_pt : ComputableInPolyTime (fun q : SumcheckRoundQuery I => max q.modulus 1)
      encQ encNat :=
    binary_max' (encSumcheckRoundQuery_modulus_polyTime I encI id') (const 1)
  have hcnt_pt : ComputableInPolyTime
      (fun q : SumcheckRoundQuery I => 2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn) encQ encNat :=
    binary_mul' (binary_mul' (binary_two_pow.comp (encSumcheckRoundQuery_kOut_polyTime I encI id'))
      (binary_two_pow.comp (encSumcheckRoundQuery_kIn_polyTime I encI id')))
      (binary_two_pow.comp (encSumcheckRoundQuery_kIn_polyTime I encI id'))
  let R (q : SumcheckRoundQuery I) : ℕ :=
    pT (W q.index + q.layer + 2 * (encQ q).length + 1 +
      (encNat (2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn)).length)
  have hbd (q : SumcheckRoundQuery I) (t : ℕ) (ht : t < 2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn) :
      cTerm.time (q, t) ≤ R q ∧ cTerm.space (q, t) ≤ R q := by
    have hsl : (encProd encQ encNat (q, t)).length ≤
        2 * (encQ q).length + 1 + (encNat (2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn)).length := by
      simp only [length_encProd]; have := length_encNat_mono ht.le; omega
    have hle_arg : W q.index + q.layer + (encProd encQ encNat (q, t)).length ≤
        W q.index + q.layer + 2 * (encQ q).length + 1 +
          (encNat (2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn)).length := by omega
    exact ⟨(hbT (q, t)).1.trans (hmT hle_arg), (hbT (q, t)).2.trans (hmT hle_arg)⟩
  obtain ⟨a, d, hev⟩ := exists_computableInO_modSum hmod_pt hcnt_pt cTerm (fun _ => by omega)
    (fun q t _ => sumcheckTripleCoeff_lt wiring q t)
    R R (fun q t ht => (hbd q t ht).1) (fun q t ht => (hbd q t ht).2)
  let c : NativeCertificate _ encQ encNat := ⟨_, _, hev⟩
  let sz (q : SumcheckRoundQuery I) : ℕ :=
    2 ^ q.kOut + 2 ^ q.kIn + W q.index + q.layer + (encSumcheckRoundQuery I encI q).length
  have hpb : PolyBounded sz (fun q => c.time q + c.space q) := by
    dsimp only [c, R, encQ]
    have hpo : PolyBounded sz (fun q => 2 ^ q.kOut) :=
      PolyBounded.self.mono fun _ => (Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    have hpi : PolyBounded sz (fun q => 2 ^ q.kIn) :=
      PolyBounded.self.mono fun _ => (Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    have hWL : PolyBounded sz (fun q => W q.index + q.layer) :=
      PolyBounded.self.mono fun q =>
        (Nat.add_le_add_right (Nat.le_add_left (W q.index) _) q.layer).trans
          (Nat.le_add_right _ _)
    have hL : PolyBounded sz (fun q => (encSumcheckRoundQuery I encI q).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    have hcnt (q : SumcheckRoundQuery I) :
        (encNat (2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn)).length ≤
          2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn + 1 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        (Nat.size_le_self _).trans (Nat.le_succ _)
    growth_poly [hpo, hpi, hWL, hL, hcnt]
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  dsimp only [sz] at hle
  exact ⟨c, P, hP, hmP, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

private theorem exists_cert_lineCoeffQuery :
    ∃ (c : NativeCertificate
        (fun q : LinePolyQuery =>
          modSum (fun u : LinePolyQuery × ℕ => (lineTermPoly u.1 u.2).getD u.1.coeffIdx 0)
            (fun q => max q.modulus 1) (fun q => 2 ^ q.width) q)
        encLinePolyQuery encNat)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q, c.time q ≤ P (2 ^ q.width + (encLinePolyQuery q).length) ∧
        c.space q ≤ P (2 ^ q.width + (encLinePolyQuery q).length) := by
  have hterm_pt : ComputableInPolyTime
      (fun u : LinePolyQuery × ℕ => (lineTermPoly u.1 u.2).getD u.1.coeffIdx 0)
      (encProd encLinePolyQuery encNat) encNat :=
    listGetDWithInput computableInPolyTime_lineTermPoly
      (encLinePolyQuery_coeffIdx_polyTime (fst encLinePolyQuery encNat)) 0
  obtain ⟨pT, hpT, hmT, hbT⟩ := exists_mono_poly_cert hterm_pt
  have hmod_pt : ComputableInPolyTime (fun q : LinePolyQuery => max q.modulus 1)
      encLinePolyQuery encNat :=
    binary_max' (encLinePolyQuery_modulus_polyTime id') (const 1)
  have hcnt_pt : ComputableInPolyTime (fun q : LinePolyQuery => 2 ^ q.width)
      encLinePolyQuery encNat :=
    binary_two_pow.comp (encLinePolyQuery_width_polyTime id')
  let R (q : LinePolyQuery) : ℕ :=
    pT (2 * (encLinePolyQuery q).length + 1 + (encNat (2 ^ q.width)).length)
  have hbd (q : LinePolyQuery) (t : ℕ) (ht : t < 2 ^ q.width) :
      (NativeCertificate.ofPolyTime hterm_pt).time (q, t) ≤ R q ∧
        (NativeCertificate.ofPolyTime hterm_pt).space (q, t) ≤ R q := by
    have hsl : (encProd encLinePolyQuery encNat (q, t)).length ≤
        2 * (encLinePolyQuery q).length + 1 + (encNat (2 ^ q.width)).length := by
      simp only [length_encProd]; have := length_encNat_mono ht.le; omega
    exact ⟨(hbT (q, t)).1.trans (hmT hsl), (hbT (q, t)).2.trans (hmT hsl)⟩
  obtain ⟨a, d, hev⟩ := exists_computableInO_modSum hmod_pt hcnt_pt
    (NativeCertificate.ofPolyTime hterm_pt) (fun _ => by omega)
    (fun q t _ => by
      by_cases hd : q.coeffIdx < (lineTermPoly q t).length
      · rw [List.getD_eq_getElem _ _ hd]
        exact mem_lineTermPoly_lt q t (List.getElem_mem hd)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hd)]; omega)
    R R (fun q t ht => (hbd q t ht).1) (fun q t ht => (hbd q t ht).2)
  let c : NativeCertificate _ encLinePolyQuery encNat := ⟨_, _, hev⟩
  let sz (q : LinePolyQuery) : ℕ := 2 ^ q.width + (encLinePolyQuery q).length
  have hpb : PolyBounded sz (fun q => c.time q + c.space q) := by
    dsimp only [c, R]
    have hpow : PolyBounded sz (fun q => 2 ^ q.width) :=
      PolyBounded.self.mono fun _ => Nat.le_add_right _ _
    have hL : PolyBounded sz (fun q => (encLinePolyQuery q).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    have hcnt (q : LinePolyQuery) : (encNat (2 ^ q.width)).length ≤ 2 ^ q.width + 1 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        (Nat.size_le_self _).trans (Nat.le_succ _)
    growth_poly [hpow, hL, hcnt]
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  dsimp only [sz] at hle
  exact ⟨c, P, hP, hmP, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

private structure LineCoeffsQuery where
  modulus : ℕ
  width : ℕ
  table : List ℕ
  leftPt : List ℕ
  rightPt : List ℕ

private enc_structure encLineCoeffsQuery : LineCoeffsQuery where
  modulus : encNat,
  width : encUnary,
  table : encNatList,
  leftPt : encNatList,
  rightPt : encNatList

private def linePolyMkLQ (u : ℕ × (LineCoeffsQuery × List ℕ)) : LinePolyQuery :=
  let ⟨d, ⟨q, _⟩⟩ := u
  ⟨q.modulus, q.width, q.table, q.leftPt, q.rightPt, min d q.width⟩

private def linePolyBody (u : ℕ × (LineCoeffsQuery × List ℕ)) : LineCoeffsQuery × List ℕ :=
  let ⟨d, ⟨q, acc⟩⟩ := u
  (q, acc ++ [lineCoeff q.modulus q.width q.table q.leftPt q.rightPt (min d q.width)])

private theorem linePolyBody_run (q : LineCoeffsQuery) (j : ℕ) (hj : j ≤ q.width + 1) :
    IndexFold.run linePolyBody j (q, []) =
      (j, (q, (List.range j).map fun d =>
        lineCoeff q.modulus q.width q.table q.leftPt q.rightPt d)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [IndexFold.run_succ, IndexFold.step, ih (by omega), linePolyBody, List.range_succ,
      List.map_append, List.map_singleton, Nat.min_eq_left (by omega : j ≤ q.width)]

private theorem linePolyBody_acc_len (q : LineCoeffsQuery) (j : ℕ) (hj : j ≤ q.width + 1) :
    (encProd encLineCoeffsQuery encNatList (IndexFold.run linePolyBody j (q, [])).2).length ≤
      2 * (encLineCoeffsQuery q).length + 1 +
        (q.width + 1) * (2 * ((encNat q.modulus).length + 1) + 1) := by
  rw [linePolyBody_run q j hj]
  have hlt : ∀ v ∈ (List.range j).map
      (fun d => lineCoeff q.modulus q.width q.table q.leftPt q.rightPt d),
      (encNat v).length ≤ (encNat q.modulus).length + 1 := by
    intro v hv; obtain ⟨d, _, rfl⟩ := List.mem_map.mp hv
    rw [lineCoeff, modSum_eq_sum_mod]
    exact (length_encNat_mono (Nat.mod_lt _ (by omega)).le).trans (length_encNat_max_one _)
  have hll : (encNatList ((List.range j).map
      (fun d => lineCoeff q.modulus q.width q.table q.leftPt q.rightPt d))).length ≤
      (q.width + 1) * (2 * ((encNat q.modulus).length + 1) + 1) :=
    (length_encList_le encNat _ hlt).trans (by
      simp only [List.length_map, List.length_range]; exact Nat.mul_le_mul_right _ hj)
  simp only [length_encProd]; omega

private theorem linePolyMkLQ_polyTime :
    ComputableInPolyTime linePolyMkLQ
      (encProd encNat (encProd encLineCoeffsQuery encNatList)) encLinePolyQuery := by
  let encAcc := encProd encLineCoeffsQuery encNatList
  have hd := fst encNat encAcc
  have hq := (fst encLineCoeffsQuery encNatList).comp (snd encNat encAcc)
  have hk := encLineCoeffsQuery_width_polyTime hq
  exact encLinePolyQuery_mk_polyTime (encLineCoeffsQuery_modulus_polyTime hq) hk
    (encLineCoeffsQuery_table_polyTime hq) (encLineCoeffsQuery_leftPt_polyTime hq)
    (encLineCoeffsQuery_rightPt_polyTime hq)
    ((binary_min_unary' hk hd).of_enc_eq fun _ => congrArg encUnary (Nat.min_comm _ _))

private theorem linePolyBody_polyBounded_R {pR pM pML pLC pS : ℕ → ℕ}
    (hpR : Cslib.PolynomiallyBounded pR) (hpM : Cslib.PolynomiallyBounded pM)
    (hpML : Cslib.PolynomiallyBounded pML) (hpLC : Cslib.PolynomiallyBounded pLC)
    (hpS : Cslib.PolynomiallyBounded pS) :
    let B (q : LineCoeffsQuery) : ℕ :=
      2 * (encLineCoeffsQuery q).length + 1 +
        (q.width + 1) * (2 * ((encNat q.modulus).length + 1) + 1)
    let S (q : LineCoeffsQuery) : ℕ := 2 * (encNat (q.width + 1)).length + 1 + B q
    PolyBounded (fun q : LineCoeffsQuery => 2 ^ q.width + (encLineCoeffsQuery q).length)
      (fun q : LineCoeffsQuery =>
        pR (S q) + pM (S q) + pLC (2 ^ q.width + pML (S q)) +
          pS (2 * B q + 1 + ((encNat q.modulus).length + 1))) := by
  intro B S
  let sz (q : LineCoeffsQuery) : ℕ := 2 ^ q.width + (encLineCoeffsQuery q).length
  dsimp only [S, B]
  have hpow : PolyBounded sz (fun q => 2 ^ q.width) :=
    PolyBounded.self.mono fun _ => Nat.le_add_right _ _
  have hL : PolyBounded sz (fun q => (encLineCoeffsQuery q).length) :=
    PolyBounded.self.mono fun _ => Nat.le_add_left _ _
  have hw (q : LineCoeffsQuery) : q.width ≤ (encLineCoeffsQuery q).length := by
    enc_len [encLineCoeffsQuery_apply, encLineCoeffsQueryFields]
  have hm (q : LineCoeffsQuery) : (encNat q.modulus).length ≤ (encLineCoeffsQuery q).length := by
    enc_len [encLineCoeffsQuery_apply, encLineCoeffsQueryFields]
  have hcnt (q : LineCoeffsQuery) : (encNat (q.width + 1)).length ≤ q.width + 2 := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using (Nat.size_le_self _).trans (Nat.le_succ _)
  growth_poly [hpow, hL, hw, hm, hcnt]

private theorem exists_cert_linePolyBody :
    let encAcc := encProd encLineCoeffsQuery encNatList
    ∃ (cb : NativeCertificate linePolyBody (encProd encNat encAcc) encAcc)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q j, j ≤ q.width + 1 →
        cb.time (IndexFold.run linePolyBody j (q, [])) ≤
          P (2 ^ q.width + (encLineCoeffsQuery q).length) ∧
        cb.space (IndexFold.run linePolyBody j (q, [])) ≤
          P (2 ^ q.width + (encLineCoeffsQuery q).length) := by
  let encQ := encLineCoeffsQuery; let encAcc := encProd encQ encNatList
  let encSt := encProd encNat encAcc
  obtain ⟨cLC, pLC, hpLC, hmLC, hbLC⟩ := exists_cert_lineCoeffQuery
  have hsnoc_pt := snocPair_polyTime encQ
  let cb : NativeCertificate linePolyBody encSt encAcc :=
    ((NativeCertificate.ofPolyTime hsnoc_pt).comp
      ((NativeCertificate.ofPolyTime (snd encNat encAcc)).prod
        (cLC.comp (NativeCertificate.ofPolyTime linePolyMkLQ_polyTime)))).congr fun _ => rfl
  obtain ⟨pM, hpM, hmM, hbM⟩ := exists_mono_poly_cert linePolyMkLQ_polyTime
  obtain ⟨pML, hpML, hmML, hbML⟩ := exists_mono_poly linePolyMkLQ_polyTime.polyBounded_length
  obtain ⟨pS, hpS, hmS, hbS⟩ := exists_mono_poly_cert hsnoc_pt
  obtain ⟨pR, hpR, hmR, hbR⟩ := exists_mono_poly_cert (snd encNat encAcc)
  let B (q : LineCoeffsQuery) : ℕ :=
    2 * (encQ q).length + 1 + (q.width + 1) * (2 * ((encNat q.modulus).length + 1) + 1)
  let S (q : LineCoeffsQuery) : ℕ := 2 * (encNat (q.width + 1)).length + 1 + B q
  let R (q : LineCoeffsQuery) : ℕ :=
    pR (S q) + pM (S q) + pLC (2 ^ q.width + pML (S q)) +
      pS (2 * B q + 1 + ((encNat q.modulus).length + 1))
  have hcb_b (q : LineCoeffsQuery) (j : ℕ) (hj : j ≤ q.width + 1) :
      cb.time (IndexFold.run linePolyBody j (q, [])) ≤ R q ∧
        cb.space (IndexFold.run linePolyBody j (q, [])) ≤ R q := by
    have hacc := linePolyBody_acc_len q j hj
    have hst' : (encSt (IndexFold.run linePolyBody j (q, []))).length ≤ S q :=
      IndexFold.length_run_le linePolyBody (q, []) hj hacc
    have hval_le : (encNat (lineCoeff q.modulus q.width q.table q.leftPt q.rightPt
        (min j q.width))).length ≤ (encNat q.modulus).length + 1 := by
      rw [lineCoeff, modSum_eq_sum_mod]
      exact (length_encNat_mono (Nat.mod_lt _ (by omega)).le).trans (length_encNat_max_one _)
    have hpair_le : (encProd encAcc encNat ((IndexFold.run linePolyBody j (q, [])).2,
        lineCoeff q.modulus q.width q.table q.leftPt q.rightPt (min j q.width))).length ≤
        2 * B q + 1 + ((encNat q.modulus).length + 1) := by
      rw [length_encProd]; dsimp only [encQ, encAcc, B] at hacc ⊢; omega
    have h1 := (hbR _).imp (·.trans (hmR hst')) (·.trans (hmR hst'))
    have h2 := (hbM _).imp (·.trans (hmM hst')) (·.trans (hmM hst'))
    have h3 := (hbS _).imp (·.trans (hmS hpair_le)) (·.trans (hmS hpair_le))
    have hlq_len : (encLinePolyQuery (linePolyMkLQ (IndexFold.run linePolyBody j (q, [])))).length ≤
        pML (S q) := (hbML _).trans (hmML hst')
    have h4 := hbLC (linePolyMkLQ (IndexFold.run linePolyBody j (q, [])))
    rw [linePolyBody_run q j hj] at h1 h2 h3 h4 hlq_len ⊢
    dsimp only [linePolyMkLQ, lineCoeff] at h1 h2 h3 h4 hlq_len
    have h4t := h4.1.trans (hmLC (Nat.add_le_add_left hlq_len _))
    have h4s := h4.2.trans (hmLC (Nat.add_le_add_left hlq_len _))
    dsimp only [cb, NativeCertificate.congr, NativeCertificate.comp, NativeCertificate.prod,
      Function.comp_apply, linePolyMkLQ, lineCoeff, R]
    exact ⟨by omega, by omega⟩
  obtain ⟨P, hP, hmP, hPle⟩ := exists_mono_poly (linePolyBody_polyBounded_R hpR hpM hpML hpLC hpS)
  exact ⟨cb, P, hP, hmP, fun q j hj =>
    ⟨(hcb_b q j hj).1.trans (hPle q), (hcb_b q j hj).2.trans (hPle q)⟩⟩

private theorem exists_cert_linePolyCoeffs :
    ∃ (c : NativeCertificate
        (fun q : LineCoeffsQuery => linePolyCoeffs q.modulus q.width q.table q.leftPt q.rightPt)
        encLineCoeffsQuery encNatList)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ q, c.time q ≤ P (2 ^ q.width + (encLineCoeffsQuery q).length) ∧
        c.space q ≤ P (2 ^ q.width + (encLineCoeffsQuery q).length) := by
  let encQ := encLineCoeffsQuery; let encAcc := encProd encQ encNatList
  obtain ⟨cb, pB, hpB, hmB, hbB⟩ := exists_cert_linePolyBody
  have hcnt_pt : ComputableInPolyTime (fun q : LineCoeffsQuery => q.width + 1) encQ encNat :=
    unary_to_binary.comp (unary_add' (encLineCoeffsQuery_width_polyTime id') (const 1))
  have hinit_pt : ComputableInPolyTime (fun q : LineCoeffsQuery => (q, ([] : List ℕ)))
      encQ encAcc := id'.prod (const [])
  let sz (q : LineCoeffsQuery) : ℕ := 2 ^ q.width + (encLineCoeffsQuery q).length
  let B (q : LineCoeffsQuery) : ℕ :=
    2 * (encQ q).length + 1 + (q.width + 1) * (2 * ((encNat q.modulus).length + 1) + 1)
  have hloop := IndexFold.computableInO (NativeCertificate.ofPolyTime hcnt_pt)
    (NativeCertificate.ofPolyTime hinit_pt) cb (fun q => pB (sz q)) (fun q => pB (sz q)) B
    (fun q j hj => (hbB q j hj).1) (fun q j hj => (hbB q j hj).2) linePolyBody_acc_len
  have hout : ComputableInO
      (fun q : LineCoeffsQuery => linePolyCoeffs q.modulus q.width q.table q.leftPt q.rightPt)
      encLineCoeffsQuery encNatList _ _ :=
    ((ComputableInO.snd encQ encNatList).comp_linear
      ((ComputableInO.snd encNat encAcc).comp_linear hloop)).of_enc_eq fun q => by
      dsimp only [Function.comp_apply]
      rw [linePolyBody_run q (q.width + 1) le_rfl, linePolyCoeffs]
  let c : NativeCertificate _ encLineCoeffsQuery encNatList := ⟨_, _, hout⟩
  have hpb : PolyBounded sz (fun q => c.time q + c.space q) := by
    dsimp only [c, B, encQ]
    have hpow : PolyBounded sz (fun q => 2 ^ q.width) :=
      PolyBounded.self.mono fun _ => Nat.le_add_right _ _
    have hL : PolyBounded sz (fun q => (encLineCoeffsQuery q).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    have h1 := (NativeCertificate.ofPolyTime_isPolynomial hcnt_pt).1.comp hL
    have h2 := (NativeCertificate.ofPolyTime_isPolynomial hcnt_pt).2.comp hL
    have h3 := (NativeCertificate.ofPolyTime_isPolynomial hinit_pt).1.comp hL
    have h4 := (NativeCertificate.ofPolyTime_isPolynomial hinit_pt).2.comp hL
    have hw (q : LineCoeffsQuery) : q.width ≤ (encLineCoeffsQuery q).length := by
      enc_len [encLineCoeffsQuery_apply, encLineCoeffsQueryFields]
    have hm (q : LineCoeffsQuery) : (encNat q.modulus).length ≤ (encLineCoeffsQuery q).length := by
      enc_len [encLineCoeffsQuery_apply, encLineCoeffsQueryFields]
    have hcnt (q : LineCoeffsQuery) : (encNat (q.width + 1)).length ≤ q.width + 2 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        (Nat.size_le_self _).trans (Nat.le_succ _)
    growth_poly [hpow, hL, h1, h2, h3, h4, hw, hm, hcnt]
  obtain ⟨P, hP, hmP, hle⟩ := exists_mono_poly hpb
  dsimp only [sz] at hle
  exact ⟨c, P, hP, hmP, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

/-! #### Unified `coreHistoryReply` runtime theorem and headline specializations -/

private def coreWorkSCQuery {I : Type} (C : I → LayeredCircuit)
    (w : (Instance I × CoreState) × List ℕ) (d : ℕ) : SumcheckRoundQuery I :=
  let ⟨⟨inst, s⟩, tbl⟩ := w
  let i := s.remaining - 1
  let kIn := (C inst.index).width (min i (C inst.index).depth)
  let kOut := (C inst.index).width (min (i + 1) (C inst.index).depth)
  ⟨inst.index, i, kIn, kOut, inst.modulus, tbl, s.point, s.challenges, d⟩

private def coreWorkSCVal {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (w : (Instance I × CoreState) × List ℕ) (d : ℕ) : ℕ :=
  modSum (fun u => sumcheckTripleCoeff wiring u.1 u.2) (fun q => max q.modulus 1)
    (fun q => 2 ^ q.kOut * 2 ^ q.kIn * 2 ^ q.kIn) (coreWorkSCQuery C w d)

private def coreWorkCoeffs {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (w : (Instance I × CoreState) × List ℕ) : List ℕ :=
  let ⟨⟨inst, s⟩, tbl⟩ := w
  let kIn := (C inst.index).width (min (s.remaining - 1) (C inst.index).depth)
  if s.challenges.length < 2 * kIn then
    [coreWorkSCVal C wiring w 0, coreWorkSCVal C wiring w 1, coreWorkSCVal C wiring w 2]
  else
    linePolyCoeffs inst.modulus kIn tbl (s.challenges.take kIn) ((s.challenges.drop kIn).take kIn)

private def coreActiveReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (m : Instance I × CoreState) : List Bool :=
  let ⟨inst, s⟩ := m
  let tbl := evalLayerTableCapped C wiring ⟨inst.index, inst.modulus, inst.input, s.remaining - 1⟩
  encodeResidues inst.modulus (coreWorkCoeffs C wiring (m, tbl))

private theorem coreWorkSCQuery_polyTime {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (acc : CoreWidthAccess encI C) (d : ℕ) :
    ComputableInPolyTime (fun w : (Instance I × CoreState) × List ℕ => coreWorkSCQuery C w d)
      (encProd (encProd (encInstance I encI) encCoreState) encNatList)
      (encSumcheckRoundQuery I encI) := by
  let encMid := encProd (encInstance I encI) encCoreState
  have hm := fst encMid encNatList
  have htbl := snd encMid encNatList
  have hinst := (fst (encInstance I encI) encCoreState).comp hm
  have hs := (snd (encInstance I encI) encCoreState).comp hm
  have hidx := encInstance_index_polyTime I encI hinst
  have hi := binary_sub' (encCoreState_remaining_polyTime hs) (const 1)
  have hkIn := acc.widthCapped.comp (hidx.prod hi)
  have hkOut := acc.widthCapped.comp (hidx.prod (binary_add' hi (const 1)))
  exact encSumcheckRoundQuery_mk_polyTime I encI hidx hi hkIn hkOut
    (encInstance_modulus_polyTime I encI hinst) htbl (encCoreState_point_polyTime hs)
    (encCoreState_challenges_polyTime hs) (const d)

private theorem pack3Nat_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => let ⟨⟨a, b⟩, c⟩ := p; [a, b, c])
      (encProd (encProd encNat encNat) encNat) encNatList :=
  (cons encNat).comp (((fst encNat encNat).comp (fst _ _)).prod
    ((cons encNat).comp (((snd encNat encNat).comp (fst _ _)).prod
      ((cons encNat).comp ((snd _ _).prod (const []))))))

private theorem length_encProd_coreWorkSC3 {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (w : (Instance I × CoreState) × List ℕ) :
    let ⟨⟨inst, _⟩, _⟩ := w
    (encProd (encProd encNat encNat) encNat
      ((coreWorkSCVal C wiring w 0, coreWorkSCVal C wiring w 1),
        coreWorkSCVal C wiring w 2)).length ≤
      7 * ((encNat inst.modulus).length + 1) + 3 := by
  rcases w with ⟨⟨inst, s⟩, tbl⟩
  have hMod (d : ℕ) : (encNat (coreWorkSCVal C wiring ((inst, s), tbl) d)).length ≤
      (encNat inst.modulus).length + 1 := by
    dsimp only [coreWorkSCVal, coreWorkSCQuery]; rw [modSum_eq_sum_mod]
    exact (length_encNat_mono (Nat.mod_lt _ (by omega)).le).trans (length_encNat_max_one _)
  simp only [length_encProd]; have := hMod 0; have := hMod 1; have := hMod 2; omega

private theorem coreWorkSC3_polyBounded {I : Type} {encI : I ↪ List Bool}
    (C : I → LayeredCircuit) (W : I → ℕ) {p0 p1 p2 pL0 pL1 pL2 pSC pP : ℕ → ℕ}
    (hp0 : Cslib.PolynomiallyBounded p0) (hp1 : Cslib.PolynomiallyBounded p1)
    (hp2 : Cslib.PolynomiallyBounded p2) (hpL0 : Cslib.PolynomiallyBounded pL0)
    (hpL1 : Cslib.PolynomiallyBounded pL1) (hpL2 : Cslib.PolynomiallyBounded pL2)
    (hpSC : Cslib.PolynomiallyBounded pSC) (hpP : Cslib.PolynomiallyBounded pP) :
    let encWork := encProd (encProd (encInstance I encI) encCoreState) encNatList
    PolyBounded
      (fun w : (Instance I × CoreState) × List ℕ =>
        let ⟨⟨inst, s⟩, _⟩ := w
        W inst.index + (C inst.index).sizeBound + s.remaining + (encWork w).length)
      (fun w : (Instance I × CoreState) × List ℕ =>
        let ⟨⟨inst, s⟩, _⟩ := w
        let L := (encWork w).length; let S := (C inst.index).sizeBound
        p0 L + p1 L + p2 L +
          pSC (2 * S + W inst.index + s.remaining + pL0 L) +
          pSC (2 * S + W inst.index + s.remaining + pL1 L) +
          pSC (2 * S + W inst.index + s.remaining + pL2 L) +
          pP (7 * ((encNat inst.modulus).length + 1) + 3)) := by
  intro encWork
  let sz (w : (Instance I × CoreState) × List ℕ) : ℕ :=
    let ⟨⟨inst, s⟩, _⟩ := w
    W inst.index + (C inst.index).sizeBound + s.remaining + (encWork w).length
  have hW : PolyBounded sz (fun w => let ⟨⟨inst, _⟩, _⟩ := w; W inst.index) :=
    PolyBounded.self.mono fun ⟨⟨_, _⟩, _⟩ => by dsimp only [sz]; omega
  have hS : PolyBounded sz (fun w => let ⟨⟨inst, _⟩, _⟩ := w; (C inst.index).sizeBound) :=
    PolyBounded.self.mono fun ⟨⟨_, _⟩, _⟩ => by dsimp only [sz]; omega
  have hR : PolyBounded sz (fun w => let ⟨⟨_, s⟩, _⟩ := w; s.remaining) :=
    PolyBounded.self.mono fun ⟨⟨_, _⟩, _⟩ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun w => (encWork w).length) :=
    PolyBounded.self.mono fun ⟨⟨_, _⟩, _⟩ => by dsimp only [sz]; omega
  have hm (w : (Instance I × CoreState) × List ℕ) :
      (let ⟨⟨inst, _⟩, _⟩ := w; (encNat inst.modulus).length) ≤ (encWork w).length := by
    rcases w with ⟨⟨inst, s⟩, tbl⟩
    enc_len [encWork, encInstance_apply, encInstanceFields]
  growth_poly [hW, hS, hR, hL, hm]

private theorem exists_cert_coreWorkSC3 {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool}
    (acc : CoreWidthAccess encI C) (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    let encWork := encProd (encProd (encInstance I encI) encCoreState) encNatList
    ∃ (c : NativeCertificate
          (fun w : (Instance I × CoreState) × List ℕ =>
            [coreWorkSCVal C wiring w 0, coreWorkSCVal C wiring w 1, coreWorkSCVal C wiring w 2])
          encWork encNatList)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ w : (Instance I × CoreState) × List ℕ, let ⟨⟨inst, s⟩, _⟩ := w
        let sz := W inst.index + (C inst.index).sizeBound + s.remaining + (encWork w).length
        c.time w ≤ P sz ∧ c.space w ≤ P sz := by
  intro encWork
  obtain ⟨cSC, pSC, hpSC, hmSC, hbSC⟩ := exists_cert_sumcheckRoundCoeffQuery W cw hpw hmw hcw
  have hM0 := coreWorkSCQuery_polyTime acc 0
  have hM1 := coreWorkSCQuery_polyTime acc 1
  have hM2 := coreWorkSCQuery_polyTime acc 2
  let c : NativeCertificate _ encWork encNatList :=
    (NativeCertificate.ofPolyTime pack3Nat_polyTime).comp
      (((cSC.comp (NativeCertificate.ofPolyTime hM0)).prod
        (cSC.comp (NativeCertificate.ofPolyTime hM1))).prod
        (cSC.comp (NativeCertificate.ofPolyTime hM2)))
  obtain ⟨p0, hp0, hm0, hb0⟩ := exists_mono_poly_cert hM0
  obtain ⟨p1, hp1, hm1, hb1⟩ := exists_mono_poly_cert hM1
  obtain ⟨p2, hp2, hm2, hb2⟩ := exists_mono_poly_cert hM2
  obtain ⟨pL0, hpL0, hmL0, hbL0⟩ := exists_mono_poly hM0.polyBounded_length
  obtain ⟨pL1, hpL1, hmL1, hbL1⟩ := exists_mono_poly hM1.polyBounded_length
  obtain ⟨pL2, hpL2, hmL2, hbL2⟩ := exists_mono_poly hM2.polyBounded_length
  obtain ⟨pP, hpP, hmP, hbP⟩ := exists_mono_poly_cert pack3Nat_polyTime
  let B (w : (Instance I × CoreState) × List ℕ) : ℕ :=
    let ⟨⟨inst, s⟩, _⟩ := w
    let L := (encWork w).length; let S := (C inst.index).sizeBound
    p0 L + p1 L + p2 L +
      pSC (2 * S + W inst.index + s.remaining + pL0 L) +
      pSC (2 * S + W inst.index + s.remaining + pL1 L) +
      pSC (2 * S + W inst.index + s.remaining + pL2 L) +
      pP (7 * ((encNat inst.modulus).length + 1) + 3)
  have hleB (w : (Instance I × CoreState) × List ℕ) : c.time w ≤ B w ∧ c.space w ≤ B w := by
    rcases w with ⟨⟨inst, s⟩, tbl⟩
    have hki := LayeredCircuit.two_pow_width_le_sizeBound (C inst.index)
      (Nat.min_le_right (s.remaining - 1) (C inst.index).depth)
    have hko := LayeredCircuit.two_pow_width_le_sizeBound (C inst.index)
      (Nat.min_le_right (s.remaining - 1 + 1) (C inst.index).depth)
    have hsc (d : ℕ) (pLd : ℕ → ℕ)
        (hld : (encSumcheckRoundQuery I encI (coreWorkSCQuery C ((inst, s), tbl) d)).length ≤
          pLd (encWork ((inst, s), tbl)).length) :=
      (hbSC (coreWorkSCQuery C ((inst, s), tbl) d)).imp
        (·.trans (hmSC (b := 2 * (C inst.index).sizeBound + W inst.index + s.remaining +
          pLd (encWork ((inst, s), tbl)).length) (by
            dsimp only [coreWorkSCQuery] at hld ⊢; omega)))
        (·.trans (hmSC (b := 2 * (C inst.index).sizeBound + W inst.index + s.remaining +
          pLd (encWork ((inst, s), tbl)).length) (by
            dsimp only [coreWorkSCQuery] at hld ⊢; omega)))
    have hsc0 := hsc 0 pL0 (hbL0 ((inst, s), tbl))
    have hsc1 := hsc 1 pL1 (hbL1 ((inst, s), tbl))
    have hsc2 := hsc 2 pL2 (hbL2 ((inst, s), tbl))
    have hp3 := (hbP _).imp (·.trans (hmP (length_encProd_coreWorkSC3 C wiring ((inst, s), tbl))))
      (·.trans (hmP (length_encProd_coreWorkSC3 C wiring ((inst, s), tbl))))
    have h0 := hb0 ((inst, s), tbl)
    have h1 := hb1 ((inst, s), tbl)
    have h2 := hb2 ((inst, s), tbl)
    dsimp only [c, NativeCertificate.comp, NativeCertificate.prod, Function.comp_apply,
      coreWorkSCVal, B, encWork] at h0 h1 h2 hsc0 hsc1 hsc2 hp3 ⊢
    exact ⟨by omega, by omega⟩
  obtain ⟨P, hP, hmP, hPle⟩ := exists_mono_poly
    (coreWorkSC3_polyBounded (encI := encI) C W hp0 hp1 hp2 hpL0 hpL1 hpL2 hpSC hpP)
  exact ⟨c, P, hP, hmP, fun w => ⟨(hleB w).1.trans (hPle w), (hleB w).2.trans (hPle w)⟩⟩

private theorem coreWorkMkLN_polyTime {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (acc : CoreWidthAccess encI C) :
    ComputableInPolyTime
      (fun w : (Instance I × CoreState) × List ℕ =>
        let ⟨⟨inst, s⟩, tbl⟩ := w
        let kIn := (C inst.index).width (min (s.remaining - 1) (C inst.index).depth)
        (⟨inst.modulus, kIn, tbl, s.challenges.take kIn, (s.challenges.drop kIn).take kIn⟩ :
          LineCoeffsQuery))
      (encProd (encProd (encInstance I encI) encCoreState) encNatList) encLineCoeffsQuery := by
  let encMid := encProd (encInstance I encI) encCoreState
  have hm := fst encMid encNatList; have htbl := snd encMid encNatList
  have hinst := (fst (encInstance I encI) encCoreState).comp hm
  have hs := (snd (encInstance I encI) encCoreState).comp hm
  have hkIn := acc.widthCapped.comp ((encInstance_index_polyTime I encI hinst).prod
    (binary_sub' (encCoreState_remaining_polyTime hs) (const 1)))
  have hch := encCoreState_challenges_polyTime hs
  exact encLineCoeffsQuery_mk_polyTime (encInstance_modulus_polyTime I encI hinst) hkIn htbl
    (listTakeWithInput hch hkIn) (listTakeWithInput (listDropWithInput hch hkIn) hkIn)

private theorem coreWorkIsSC_polyTime {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (acc : CoreWidthAccess encI C) :
    ComputableInPolyTime
      (fun w : (Instance I × CoreState) × List ℕ =>
        let ⟨⟨inst, s⟩, _⟩ := w
        decide (s.challenges.length <
          2 * (C inst.index).width (min (s.remaining - 1) (C inst.index).depth)))
      (encProd (encProd (encInstance I encI) encCoreState) encNatList) encBool := by
  let encMid := encProd (encInstance I encI) encCoreState
  have hm := fst encMid encNatList
  have hinst := (fst (encInstance I encI) encCoreState).comp hm
  have hs := (snd (encInstance I encI) encCoreState).comp hm
  have hkIn := acc.widthCapped.comp ((encInstance_index_polyTime I encI hinst).prod
    (binary_sub' (encCoreState_remaining_polyTime hs) (const 1)))
  exact binary_lt' (unary_to_binary.comp ((length_list encNat).comp
    (encCoreState_challenges_polyTime hs))) (unary_to_binary.comp (unary_mul' (const 2) hkIn))

private theorem exists_cert_coreWorkCoeffs {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool}
    (acc : CoreWidthAccess encI C) (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    let encWork := encProd (encProd (encInstance I encI) encCoreState) encNatList
    ∃ (c : NativeCertificate (coreWorkCoeffs C wiring) encWork encNatList)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ w : (Instance I × CoreState) × List ℕ, let ⟨⟨inst, s⟩, _⟩ := w
        let sz := W inst.index + (C inst.index).sizeBound + s.remaining + (encWork w).length
        c.time w ≤ P sz ∧ c.space w ≤ P sz := by
  intro encWork
  obtain ⟨cSC3, pSC3, hpSC3, hmSC3, hbSC3⟩ := exists_cert_coreWorkSC3 acc W cw hpw hmw hcw
  obtain ⟨cLN, pLN, hpLN, hmLN, hbLN⟩ := exists_cert_linePolyCoeffs
  have hMkLN_pt := coreWorkMkLN_polyTime acc
  have hIsSC_pt := coreWorkIsSC_polyTime acc
  let c : NativeCertificate (coreWorkCoeffs C wiring) encWork encNatList :=
    (NativeCertificate.branch (NativeCertificate.ofPolyTime hIsSC_pt)
      cSC3 (cLN.comp (NativeCertificate.ofPolyTime hMkLN_pt))).congr fun ⟨⟨_, _⟩, _⟩ => by
        simp [coreWorkCoeffs]
  obtain ⟨pIs, hpIs, hmIs, hbIs⟩ := exists_mono_poly_cert hIsSC_pt
  obtain ⟨pML, hpML, hmML, hbML⟩ := exists_mono_poly_cert hMkLN_pt
  obtain ⟨pMLL, hpMLL, hmMLL, hbMLL⟩ := exists_mono_poly hMkLN_pt.polyBounded_length
  let sz (w : (Instance I × CoreState) × List ℕ) : ℕ :=
    let ⟨⟨inst, s⟩, _⟩ := w
    W inst.index + (C inst.index).sizeBound + s.remaining + (encWork w).length
  let B (w : (Instance I × CoreState) × List ℕ) : ℕ :=
    let ⟨⟨inst, _⟩, _⟩ := w; let L := (encWork w).length
    pIs L + pSC3 (sz w) + pML L + pLN ((C inst.index).sizeBound + pMLL L)
  have hleB (w : (Instance I × CoreState) × List ℕ) : c.time w ≤ B w ∧ c.space w ≤ B w := by
    rcases w with ⟨⟨inst, s⟩, tbl⟩
    have hIs := hbIs ((inst, s), tbl); have hSC := hbSC3 ((inst, s), tbl)
    have hML := hbML ((inst, s), tbl); have hMLL := hbMLL ((inst, s), tbl)
    have hki := LayeredCircuit.two_pow_width_le_sizeBound (C inst.index)
      (Nat.min_le_right (s.remaining - 1) (C inst.index).depth)
    let kIn := (C inst.index).width (min (s.remaining - 1) (C inst.index).depth)
    have hLN := hbLN ⟨inst.modulus, kIn, tbl, s.challenges.take kIn,
      (s.challenges.drop kIn).take kIn⟩
    dsimp only [kIn] at hMLL hLN
    have hLNt := hLN.1.trans (hmLN (Nat.add_le_add hki hMLL))
    have hLNs := hLN.2.trans (hmLN (Nat.add_le_add hki hMLL))
    dsimp only [c, NativeCertificate.congr, NativeCertificate.branch, NativeCertificate.comp,
      Function.comp_apply, B, sz, encWork] at hIs hSC hML hLNt hLNs ⊢
    split_ifs <;> exact ⟨by omega, by omega⟩
  have hpb : PolyBounded sz B := by
    have hS : PolyBounded sz (fun w => let ⟨⟨inst, _⟩, _⟩ := w; (C inst.index).sizeBound) :=
      PolyBounded.self.mono fun ⟨⟨_, _⟩, _⟩ => by dsimp only [sz]; omega
    have hL : PolyBounded sz (fun w => (encWork w).length) :=
      PolyBounded.self.mono fun ⟨⟨_, _⟩, _⟩ => by dsimp only [sz]; omega
    dsimp only [B]; growth_poly [hS, hL]
  obtain ⟨P, hP, hmP, hPle⟩ := exists_mono_poly hpb
  exact ⟨c, P, hP, hmP, fun w => ⟨(hleB w).1.trans (hPle w), (hleB w).2.trans (hPle w)⟩⟩

private theorem length_encNatList_coreWorkCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (w : (Instance I × CoreState) × List ℕ) :
    let ⟨⟨inst, _⟩, _⟩ := w
    (encNatList (coreWorkCoeffs C wiring w)).length ≤
      ((C inst.index).sizeBound + 3) * (2 * ((encNat inst.modulus).length + 1) + 1) := by
  rcases w with ⟨⟨inst, s⟩, tbl⟩
  have hMod (c : ℕ) (hc : c < max inst.modulus 1) :
      (encNat c).length ≤ (encNat inst.modulus).length + 1 :=
    (length_encNat_mono hc.le).trans (length_encNat_max_one _)
  dsimp only [coreWorkCoeffs]
  split_ifs
  · refine (length_encList_le encNat _ (b := (encNat inst.modulus).length + 1) fun v hv => ?_).trans
      (by simp only [List.length_cons, List.length_nil]; exact Nat.mul_le_mul_right _ (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;>
      exact hMod _ (by
        dsimp only [coreWorkSCVal, coreWorkSCQuery]; rw [modSum_eq_sum_mod]
        exact Nat.mod_lt _ (by omega))
  · refine (length_encList_le encNat _ (b := (encNat inst.modulus).length + 1) fun v hv =>
      hMod _ (mem_linePolyCoeffs_lt _ _ _ _ _ hv)).trans ?_
    rw [length_linePolyCoeffs]
    have hki : (C inst.index).width (min (s.remaining - 1) (C inst.index).depth) ≤
        (C inst.index).sizeBound :=
      Nat.lt_two_pow_self.le.trans
        (LayeredCircuit.two_pow_width_le_sizeBound _ (Nat.min_le_right _ _))
    exact Nat.mul_le_mul_right _ (by omega)

private theorem length_encNatList_evalLayerTableCapped {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : EvalLayerQuery I) :
    (encNatList (evalLayerTableCapped C wiring q)).length ≤
      (C q.index).sizeBound * (2 * ((encNat q.modulus).length + 1) + 1) := by
  have heq : evalLayerTableCapped C wiring q =
      evalLayerTable C wiring q.index q.modulus q.input (min q.target (C q.index).depth) := by
    have h := evalLayerTableCapped_eq C wiring
      ⟨q.index, q.modulus, q.input, min q.target (C q.index).depth⟩ (Nat.min_le_right _ _)
    dsimp only [evalLayerTableCapped] at h ⊢
    rwa [Nat.min_eq_left (Nat.min_le_right _ _)] at h
  rw [heq]
  refine (length_encList_le encNat _ (b := (encNat q.modulus).length + 1) fun v hv =>
    (length_encNat_mono (mem_evalLayerTable_lt C wiring _ _ _ _ hv).le).trans
      (length_encNat_max_one _)).trans ?_
  rw [length_evalLayerTable]
  exact Nat.mul_le_mul_right _ (LayeredCircuit.two_pow_width_le_sizeBound _ (Nat.min_le_right _ _))

private theorem coreActiveMkEval_polyTime {I : Type} {encI : I ↪ List Bool} :
    ComputableInPolyTime
      (fun m : Instance I × CoreState =>
        (⟨m.1.index, m.1.modulus, m.1.input, m.2.remaining - 1⟩ : EvalLayerQuery I))
      (encProd (encInstance I encI) encCoreState) (encEvalLayerQuery I encI) := by
  have hinst := fst (encInstance I encI) encCoreState
  have hs := snd (encInstance I encI) encCoreState
  exact encEvalLayerQuery_mk_polyTime I encI (encInstance_index_polyTime I encI hinst)
    (encInstance_modulus_polyTime I encI hinst) (encInstance_input_polyTime I encI hinst)
    (binary_sub' (encCoreState_remaining_polyTime hs) (const 1))

private theorem coreActiveReply_polyBounded {I : Type} {encI : I ↪ List Bool}
    (C : I → LayeredCircuit) (W : I → ℕ) {pId pME pMEL pEv pMW pC pER : ℕ → ℕ}
    (hpId : Cslib.PolynomiallyBounded pId) (hpME : Cslib.PolynomiallyBounded pME)
    (hpMEL : Cslib.PolynomiallyBounded pMEL) (hpEv : Cslib.PolynomiallyBounded pEv)
    (hpMW : Cslib.PolynomiallyBounded pMW) (hpC : Cslib.PolynomiallyBounded pC)
    (hpER : Cslib.PolynomiallyBounded pER) :
    let encMid := encProd (encInstance I encI) encCoreState
    let Bw (m : Instance I × CoreState) : ℕ :=
      let ⟨inst, _⟩ := m
      2 * (encMid m).length + 1 +
        (C inst.index).sizeBound * (2 * ((encNat inst.modulus).length + 1) + 1)
    let Bc (m : Instance I × CoreState) : ℕ :=
      let ⟨inst, _⟩ := m
      2 * (encNat inst.modulus).length + 1 +
        ((C inst.index).sizeBound + 3) * (2 * ((encNat inst.modulus).length + 1) + 1)
    PolyBounded
      (fun m : Instance I × CoreState =>
        let ⟨inst, s⟩ := m
        W inst.index + (C inst.index).sizeBound + s.remaining + (encMid m).length)
      (fun m : Instance I × CoreState =>
        let ⟨inst, s⟩ := m; let L := (encMid m).length
        pId L + pME L + pEv (W inst.index + (C inst.index).sizeBound + pMEL L) +
          pMW (Bw m) + pC (W inst.index + (C inst.index).sizeBound + s.remaining + Bw m) +
          pER (Bc m)) := by
  intro encMid Bw Bc
  let sz (m : Instance I × CoreState) : ℕ :=
    let ⟨inst, s⟩ := m
    W inst.index + (C inst.index).sizeBound + s.remaining + (encMid m).length
  have hW : PolyBounded sz (fun m => W m.1.index) :=
    PolyBounded.self.mono fun ⟨_, _⟩ => by dsimp only [sz]; omega
  have hS : PolyBounded sz (fun m => (C m.1.index).sizeBound) :=
    PolyBounded.self.mono fun ⟨_, _⟩ => by dsimp only [sz]; omega
  have hR : PolyBounded sz (fun m => m.2.remaining) :=
    PolyBounded.self.mono fun ⟨_, _⟩ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun m => (encMid m).length) :=
    PolyBounded.self.mono fun ⟨_, _⟩ => by dsimp only [sz]; omega
  have hm (m : Instance I × CoreState) : (encNat m.1.modulus).length ≤ (encMid m).length := by
    enc_len [encMid, encInstance_apply, encInstanceFields]
  dsimp only [Bw, Bc]; growth_poly [hW, hS, hR, hL, hm]

private theorem exists_cert_coreActiveReply {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool}
    (acc : CoreWidthAccess encI C) (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    let encMid := encProd (encInstance I encI) encCoreState
    ∃ (c : NativeCertificate (coreActiveReply C wiring) encMid encBits)
      (P : ℕ → ℕ), Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ∀ m : Instance I × CoreState, let ⟨inst, s⟩ := m
        let sz := W inst.index + (C inst.index).sizeBound + s.remaining + (encMid m).length
        c.time m ≤ P sz ∧ c.space m ≤ P sz := by
  intro encMid
  let encWork := encProd encMid encNatList
  obtain ⟨cEval, pEv, hpEv, hmEv, hbEv⟩ := exists_cert_evalLayerTableCapped acc W cw hpw hmw hcw
  obtain ⟨cCoeffs, pC, hpC, hmC, hbC⟩ := exists_cert_coreWorkCoeffs acc W cw hpw hmw hcw
  have hMkEval_pt := coreActiveMkEval_polyTime (I := I) (encI := encI)
  have hModW_pt : ComputableInPolyTime
      (fun w : (Instance I × CoreState) × List ℕ => let ⟨⟨inst, _⟩, _⟩ := w; inst.modulus)
      encWork encNat :=
    encInstance_modulus_polyTime I encI ((fst (encInstance I encI) encCoreState).comp
      (fst encMid encNatList))
  let cWork := (NativeCertificate.ofPolyTime (id' (encIn := encMid))).prod
    (cEval.comp (NativeCertificate.ofPolyTime hMkEval_pt))
  let cEnc := (NativeCertificate.ofPolyTime computableInPolyTime_encodeResidues).comp
    ((NativeCertificate.ofPolyTime hModW_pt).prod cCoeffs)
  let c : NativeCertificate (coreActiveReply C wiring) encMid encBits :=
    (cEnc.comp cWork).congr fun ⟨_, _⟩ => rfl
  obtain ⟨pId, hpId, hmId, hbId⟩ := exists_mono_poly_cert (id' (encIn := encMid))
  obtain ⟨pME, hpME, hmME, hbME⟩ := exists_mono_poly_cert hMkEval_pt
  obtain ⟨pMEL, hpMEL, hmMEL, hbMEL⟩ := exists_mono_poly hMkEval_pt.polyBounded_length
  obtain ⟨pMW, hpMW, hmMW, hbMW⟩ := exists_mono_poly_cert hModW_pt
  obtain ⟨pER, hpER, hmER, hbER⟩ := exists_mono_poly_cert computableInPolyTime_encodeResidues
  let Bw (m : Instance I × CoreState) : ℕ :=
    2 * (encMid m).length + 1 +
      (C m.1.index).sizeBound * (2 * ((encNat m.1.modulus).length + 1) + 1)
  let Bc (m : Instance I × CoreState) : ℕ :=
    2 * (encNat m.1.modulus).length + 1 +
      ((C m.1.index).sizeBound + 3) * (2 * ((encNat m.1.modulus).length + 1) + 1)
  let B (m : Instance I × CoreState) : ℕ :=
    pId (encMid m).length + pME (encMid m).length +
      pEv (W m.1.index + (C m.1.index).sizeBound + pMEL (encMid m).length) +
      pMW (Bw m) + pC (W m.1.index + (C m.1.index).sizeBound + m.2.remaining + Bw m) + pER (Bc m)
  have hleB (m : Instance I × CoreState) : c.time m ≤ B m ∧ c.space m ≤ B m := by
    rcases m with ⟨inst, s⟩
    set qE : EvalLayerQuery I := ⟨inst.index, inst.modulus, inst.input, s.remaining - 1⟩
    set w : (Instance I × CoreState) × List ℕ := ((inst, s), evalLayerTableCapped C wiring qE)
    have hwL : (encWork w).length ≤ Bw (inst, s) := by
      rw [length_encProd]
      exact Nat.add_le_add_left (length_encNatList_evalLayerTableCapped C wiring qE) _
    have hEArg : (encProd encNat encNatList (inst.modulus, coreWorkCoeffs C wiring w)).length ≤
        Bc (inst, s) := by
      rw [length_encProd]
      exact Nat.add_le_add_left (length_encNatList_coreWorkCoeffs C wiring w) _
    have h1 := hbId (inst, s)
    have h2 := hbME (inst, s)
    have h3 := (hbEv qE).imp (·.trans (hmEv (Nat.add_le_add_left (hbMEL (inst, s)) _)))
      (·.trans (hmEv (Nat.add_le_add_left (hbMEL (inst, s)) _)))
    have h4 := (hbMW w).imp (·.trans (hmMW hwL)) (·.trans (hmMW hwL))
    have h5 := (hbC w).imp (·.trans (hmC (Nat.add_le_add_left hwL _)))
      (·.trans (hmC (Nat.add_le_add_left hwL _)))
    have h6 := (hbER _).imp (·.trans (hmER hEArg)) (·.trans (hmER hEArg))
    dsimp only [c, cEnc, cWork, NativeCertificate.congr, NativeCertificate.comp,
      NativeCertificate.prod, Function.comp_apply, B, w, qE, encMid] at h1 h2 h3 h4 h5 h6 ⊢
    exact ⟨by omega, by omega⟩
  obtain ⟨P, hP, hmP, hPle⟩ := exists_mono_poly
    (coreActiveReply_polyBounded (encI := encI) C W hpId hpME hpMEL hpEv hpMW hpC hpER)
  exact ⟨c, P, hP, hmP, fun m => ⟨(hleB m).1.trans (hPle m), (hleB m).2.trans (hPle m)⟩⟩

private theorem coreHistoryReply_eq_branch {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (x : Instance I × (Interaction.History × List Bool)) :
    (let m := (x.1, coreStateOfHistory C x.1 x.2.1)
      if (!m.2.started || decide (m.2.remaining = 0) || m.2.awaitingChallenge) = true then []
      else coreActiveReply C wiring m) = coreHistoryReply C wiring x.1 x.2.1 x.2.2 := by
  dsimp only [coreHistoryReply, coreReply, coreActiveReply, coreWorkCoeffs, coreWorkSCVal,
    coreWorkSCQuery]
  have hrem := coreStateOfHistory_remaining_le C x.1 x.2.1
  set s := coreStateOfHistory C x.1 x.2.1
  cases hst : s.started <;> cases hwt : s.awaitingChallenge <;> by_cases hr0 : s.remaining = 0
  all_goals simp only [hr0, Bool.not_false, Bool.not_true, Bool.or_true, Bool.or_false,
    decide_true, decide_false, ↓reduceIte]
  have hi_lt : s.remaining - 1 < (C x.1.index).depth := by omega
  have hmin1 : min (s.remaining - 1) (C x.1.index).depth = s.remaining - 1 :=
    Nat.min_eq_left hi_lt.le
  have hmin2 : min (s.remaining - 1 + 1) (C x.1.index).depth = s.remaining - 1 + 1 :=
    Nat.min_eq_left (by omega)
  have hev := evalLayerTableCapped_eq C wiring
    ⟨x.1.index, x.1.modulus, x.1.input, s.remaining - 1⟩ hi_lt.le
  dsimp only at hev
  simp only [hev, hmin1, hmin2]
  by_cases hlt : s.challenges.length < 2 * (C x.1.index).width (s.remaining - 1)
  · simp only [hlt, ↓reduceIte, sumcheckRoundCoeffs, sumcheckRoundCoeff, List.map_cons,
      List.map_nil]
  · simp only [hlt, ↓reduceIte]

private theorem coreSkip_polyTime {I : Type} {encI : I ↪ List Bool} :
    ComputableInPolyTime
      (fun m : Instance I × CoreState =>
        !m.2.started || decide (m.2.remaining = 0) || m.2.awaitingChallenge)
      (encProd (encInstance I encI) encCoreState) encBool := by
  have hs := snd (encInstance I encI) encCoreState
  have hns : ComputableInPolyTime (fun m : Instance I × CoreState => !m.2.started)
      (encProd (encInstance I encI) encCoreState) encBool :=
    (ite' (encCoreState_started_polyTime hs) (const (encOut := encBool) false)
      (const (encOut := encBool) true)).of_enc_eq fun m => by cases m.2.started <;> rfl
  exact bool_or.comp ((bool_or.comp (hns.prod
    (decide_eq' (encCoreState_remaining_polyTime hs) (const 0)))).prod
    (encCoreState_awaitingChallenge_polyTime hs))

private theorem exists_computableInO_coreHistoryReply_of_access {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool}
    (acc : CoreWidthAccess encI C) (W : I → ℕ)
    (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool)
    {pw : ℕ → ℕ} (hpw : Cslib.PolynomiallyBounded pw) (hmw : Monotone pw)
    (hcw : ∀ q : WiringQuery I,
      cw.time q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length) ∧
      cw.space q ≤ pw (W q.index + q.layer + (encWiringQuery I encI encNat q).length)) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun x : Instance I × (Interaction.History × List Bool) =>
          coreHistoryReply C wiring x.1 x.2.1 x.2.2)
        (Interaction.encReplyInput (encInstance I encI)) encBits
        (fun x => P (W x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length))
        (fun x => P (W x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length)) := by
  let encIn := Interaction.encReplyInput (encInstance I encI)
  let encHist := encList (encProd encBits encBits)
  let encMid := encProd (encInstance I encI) encCoreState
  obtain ⟨cActive, pAct, hpAct, hmAct, hbAct⟩ := exists_cert_coreActiveReply acc W cw hpw hmw hcw
  have hPre_pt : ComputableInPolyTime
      (fun x : Instance I × (Interaction.History × List Bool) =>
        (x.1, coreStateOfHistory C x.1 x.2.1)) encIn encMid :=
    (fst _ _).prod ((computableInPolyTime_coreStateOfHistory acc).comp
      ((fst _ _).prod ((fst encHist encBits).comp (snd _ _))))
  let cMid := NativeCertificate.branch
    (NativeCertificate.ofPolyTime (coreSkip_polyTime (I := I) (encI := encI)))
    (NativeCertificate.const []) cActive
  let cFull : NativeCertificate
      (fun x : Instance I × (Interaction.History × List Bool) =>
        coreHistoryReply C wiring x.1 x.2.1 x.2.2) encIn encBits :=
    (cMid.comp (NativeCertificate.ofPolyTime hPre_pt)).congr (coreHistoryReply_eq_branch C wiring)
  obtain ⟨pPre, hpPre, hmPre, hbPre⟩ := exists_mono_poly_cert hPre_pt
  obtain ⟨pPreL, hpPreL, hmPreL, hbPreL⟩ := exists_mono_poly hPre_pt.polyBounded_length
  obtain ⟨pSk, hpSk, hmSk, hbSk⟩ :=
    exists_mono_poly_cert (coreSkip_polyTime (I := I) (encI := encI))
  let sz (x : Instance I × (Interaction.History × List Bool)) : ℕ :=
    W x.1.index + (C x.1.index).sizeBound + (encIn x).length
  let B (x : Instance I × (Interaction.History × List Bool)) : ℕ :=
    let L := (encIn x).length; let LM := pPreL L
    pPre L + pSk LM + LM +
      pAct (W x.1.index + (C x.1.index).sizeBound + (C x.1.index).sizeBound + LM)
  have hleB (x : Instance I × (Interaction.History × List Bool)) :
      cFull.time x ≤ B x ∧ cFull.space x ≤ B x := by
    have hrem := (coreStateOfHistory_remaining_le C x.1 x.2.1).trans
      (LayeredCircuit.depth_le_sizeBound _)
    have hmL : (encMid (x.1, coreStateOfHistory C x.1 x.2.1)).length ≤ pPreL (encIn x).length :=
      hbPreL x
    have h1 := hbPre x
    have h2 := (hbSk _).imp (·.trans (hmSk hmL)) (·.trans (hmSk hmL))
    have h3 := (hbAct (x.1, coreStateOfHistory C x.1 x.2.1)).imp
      (·.trans (hmAct (b := W x.1.index + (C x.1.index).sizeBound + (C x.1.index).sizeBound +
        pPreL (encIn x).length) (by dsimp only [encMid] at hmL; omega)))
      (·.trans (hmAct (b := W x.1.index + (C x.1.index).sizeBound + (C x.1.index).sizeBound +
        pPreL (encIn x).length) (by dsimp only [encMid] at hmL; omega)))
    dsimp only [cFull, cMid, NativeCertificate.congr, NativeCertificate.comp,
      NativeCertificate.branch, NativeCertificate.const, NativeCertificate.linear,
      Function.comp_apply, B, encMid] at hmL ⊢
    split_ifs <;> exact ⟨by omega, by omega⟩
  have hpb : PolyBounded sz B := by
    have hW : PolyBounded sz (fun x => W x.1.index) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have hS : PolyBounded sz (fun x => (C x.1.index).sizeBound) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have hL : PolyBounded sz (fun x => (encIn x).length) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    dsimp only [B]; growth_poly [hW, hS, hL]
  obtain ⟨P, hP, hmP, hPle⟩ := exists_mono_poly hpb
  dsimp only [sz] at hPle
  exact ⟨P, hP, hmP, cFull.computes.mono_le
    (fun x => (hleB x).1.trans (hPle x)) (fun x => (hleB x).2.trans (hPle x))⟩

private theorem exists_wiringCert_of_unaryIndex {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool) :
    ∃ (cw : NativeCertificate wiring (encWiringQuery ℕ encNat encNat) encBool) (pw : ℕ → ℕ),
      Cslib.PolynomiallyBounded pw ∧ Monotone pw ∧
      ∀ q : WiringQuery ℕ,
        cw.time q ≤ pw (q.index + q.layer + (encWiringQuery ℕ encNat encNat q).length) ∧
        cw.space q ≤ pw (q.index + q.layer + (encWiringQuery ℕ encNat encNat q).length) := by
  obtain ⟨cU, pU, hpU, hmU, hbU⟩ := exists_natToUnary_cert
  let encIn := encWiringQuery ℕ encNat encNat
  let encOut := encWiringQuery ℕ encUnary encNat
  have hRest_pt : ComputableInPolyTime
      (fun q : WiringQuery ℕ => (q.gate, q.layer, q.outGate, q.leftGate, q.rightGate))
      encIn (encProd encGate (encProd encNat (encProd encBits (encProd encBits encBits)))) :=
    (encWiringQuery_gate_polyTime ℕ encNat encNat id').prod
      ((encWiringQuery_layer_polyTime ℕ encNat encNat id').prod
        ((encWiringQuery_outGate_polyTime ℕ encNat encNat id').prod
          ((encWiringQuery_leftGate_polyTime ℕ encNat encNat id').prod
            (encWiringQuery_rightGate_polyTime ℕ encNat encNat id'))))
  let cIdx := cU.comp
    (NativeCertificate.ofPolyTime (encWiringQuery_index_polyTime ℕ encNat encNat id'))
  let cReenc : NativeCertificate (id : WiringQuery ℕ → WiringQuery ℕ) encIn encOut :=
    ⟨_, _, (cIdx.prod (NativeCertificate.ofPolyTime hRest_pt)).computes.of_enc_eq fun q =>
      (encWiringQuery_apply ℕ encUnary encNat q).symm⟩
  let cw := (NativeCertificate.ofPolyTime hlookup.computableInPolyTime).comp cReenc
  obtain ⟨pL, hpL, hmL, hbL⟩ := exists_mono_poly_cert hlookup.computableInPolyTime
  obtain ⟨pIdx, hpIdx, hmIdx, hbIdx⟩ :=
    exists_mono_poly_cert (encWiringQuery_index_polyTime ℕ encNat encNat id')
  obtain ⟨pR, hpR, hmR, hbR⟩ := exists_mono_poly_cert hRest_pt
  let sz (q : WiringQuery ℕ) : ℕ := q.index + q.layer + (encIn q).length
  have hlen_out (q : WiringQuery ℕ) : (encOut q).length ≤ 2 * q.index + (encIn q).length + 2 := by
    simp only [encOut, encIn, encWiringQuery_apply, length_encProd, encUnary_apply,
      List.length_replicate]
    omega
  have hpb : PolyBounded sz (fun q => cw.time q + cw.space q) := by
    have hI : PolyBounded sz (fun q => q.index) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have hL : PolyBounded sz (fun q => (encIn q).length) :=
      PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
    have hbd (q : WiringQuery ℕ) : cw.time q + cw.space q ≤
        2 * (pIdx (encIn q).length + pU q.index + pR (encIn q).length +
          pL (2 * q.index + (encIn q).length + 2)) := by
      have h1 := hbIdx q; have h2 := hbU q.index; have h3 := hbR q
      have h4 := (hbL q).imp (·.trans (hmL (hlen_out q))) (·.trans (hmL (hlen_out q)))
      dsimp only [encIn] at h1 h3 h4
      dsimp only [cw, cReenc, cIdx, NativeCertificate.comp, NativeCertificate.prod,
        Function.comp_apply, id, encIn]
      omega
    have hR : PolyBounded sz (fun q =>
        2 * (pIdx (encIn q).length + pU q.index + pR (encIn q).length +
          pL (2 * q.index + (encIn q).length + 2))) := by
      growth_poly [hI, hL]
    exact hR.mono hbd
  obtain ⟨pw, hpw, hmw, hle⟩ := exists_mono_poly hpb
  dsimp only [sz, encIn] at hle
  exact ⟨cw, pw, hpw, hmw, fun q => ⟨by have := hle q; omega, by have := hle q; omega⟩⟩

private theorem exists_wiringCert_of_unaryLayer {I : Type} {encI : I ↪ List Bool}
    {wiring : WiringQuery I → Bool}
    (hlookup : ComputableInLogSpace wiring (encWiringQuery I encI encUnary) encBool) :
    ∃ (cw : NativeCertificate wiring (encWiringQuery I encI encNat) encBool) (pw : ℕ → ℕ),
      Cslib.PolynomiallyBounded pw ∧ Monotone pw ∧
      ∀ q : WiringQuery I,
        cw.time q ≤ pw (0 + q.layer + (encWiringQuery I encI encNat q).length) ∧
        cw.space q ≤ pw (0 + q.layer + (encWiringQuery I encI encNat q).length) := by
  obtain ⟨cU, pU, hpU, hmU, hbU⟩ := exists_natToUnary_cert
  let encIn := encWiringQuery I encI encNat
  let encOut := encWiringQuery I encI encUnary
  have hPost_pt : ComputableInPolyTime
      (fun q : WiringQuery I => (q.outGate, q.leftGate, q.rightGate))
      encIn (encProd encBits (encProd encBits encBits)) :=
    (encWiringQuery_outGate_polyTime I encI encNat id').prod
      ((encWiringQuery_leftGate_polyTime I encI encNat id').prod
        (encWiringQuery_rightGate_polyTime I encI encNat id'))
  let cLay := cU.comp
    (NativeCertificate.ofPolyTime (encWiringQuery_layer_polyTime I encI encNat id'))
  let cReenc : NativeCertificate (id : WiringQuery I → WiringQuery I) encIn encOut :=
    ⟨_, _, ((NativeCertificate.ofPolyTime (encWiringQuery_index_polyTime I encI encNat id')).prod
      ((NativeCertificate.ofPolyTime (encWiringQuery_gate_polyTime I encI encNat id')).prod
        (cLay.prod (NativeCertificate.ofPolyTime hPost_pt)))).computes.of_enc_eq fun q =>
      (encWiringQuery_apply I encI encUnary q).symm⟩
  let cw := (NativeCertificate.ofPolyTime hlookup.computableInPolyTime).comp cReenc
  obtain ⟨pL, hpL, hmL, hbL⟩ := exists_mono_poly_cert hlookup.computableInPolyTime
  obtain ⟨pI, hpI, hmI, hbI⟩ :=
    exists_mono_poly_cert (encWiringQuery_index_polyTime I encI encNat id')
  obtain ⟨pG, hpG, hmG, hbG⟩ :=
    exists_mono_poly_cert (encWiringQuery_gate_polyTime I encI encNat id')
  obtain ⟨pLy, hpLy, hmLy, hbLy⟩ :=
    exists_mono_poly_cert (encWiringQuery_layer_polyTime I encI encNat id')
  obtain ⟨pP, hpP, hmP, hbP⟩ := exists_mono_poly_cert hPost_pt
  let sz (q : WiringQuery I) : ℕ := 0 + q.layer + (encIn q).length
  have hlen_out (q : WiringQuery I) : (encOut q).length ≤ 2 * q.layer + (encIn q).length + 2 := by
    simp only [encOut, encIn, encWiringQuery_apply, length_encProd, encUnary_apply,
      List.length_replicate]
    omega
  have hpb : PolyBounded sz (fun q => cw.time q + cw.space q) := by
    have hLay : PolyBounded sz (fun q => q.layer) :=
      PolyBounded.self.mono fun q => by
        dsimp only [sz]
        omega
    have hL : PolyBounded sz (fun q => (encIn q).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    have hbd (q : WiringQuery I) : cw.time q + cw.space q ≤
        2 * (pI (encIn q).length + pG (encIn q).length + pLy (encIn q).length + pU q.layer +
          pP (encIn q).length + pL (2 * q.layer + (encIn q).length + 2)) := by
      have h1 := hbI q
      have h2 := hbG q
      have h3 := hbLy q
      have h4 := hbU q.layer
      have h5 := hbP q
      have h6 := (hbL q).imp (·.trans (hmL (hlen_out q))) (·.trans (hmL (hlen_out q)))
      dsimp only [encIn] at h1 h2 h3 h5 h6
      dsimp only [cw, cReenc, cLay, NativeCertificate.comp, NativeCertificate.prod,
        Function.comp_apply, id, encIn]
      omega
    exact (show PolyBounded sz _ by growth_poly [hLay, hL]).mono hbd
  obtain ⟨pw, hpw, hmw, hle⟩ := exists_mono_poly hpb
  exact ⟨cw, pw, hpw, hmw, fun q =>
    ⟨Nat.le_trans (Nat.le_add_right _ _) (hle q), Nat.le_trans (Nat.le_add_left _ _) (hle q)⟩⟩

/-- **Native `poly(S, log p, |enc inst|)` runtime certificate for the core GKR honest prover**
under binary-layer / unary-index log-space wiring (the `exists_time_uniformVerifier_of_paddedWiring`
setup). Each message of `coreHistoryProver C wiring inst` is computed deterministically in time and
space polynomial in `inst.index + (C inst.index).sizeBound + |encReplyInput|`. -/
theorem exists_computableInO_coreHistoryReply_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun x : Instance ℕ × (Interaction.History × List Bool) =>
          coreHistoryReply C wiring x.1 x.2.1 x.2.2)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits
        (fun x => P (x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance ℕ encNat) x).length))
        (fun x => P (x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance ℕ encNat) x).length)) := by
  obtain ⟨cw, pw, hpw, hmw, hcw⟩ := exists_wiringCert_of_unaryIndex hlookup
  exact exists_computableInO_coreHistoryReply_of_access
    (CoreWidthAccess.of_binary hd hw) id cw hpw hmw hcw

/-- **Complete `poly(S, log p)` core GKR honest prover** combining perfect completeness
(`acceptProb = 1` against `verifierWithLineCheck` with an exact line-equation checker) and the
native multi-tape `ComputableInO` runtime certificate bounded by `poly(S, |encReplyInput|)` per
message whenever `n ≤ S`, `depth ≤ S`, and `∀ i ≤ depth, 2 ^ width i ≤ S`. -/
theorem exists_polyTimeCoreProver_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c) :
    ∃ (time : Instance ℕ × (Interaction.History × List Bool) → ℕ) (P : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun x : Instance ℕ × (Interaction.History × List Bool) =>
          coreHistoryReply C wiring x.1 x.2.1 x.2.2)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits time time ∧
      (∀ (x : Instance ℕ × (Interaction.History × List Bool)) (S : ℕ),
        x.1.index ≤ S → (C x.1.index).depth ≤ S →
        (∀ i ≤ (C x.1.index).depth, 2 ^ (C x.1.index).width i ≤ S) →
        time x ≤ P (2 * S + (Interaction.encReplyInput (encInstance ℕ encNat) x).length)) ∧
      (∀ (check : LineEquation ℕ → Bool),
        (∀ q : LineEquation ℕ, q.layer < (C q.index).depth → 0 < q.modulus →
          (check q = true ↔ q.Correct C)) →
        ∀ (inst : Instance ℕ), inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
          inst.CorrectOutputFor C →
          acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
            (coreHistoryProver C wiring inst) = 1) := by
  obtain ⟨P, hP, hmP, hcomp⟩ :=
    exists_computableInO_coreHistoryReply_of_paddedWiring C hd hw hlookup
  refine ⟨_, P, hP, hmP, hcomp, fun x S hS1 hS2 hS3 => ?_,
    fun check hcheck inst hp hmin hcorr =>
      acceptProb_verifierWithLineCheck_coreHistoryProver C wiring check hcheck inst hp hmin hcorr
        (fun g r hr a b c => hcorrect inst.index g r hr a b c)⟩
  have hsb : (C x.1.index).sizeBound ≤ S := LayeredCircuit.sizeBound_le _ hS2 hS3
  exact hmP (by omega)

/-- **Native `poly(S, log p, |enc inst|)` runtime certificate for `IsLogSpaceUniform` circuit
families**: for any index type `I` with encoding `encI` and log-space uniform
`C : I → LayeredCircuit`, `coreHistoryReply C wiring` runs in time and space polynomial in
`(C inst.index).sizeBound + |encReplyInput|`. -/
theorem exists_computableInO_coreHistoryReply_of_isLogSpaceUniform {I : Type}
    {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hu : LayeredCircuit.IsLogSpaceUniform encI C) {wiring : WiringQuery I → Bool}
    (hw : ComputableInLogSpace wiring (encWiringQuery I encI encUnary) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun x : Instance I × (Interaction.History × List Bool) =>
          coreHistoryReply C wiring x.1 x.2.1 x.2.2)
        (Interaction.encReplyInput (encInstance I encI)) encBits
        (fun x => P ((C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length))
        (fun x => P ((C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length)) := by
  obtain ⟨cw, pw, hpw, hmw, hcw⟩ := exists_wiringCert_of_unaryLayer hw
  obtain ⟨P, hP, hmP, hcomp⟩ := exists_computableInO_coreHistoryReply_of_access
    (CoreWidthAccess.of_isLogSpaceUniform hu) (fun _ => 0) cw hpw hmw hcw
  exact ⟨P, hP, hmP, by simpa only [zero_add] using hcomp⟩

end Runtime

end Cslib.Interactive.GKR
