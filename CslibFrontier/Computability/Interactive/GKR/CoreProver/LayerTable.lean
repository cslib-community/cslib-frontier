/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Interactive.GKR.LinePoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform circuit size bound and bottom-up GKR layer evaluation

Defines the uniform layered-circuit size parameter `Cslib.Interactive.GKR.LayeredCircuit.sizeBound`
and bottom-up modular layer-table evaluation `Cslib.Interactive.GKR.evalLayerTable`, proves that
`evalLayerTable` computes `LayeredCircuit.value` on `tableFn p (width 0) input`
(`tableFn_evalLayerTable`), and gives its padded polynomial-time certificate
(`exists_computableInPolyTime_evalLayerTable_of_padded`).

## Main definitions

* `Cslib.Interactive.GKR.LayeredCircuit.sizeBound`: uniform size parameter
  `max depth (max_{i ≤ depth} 2 ^ width i)` (at least `1`).
* `Cslib.Interactive.GKR.evalLayerTable`: bottom-up modular evaluation of layer `m`.

## Main results

* `Cslib.Interactive.GKR.tableFn_evalLayerTable`: `evalLayerTable` computes `LayeredCircuit.value`.
* `Cslib.Interactive.GKR.exists_computableInPolyTime_evalLayerTable_of_padded`: polynomial-time
  padded evaluation agreeing with `evalLayerTable` once the unary size pad dominates `sizeBound`.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### Uniform circuit size bound -/

/-- Uniform size parameter `max C.depth (max_{i ≤ C.depth} 2 ^ C.width i)` (at least `1`). -/
@[expose] def LayeredCircuit.sizeBound (C : LayeredCircuit) : ℕ :=
  max C.depth (((List.range (C.depth + 1)).map fun i => 2 ^ C.width i).foldl max 1)

theorem LayeredCircuit.one_le_sizeBound (C : LayeredCircuit) : 1 ≤ C.sizeBound :=
  (List.le_foldl_max_self _ 1).trans (le_max_right _ _)

theorem LayeredCircuit.depth_le_sizeBound (C : LayeredCircuit) : C.depth ≤ C.sizeBound :=
  le_max_left _ _

theorem LayeredCircuit.two_pow_width_le_sizeBound (C : LayeredCircuit) {i : ℕ}
    (hi : i ≤ C.depth) : 2 ^ C.width i ≤ C.sizeBound := by
  have hmem : 2 ^ C.width i ∈ (List.range (C.depth + 1)).map fun j => 2 ^ C.width j :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  exact (List.mem_le_foldl_max hmem).trans (le_max_right _ _)

theorem LayeredCircuit.width_le_sizeBound (C : LayeredCircuit) {i : ℕ}
    (hi : i ≤ C.depth) : C.width i ≤ C.sizeBound :=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans (C.two_pow_width_le_sizeBound hi)

theorem LayeredCircuit.sizeBound_le (C : LayeredCircuit) {S : ℕ} (hd : C.depth ≤ S)
    (hw : ∀ i ≤ C.depth, 2 ^ C.width i ≤ S) : C.sizeBound ≤ S := by
  have h1 : 1 ≤ S := Nat.one_le_two_pow.trans (hw 0 (Nat.zero_le _))
  refine max_le hd (List.foldl_max_le h1 ?_)
  rintro _ hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hw i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))

scoped grind_pattern LayeredCircuit.one_le_sizeBound => C.sizeBound
scoped grind_pattern LayeredCircuit.depth_le_sizeBound => C.sizeBound
scoped grind_pattern LayeredCircuit.width_le_sizeBound => C.sizeBound, C.width i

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
  rangeModSum (gatePairTerm wiring q) (max q.modulus 1) (2 ^ q.kIn * 2 ^ q.kIn)

private theorem evalGateMod_lt {I : Type} (wiring : WiringQuery I → Bool) (q : GateEvalQuery I) :
    evalGateMod wiring q < max q.modulus 1 :=
  rangeModSum_lt _ (by omega) _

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
  rw [evalGateMod, natCast_rangeModSum]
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
  have hpair :
      (∑ t ∈ Finset.range (n * n), term (binaryWord kIn (t / n)) (binaryWord kIn (t % n))) =
        ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, term (binaryWord kIn b) (binaryWord kIn c) := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact (finProdFinEquiv.symm.sum_comp fun t : Fin n × Fin n =>
      term (binaryWord kIn t.1.val) (binaryWord kIn t.2.val)).trans (Fintype.sum_prod_type _)
  rw [Finset.sum_congr rfl fun t _ => hcast t, hpair,
    sum_binaryWord kIn (fun bBits => ∑ c ∈ Finset.range n, term bBits (binaryWord kIn c))]
  conv_lhs => arg 2; ext b; rw [sum_binaryWord kIn (fun cBits => term (List.ofFn b) cBits)]
  rw [Finset.sum_eq_single ((C ι).left r a)]
  · rw [Finset.sum_eq_single ((C ι).right r a)]
    · simp only [term, hw, LayeredCircuit.isWiring, tableFn, LayeredCircuit.step]
      cases (C ι).gate r a <;> simp
    · intro c _ hc; simp [term, hw, LayeredCircuit.isWiring, hc.symm]
    · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [term, hw, LayeredCircuit.isWiring, hb.symm]
  · simp

/-- Layer-`0` value table of length `2 ^ k0`, reducing entries of `input` modulo `max p 1`. -/
private def initLayerTable (p k0 : ℕ) (input : List ℕ) : List ℕ :=
  (List.range (2 ^ k0)).map fun idx => input.getD idx 0 % max p 1

/-- Advance one layer from `W` (layer `r`) to layer `r + 1` modulo `max p 1`. -/
private def stepLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (r p : ℕ) (W : List ℕ) : List ℕ :=
  let kIn := (C ι).width r
  let kOut := (C ι).width (r + 1)
  (List.range (2 ^ kOut)).map fun aIdx =>
    evalGateMod wiring ⟨ι, r, kIn, p, W, binaryWord kOut aIdx⟩

/-- Evaluate layer `m` of `C ι` bottom-up from `input` modulo `max p 1` using `wiring`. -/
def evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).foldl (fun W r => stepLayerTable C wiring ι r p W)
    (initLayerTable p ((C ι).width 0) input)

private theorem tableFn_initLayerTable {p : ℕ} [NeZero p] (k0 : ℕ) (input : List ℕ) :
    tableFn p k0 (initLayerTable p k0 input) = tableFn p k0 input := by
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  funext a
  have hlt : binaryValue (List.ofFn a) < 2 ^ k0 := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  simp [tableFn, initLayerTable, List.getD_eq_getElem?_getD, hlt, hm, ZMod.natCast_mod]

private theorem tableFn_stepLayerTable {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) [NeZero p] (W : List ℕ)
    (hw : ∀ g (a : Fin ((C ι).width (r + 1)) → Bool) (b c : Fin ((C ι).width r) → Bool),
      wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    tableFn p ((C ι).width (r + 1)) (stepLayerTable C wiring ι r p W) =
      (C ι).step r (tableFn p ((C ι).width r) W) := by
  funext a
  have hlt : binaryValue (List.ofFn a) < 2 ^ (C ι).width (r + 1) := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  have hbw : binaryWord ((C ι).width (r + 1)) (binaryValue (List.ofFn a)) = List.ofFn a := by
    simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn a)
  rw [tableFn, stepLayerTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some, hbw]
  exact natCast_evalGateMod C wiring ι r p W a (fun g b c => hw g a b c)

private theorem evalLayerTable_succ {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) :
    evalLayerTable C wiring ι p input (m + 1) =
      stepLayerTable C wiring ι m p (evalLayerTable C wiring ι p input m) := by
  simp only [evalLayerTable, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) :
    (evalLayerTable C wiring ι p input m).length = 2 ^ (C ι).width m := by
  cases m with
  | zero => simp [evalLayerTable, initLayerTable]
  | succ m => rw [evalLayerTable_succ]; simp [stepLayerTable]

theorem mem_evalLayerTable_lt {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) {v : ℕ}
    (hv : v ∈ evalLayerTable C wiring ι p input m) : v < max p 1 := by
  cases m with
  | zero =>
    simp only [evalLayerTable, List.range_zero, List.foldl_nil, initLayerTable, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact Nat.mod_lt _ (by omega)
  | succ m =>
    rw [evalLayerTable_succ, stepLayerTable, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact evalGateMod_lt wiring _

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

/-! ### Padded polynomial-time layer evaluation -/

section PaddedPolyTime

open ComputableInPolyTime

attribute [local fun_prop] binaryWord_polyTime binary_max' range_binary'

@[local fun_prop]
private theorem listGetD_binary_zero {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} {i : α → ℕ} (hl : ComputableInPolyTime l enc encNatList)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => (l x)[i x]?.getD 0) enc encNat := by
  simpa only [List.getD_eq_getElem?_getD] using listGetD_binary (encA := encNat) 0 hl hi

private def paddedEvalGateMod {I : Type} (wiringP : WiringQuery I × ℕ → Bool)
    (q : GateEvalQuery I) (pad : ℕ) : ℕ :=
  let n := min pad (2 ^ q.kIn)
  rangeModSum (gatePairTerm (fun wq => wiringP (wq, pad)) q) (max q.modulus 1) (n * n)

private def paddedStepLayerTable {I : Type} (widthP : (I × ℕ) × ℕ → ℕ)
    (wiringP : WiringQuery I × ℕ → Bool) (ι : I) (p pad : ℕ) (tbl : List ℕ) (r : ℕ) : List ℕ :=
  let kIn := widthP ((ι, pad), r)
  let kOut := widthP ((ι, pad), r + 1)
  (List.range (min pad (2 ^ kOut))).map fun aIdx =>
    paddedEvalGateMod wiringP ⟨ι, r, kIn, p, tbl, binaryWord kOut aIdx⟩ pad

private def paddedEvalLayerTable {I : Type} (widthP : (I × ℕ) × ℕ → ℕ)
    (wiringP : WiringQuery I × ℕ → Bool) (ι : I) (p : ℕ) (input : List ℕ) (m pad : ℕ) : List ℕ :=
  let init := (List.range (min pad (2 ^ widthP ((ι, pad), 0)))).map fun idx =>
    input.getD idx 0 % max p 1
  (List.range (min pad m)).foldl (paddedStepLayerTable widthP wiringP ι p pad) init

private theorem paddedEvalLayerTable_eq {I : Type} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {P : I → ℕ → Prop}
    {widthP : (I × ℕ) × ℕ → ℕ} {wiringP : WiringQuery I × ℕ → Bool}
    (hP_size : ∀ ι pad, P ι pad → (C ι).sizeBound ≤ pad)
    (hwidth_eq : ∀ ι pad i, P ι pad → i ≤ (C ι).depth → widthP ((ι, pad), i) = (C ι).width i)
    (hwiring_eq : ∀ q pad, P q.index pad → q.layer < (C q.index).depth →
      wiringP (q, pad) = wiring q)
    (ι : I) (p : ℕ) (input : List ℕ) (m pad : ℕ) (hpad : P ι pad) (hm : m ≤ (C ι).depth) :
    paddedEvalLayerTable widthP wiringP ι p input m pad = evalLayerTable C wiring ι p input m := by
  have hsb := hP_size ι pad hpad
  have hpow {i : ℕ} (hi : i ≤ (C ι).depth) : min pad (2 ^ (C ι).width i) = 2 ^ (C ι).width i :=
    Nat.min_eq_right (((C ι).two_pow_width_le_sizeBound hi).trans hsb)
  have hmin : min pad m = m := Nat.min_eq_right (hm.trans ((C ι).depth_le_sizeBound.trans hsb))
  simp only [paddedEvalLayerTable, evalLayerTable, hmin, hwidth_eq ι pad 0 hpad (Nat.zero_le _),
    hpow (Nat.zero_le _), initLayerTable]
  have hfold : ∀ (l : List ℕ) (W : List ℕ), (∀ r ∈ l, r < (C ι).depth) →
      l.foldl (paddedStepLayerTable widthP wiringP ι p pad) W =
        l.foldl (fun tbl r => stepLayerTable C wiring ι r p tbl) W := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons r l ih =>
      intro W hmem
      have hr : r < (C ι).depth := hmem r List.mem_cons_self
      have hstep : paddedStepLayerTable widthP wiringP ι p pad W r =
          stepLayerTable C wiring ι r p W := by
        simp only [paddedStepLayerTable, stepLayerTable,
          hwidth_eq ι pad r hpad hr.le, hwidth_eq ι pad (r + 1) hpad hr, hpow hr]
        refine List.map_congr_left fun aIdx _ => ?_
        simp only [paddedEvalGateMod, evalGateMod, hpow hr.le]
        refine rangeModSum_congr fun t _ => ?_
        simp only [gatePairTerm, hwiring_eq ⟨ι, .add, r, _, _, _⟩ pad hpad hr,
          hwiring_eq ⟨ι, .mul, r, _, _, _⟩ pad hpad hr]
      simp only [List.foldl_cons, hstep]
      exact ih _ fun x hx => hmem x (List.mem_cons_of_mem r hx)
  exact hfold _ _ fun r hr => (List.mem_range.mp hr).trans_le hm

private theorem computableInPolyTime_paddedEvalGateMod {I : Type} {encI : I ↪ List Bool}
    {wiringP : WiringQuery I × ℕ → Bool}
    (hwiring_pt :
      ComputableInPolyTime wiringP (encProd (encWiringQuery I encI encNat) encUnary) encBool) :
    ComputableInPolyTime (fun u : GateEvalQuery I × ℕ => paddedEvalGateMod wiringP u.1 u.2)
      (encProd (encGateEvalQuery I encI) encUnary) encNat := by
  let encP := encProd (encProd (encGateEvalQuery I encI) encUnary) encNat
  have hterm : ComputableInPolyTime
      (fun p : (GateEvalQuery I × ℕ) × ℕ =>
        gatePairTerm (fun wq => wiringP (wq, p.1.2)) p.1.1 p.2) encP encNat := by
    have hwp : ∀ g : Gate, ComputableInPolyTime
        (fun p : (GateEvalQuery I × ℕ) × ℕ =>
          wiringP (⟨p.1.1.index, g, p.1.1.layer, p.1.1.outGate,
            binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn),
            binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)⟩, p.1.2)) encP encBool := fun g => by
      refine hwiring_pt.comp (ComputableInPolyTime.prod ?_ (by polytime))
      exact encWiringQuery_mk_polyTime I encI encNat (by polytime) (const g)
        (by polytime) (by polytime) (by polytime) (by polytime)
    have _ := hwp .add
    have _ := hwp .mul
    unfold gatePairTerm
    polytime
  unfold paddedEvalGateMod
  exact rangeModSum_pt_of_range hterm (by polytime) (by polytime)

private theorem computableInPolyTime_paddedEvalLayerTable {I : Type} {encI : I ↪ List Bool}
    {widthP : (I × ℕ) × ℕ → ℕ} {wiringP : WiringQuery I × ℕ → Bool}
    (hwidth_pt : ComputableInPolyTime widthP (encProd (encProd encI encUnary) encNat) encUnary)
    (hwiring_pt :
      ComputableInPolyTime wiringP (encProd (encWiringQuery I encI encNat) encUnary) encBool) :
    ComputableInPolyTime
      (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ =>
        paddedEvalLayerTable widthP wiringP u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2 u.2)
      (encProd (encProd (encProd (encProd encI encNat) encNatList) encNat) encUnary)
      encNatList := by
  let encIn := encProd (encProd (encProd (encProd encI encNat) encNatList) encNat) encUnary
  let encP := encProd (encProd encI encNat) encUnary
  let encS := encProd (encProd encP encNatList) encNat
  have hgate := computableInPolyTime_paddedEvalGateMod hwiring_pt
  have hstep : ComputableInPolyTime
      (fun q : (((I × ℕ) × ℕ) × List ℕ) × ℕ =>
        paddedStepLayerTable widthP wiringP q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      encS encNatList := by
    unfold paddedStepLayerTable
    refine mapWithInput (by polytime) (hgate.comp (ComputableInPolyTime.prod ?_ (by polytime)))
    exact encGateEvalQuery_mk_polyTime I encI (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime)
  have hinit : ComputableInPolyTime
      (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ =>
        (List.range (min u.2 (2 ^ widthP ((u.1.1.1.1, u.2), 0)))).map fun idx =>
          u.1.1.2.getD idx 0 % max u.1.1.1.2 1) encIn encNatList :=
    mapWithInput (by polytime) (by polytime)
  refine foldlWith_inv (encP := encP)
    (par := fun u => ((u.1.1.1.1, u.1.1.1.2), u.2))
    (step := fun par tbl r => paddedStepLayerTable widthP wiringP par.1.1 par.1.2 par.2 tbl r)
    (by polytime) (by polytime) hinit hstep
    (fun u tbl => tbl.length ≤ u.2 ∧ ∀ v ∈ tbl, v < max u.1.1.1.2 1)
    (fun _ => ⟨by simp, fun _ hv =>
      (List.mem_map.mp hv).elim fun _ h => h.2 ▸ Nat.mod_lt _ (by omega)⟩)
    (fun _ _ _ _ _ => ⟨by simp [paddedStepLayerTable], fun _ hv =>
      (List.mem_map.mp hv).elim fun _ h => h.2 ▸ rangeModSum_lt _ (by omega) _⟩)
    (size := fun u => u.2 * (2 * ((encNat u.1.1.1.2).length + 1) + 1))
    (by
      have h1 (u : (((I × ℕ) × List ℕ) × ℕ) × ℕ) : u.2 ≤ (encIn u).length := by enc_len [encIn]
      have h2 (u : (((I × ℕ) × List ℕ) × ℕ) × ℕ) :
          (encNat u.1.1.1.2).length ≤ (encIn u).length := by enc_len [encIn]
      growth_poly [h1, h2])
    fun u tbl ⟨hlen, hlt⟩ =>
      length_encList_le_mul encNat hlen fun v hv =>
        (length_encNat_mono (hlt v hv).le).trans <| by
          by_cases hp : u.1.1.1.2 = 0
          · rw [hp]
            decide
          · rw [max_eq_left (by omega)]
            omega

/-- Any polynomial-time padded width and wiring oracles agreeing with `C` and `wiring` under a size
pad predicate `P` dominating `(C ι).sizeBound` yield a polynomial-time padded evaluator agreeing
with `evalLayerTable C wiring` on every layer `m ≤ (C ι).depth`. -/
theorem exists_computableInPolyTime_evalLayerTable_of_padded {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {P : I → ℕ → Prop}
    {widthP : (I × ℕ) × ℕ → ℕ} {wiringP : WiringQuery I × ℕ → Bool}
    (hP_size : ∀ ι pad, P ι pad → (C ι).sizeBound ≤ pad)
    (hwidth_pt : ComputableInPolyTime widthP (encProd (encProd encI encUnary) encNat) encUnary)
    (hwiring_pt :
      ComputableInPolyTime wiringP (encProd (encWiringQuery I encI encNat) encUnary) encBool)
    (hwidth_eq : ∀ ι pad i, P ι pad → i ≤ (C ι).depth → widthP ((ι, pad), i) = (C ι).width i)
    (hwiring_eq : ∀ q pad, P q.index pad → q.layer < (C q.index).depth →
      wiringP (q, pad) = wiring q) :
    ∃ f : (((I × ℕ) × List ℕ) × ℕ) × ℕ → List ℕ,
      ComputableInPolyTime f
        (encProd (encProd (encProd (encProd encI encNat) encNatList) encNat) encUnary)
        encNatList ∧
      ∀ ι p input m pad, P ι pad → m ≤ (C ι).depth →
        f ((((ι, p), input), m), pad) = evalLayerTable C wiring ι p input m :=
  ⟨fun u => paddedEvalLayerTable widthP wiringP u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2 u.2,
    computableInPolyTime_paddedEvalLayerTable hwidth_pt hwiring_pt,
    paddedEvalLayerTable_eq hP_size hwidth_eq hwiring_eq⟩

end PaddedPolyTime

end Cslib.Interactive.GKR
