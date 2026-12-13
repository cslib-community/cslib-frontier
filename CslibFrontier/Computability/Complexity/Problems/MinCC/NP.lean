/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Minimum deterministic communication complexity (`MinCC`) and membership in `NP`

An instance `(rows, k)` of `MinCC` (`Cslib.Complexity.MinCCInstance`) specifies a Boolean
communication matrix by its list of rows (`encBoolMatrix := encList encBits`) together with a
binary depth bound `k` (`encNat`). The instance belongs to `Cslib.Complexity.MinCC` when `rows`
is rectangular (`MinCCInstance.IsRectangular`) and its deterministic communication complexity
`Cslib.Communication.Protocol.ecomplexityFun x.matrix` is at most `k`, after [Yao1979] and
[HiraharaIlangoLoff2025].

Membership in `NP` (`MinCC.mem_NP`) represents a protocol tree of depth at most
`min (⌈log₂ m⌉ + 1) k` (where `m` is the number of rows) as a flat table of at most `8 * (m + 1)`
nodes (`ProtoNode`), each storing `(isLeaf, flag)`, unary child indices `(leftIdx, rightIdx)`,
and a partition bit-vector `sendBits`. Every `m × n` Boolean matrix has deterministic
communication complexity at most `⌈log₂ m⌉ + 1` (`Protocol.ecomplexityFun_le_clog_card_succ`),
so capping the depth budget at `⌈log₂ m⌉ + 1` keeps certificates of quadratic length in the
encoded instance even when `k` is written in binary.

## Main definitions

* `Cslib.Complexity.MinCCInstance`: instance `(rows, k)` of `MinCC`.
* `Cslib.Complexity.encBoolMatrix`, `Cslib.Complexity.encMinCCInstance`: encodings of Boolean
  matrices and `MinCC` instances.
* `Cslib.Complexity.MinCCInstance.numRows`, `Cslib.Complexity.MinCCInstance.numCols`,
  `Cslib.Complexity.MinCCInstance.IsRectangular`, `Cslib.Complexity.MinCCInstance.matrix`,
  `Cslib.Complexity.MinCCInstance.ofMatrix`: matrix interface for `MinCCInstance`.
* `Cslib.Complexity.MinCC`: the `MinCC` decision problem.

## Main results

* `Cslib.Complexity.ofMatrix_mem_MinCC_iff`: `MinCCInstance.ofMatrix M k ∈ MinCC ↔
  Protocol.ecomplexityFun M ≤ k`.
* `Cslib.Complexity.MinCC.mem_NP`: `MinCC ∈ NP encMinCCInstance`.

## References

* [S. Hirahara, R. Ilango, B. Loff, *Communication Complexity is NP-hard*][HiraharaIlangoLoff2025]
* [A. C.-C. Yao, *Some Complexity Questions Related to Distributive Computing*][Yao1979]
-/

public section

namespace Cslib.Complexity

open Cslib.Communication Turing.MultiTapeTM ComputableInPolyTime

/-- An instance `(rows, k)` of **Minimum Deterministic Communication Complexity (`MinCC`)**. -/
@[ext]
structure MinCCInstance where
  /-- The rows of the Boolean communication matrix. -/
  rows : List (List Bool)
  /-- The target upper bound on deterministic communication complexity. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of a Boolean communication matrix as a list of row bit-vectors. -/
abbrev encBoolMatrix : List (List Bool) ↪ List Bool := encList encBits

/-- Encoding of `MinCCInstance` as a framed Boolean matrix followed by the target depth in
binary. -/
enc_structure encMinCCInstance : MinCCInstance where
  rows : encBoolMatrix,
  k : encNat

attribute [fun_prop] encMinCCInstance_rows_polyTime encMinCCInstance_k_polyTime
  encMinCCInstance_mk_polyTime

namespace MinCCInstance

/-- The number of rows of a `MinCC` instance. -/
@[expose] def numRows (x : MinCCInstance) : ℕ := x.rows.length

/-- The number of columns of a `MinCC` instance, read from its first row (or `0` when empty). -/
@[expose] def numCols (x : MinCCInstance) : ℕ := (x.rows.headD []).length

/-- A `MinCC` instance is rectangular when every row has length `numCols`. -/
@[expose] def IsRectangular (x : MinCCInstance) : Prop :=
  ∀ r ∈ x.rows, r.length = x.numCols

/-- The Boolean communication matrix represented by `x`. -/
@[expose] def matrix (x : MinCCInstance) : Fin x.numRows → Fin x.numCols → Bool :=
  fun i j => (x.rows[i]).getD j.val false

/-- Build a `MinCCInstance` from an explicit `m × n` Boolean matrix `M` and target depth `k`. -/
@[expose] def ofMatrix {m n : ℕ} (M : Fin m → Fin n → Bool) (k : ℕ) : MinCCInstance :=
  ⟨List.ofFn fun i => List.ofFn (M i), k⟩

@[simp] theorem numRows_ofMatrix {m n : ℕ} (M : Fin m → Fin n → Bool) (k : ℕ) :
    (ofMatrix M k).numRows = m := by
  simp [ofMatrix, numRows]

theorem numCols_ofMatrix {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool) (k : ℕ) :
    (ofMatrix M k).numCols = n := by
  cases m with
  | zero => omega
  | succ m => simp [ofMatrix, numCols, List.ofFn_succ]

theorem isRectangular_ofMatrix {m n : ℕ} (M : Fin m → Fin n → Bool) (k : ℕ) :
    (ofMatrix M k).IsRectangular := by
  intro r hr
  cases m with
  | zero => simp [ofMatrix] at hr
  | succ m =>
    rw [numCols_ofMatrix (Nat.succ_pos m)]
    simp only [ofMatrix, List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    exact List.length_ofFn

end MinCCInstance

/-- Minimum Deterministic Communication Complexity (`MinCC`), after [Yao1979] and
[HiraharaIlangoLoff2025]: rectangular Boolean matrices whose deterministic communication complexity
(`Protocol.ecomplexityFun`) is at most the threshold `k`. -/
@[expose] def MinCC : Set MinCCInstance :=
  {x | x.IsRectangular ∧ Protocol.ecomplexityFun x.matrix ≤ x.k}

/-- Membership of an explicit `m × n` matrix in `MinCC` is equivalent to bounding
`Protocol.ecomplexityFun`. -/
theorem ofMatrix_mem_MinCC_iff {m n : ℕ} (M : Fin m → Fin n → Bool) (k : ℕ) :
    MinCCInstance.ofMatrix M k ∈ MinCC ↔ Protocol.ecomplexityFun M ≤ k := by
  simp only [MinCC, Set.mem_ofPred_eq, MinCCInstance.isRectangular_ofMatrix, true_and]
  cases m with
  | zero =>
    have h1 : Protocol.ecomplexityFun (MinCCInstance.ofMatrix M k).matrix ≤ 0 :=
      Protocol.ecomplexityFun_le_iff.2 ⟨.output false, funext₂ fun i _ => by
        have hi := i.isLt; simp [MinCCInstance.ofMatrix, MinCCInstance.numRows] at hi, le_rfl⟩
    have h2 : Protocol.ecomplexityFun M ≤ 0 :=
      Protocol.ecomplexityFun_le_iff.2 ⟨.output false, funext₂ fun i _ => i.elim0, le_rfl⟩
    exact ⟨fun _ => h2.trans (by exact_mod_cast Nat.zero_le k),
      fun _ => h1.trans (by exact_mod_cast Nat.zero_le k)⟩
  | succ m =>
    have hr : (MinCCInstance.ofMatrix M k).numRows = m + 1 := MinCCInstance.numRows_ofMatrix M k
    have hc : (MinCCInstance.ofMatrix M k).numCols = n :=
      MinCCInstance.numCols_ofMatrix (Nat.succ_pos m) M k
    have hcomp1 : Protocol.ecomplexityFun (MinCCInstance.ofMatrix M k).matrix ≤
        Protocol.ecomplexityFun M := by
      have heq : (MinCCInstance.ofMatrix M k).matrix =
          fun i j => M (i.cast hr) (j.cast hc) := by
        funext i j
        have hi : i.val < (List.ofFn fun a => List.ofFn (M a)).length := by
          rw [List.length_ofFn]; exact Nat.lt_of_lt_of_eq i.isLt hr
        change ((List.ofFn fun a => List.ofFn (M a))[i.val]'hi).getD j.val false =
          M (i.cast hr) (j.cast hc)
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (by
          rw [List.length_ofFn]; exact Nat.lt_of_lt_of_eq j.isLt hc), List.getElem_ofFn]
        rfl
      rw [heq]
      exact Protocol.ecomplexityFun_comap_le M (Fin.cast hr) (Fin.cast hc)
    have hcomp2 : Protocol.ecomplexityFun M ≤
        Protocol.ecomplexityFun (MinCCInstance.ofMatrix M k).matrix := by
      have heq : M = fun i j =>
          (MinCCInstance.ofMatrix M k).matrix (i.cast hr.symm) (j.cast hc.symm) := by
        funext i j
        have hi : i.val < (List.ofFn fun a => List.ofFn (M a)).length := by
          rw [List.length_ofFn]; exact i.isLt
        change M i j = ((List.ofFn fun a => List.ofFn (M a))[i.val]'hi).getD j.val false
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
          List.getElem_ofFn]
      conv_lhs => rw [heq]
      exact Protocol.ecomplexityFun_comap_le _ (Fin.cast hr.symm) (Fin.cast hc.symm)
    exact ⟨fun h => hcomp2.trans h, fun h => hcomp1.trans h⟩

/-! ### Membership in `NP` -/

namespace MinCC

/-- A single flat protocol-tree node `(isLeaf, flag, leftIdx, rightIdx, sendBits)`. -/
private structure ProtoNode where
  /-- Whether this node is an output leaf. -/
  isLeaf : Bool
  /-- Output bit at a leaf, or speaker bit (`false` = Alice, `true` = Bob) at an internal node. -/
  flag : Bool
  /-- Index of the `false`-branch child node (unary). -/
  leftIdx : ℕ
  /-- Index of the `true`-branch child node (unary). -/
  rightIdx : ℕ
  /-- Party message bit-vector indexed by the active player's input. -/
  sendBits : List Bool

/-- Private flattened right-nested `encProd` framing for `ProtoNode`: `isLeaf` (`encBool`),
`flag` (`encBool`), unary child indices `leftIdx` and `rightIdx` (`encUnary`), and `sendBits`
(`encBits`) in field order. Purely private witness encoding inside `MinCC.mem_NP`; does not affect
the public `encMinCCInstance` encoding. -/
private enc_structure encProtoNode : ProtoNode where
  isLeaf : encBool, flag : encBool, leftIdx : encUnary, rightIdx : encUnary, sendBits : encBits

/-- Encoding of a flat protocol-tree table. -/
private abbrev encProtoTable : List ProtoNode ↪ List Bool := encList encProtoNode

private def defaultNode : ProtoNode := ⟨true, false, 0, 0, []⟩

private def protoNodeDecoder : Decoder encProtoNode :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.bits)))).map
    (fun ⟨isLeaf, flag, l, r, bits⟩ => ⟨isLeaf, flag, l, r, bits⟩)
    (fun nd => (nd.isLeaf, nd.flag, nd.leftIdx, nd.rightIdx, nd.sendBits))
    (fun _ => rfl) (fun _ => rfl)

private def protoTableDecoder : Decoder encProtoTable :=
  Decoder.list protoNodeDecoder

/-- One transition step of a flat protocol table on input `(i, j)`, clamping out-of-range child
indices to `nodes.length`. -/
private def stepNode (nodes : List ProtoNode) (i j cur : ℕ) : ℕ :=
  let nd := nodes.getD cur defaultNode
  if nd.isLeaf then cur
  else
    let bit := if nd.flag then nd.sendBits.getD j false else nd.sendBits.getD i false
    let next := if bit then nd.rightIdx else nd.leftIdx
    if next < nodes.length then next else nodes.length

/-- Depth budget `min (⌈log₂ m⌉ + 1) k` computed in unary from the binary threshold `x.k`. -/
private def depthBudget (x : MinCCInstance) : ℕ :=
  BitString.boundedBinaryValue (Nat.clog 2 x.rows.length + 1) (encNat x.k).reverse

private theorem depthBudget_eq (x : MinCCInstance) :
    depthBudget x = min (Nat.clog 2 x.rows.length + 1) x.k := by
  simp only [depthBudget, encNat_apply, BitString.boundedBinaryValue_eq,
    BitString.binaryValue_reverse_bits]

/-- Output of running `nodes` from index `0` for `fuel` steps on input `(i, j)`. -/
private def evalProto (nodes : List ProtoNode) (fuel i j : ℕ) : Bool :=
  (nodes.getD ((stepNode nodes i j)^[fuel] 0) defaultNode).flag

/-- Polynomial-time check of a flat protocol table witness for `MinCC`. -/
private def checkMinCC (p : MinCCInstance × List ProtoNode) : Bool :=
  let x := p.1
  let nodes := p.2
  let m := x.rows.length
  let n := x.numCols
  let budget := depthBudget x
  x.rows.all (fun r => decide (r.length = n)) &&
    (List.range m).all fun i =>
      (List.range n).all fun j =>
        decide (evalProto nodes budget i j = (x.rows.getD i []).getD j false)

/-- Unfold a flat protocol table for `fuel` steps into a canonical `Protocol`. -/
private def toProtocol {m n : ℕ} (nodes : List ProtoNode) :
    ℕ → ℕ → Protocol (Fin m) (Fin n) Bool
  | 0, cur => .output (nodes.getD cur defaultNode).flag
  | fuel + 1, cur =>
    let nd := nodes.getD cur defaultNode
    if nd.isLeaf then .output nd.flag
    else
      let l := if nd.leftIdx < nodes.length then nd.leftIdx else nodes.length
      let r := if nd.rightIdx < nodes.length then nd.rightIdx else nodes.length
      if nd.flag then
        .bob (fun j => nd.sendBits.getD j.val false)
          (toProtocol nodes fuel l) (toProtocol nodes fuel r)
      else
        .alice (fun i => nd.sendBits.getD i.val false)
          (toProtocol nodes fuel l) (toProtocol nodes fuel r)

private theorem depth_toProtocol_le {m n : ℕ} (nodes : List ProtoNode) :
    ∀ fuel cur, (toProtocol (m := m) (n := n) nodes fuel cur).depth ≤ fuel
  | 0, _ => le_rfl
  | fuel + 1, cur => by
    dsimp only [toProtocol]
    by_cases h1 : (nodes.getD cur defaultNode).isLeaf = true
    · simp only [h1, ite_true]
      exact Nat.zero_le _
    · simp only [h1]
      by_cases h2 : (nodes.getD cur defaultNode).flag = true
      · simp only [h2, ite_true]
        exact Nat.succ_le_succ (Nat.max_le.2
          ⟨depth_toProtocol_le (m := m) (n := n) nodes fuel _,
           depth_toProtocol_le (m := m) (n := n) nodes fuel _⟩)
      · simp only [h2]
        exact Nat.succ_le_succ (Nat.max_le.2
          ⟨depth_toProtocol_le (m := m) (n := n) nodes fuel _,
           depth_toProtocol_le (m := m) (n := n) nodes fuel _⟩)

private theorem stepNode_fix_of_leaf {nodes : List ProtoNode} {i j cur : ℕ}
    (h : (nodes.getD cur defaultNode).isLeaf = true) :
    ∀ k, (stepNode nodes i j)^[k] cur = cur
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have hstep : stepNode nodes i j cur = cur := by
      dsimp only [stepNode]
      simp only [h, ite_true]
    rw [hstep]
    exact stepNode_fix_of_leaf h k

private theorem run_toProtocol {m n : ℕ} (nodes : List ProtoNode) :
    ∀ fuel cur (i : Fin m) (j : Fin n),
      (toProtocol (m := m) (n := n) nodes fuel cur).run i j =
        (nodes.getD ((stepNode nodes i.val j.val)^[fuel] cur) defaultNode).flag
  | 0, cur, _, _ => rfl
  | fuel + 1, cur, i, j => by
    dsimp only [toProtocol]
    cases hleaf : (nodes.getD cur defaultNode).isLeaf
    · simp only [Bool.false_eq_true, ite_false]
      rw [Function.iterate_succ_apply]
      cases hbob : (nodes.getD cur defaultNode).flag
      · simp only [Bool.false_eq_true, ite_false, Protocol.run_alice]
        cases hbit : (nodes.getD cur defaultNode).sendBits.getD i.val false
        · simp only [Bool.cond_false]
          rw [run_toProtocol nodes fuel _ i j]
          dsimp only [stepNode]
          simp only [hleaf, hbob, hbit, Bool.false_eq_true, ite_false]
        · simp only [Bool.cond_true]
          rw [run_toProtocol nodes fuel _ i j]
          dsimp only [stepNode]
          simp only [hleaf, hbob, hbit, Bool.false_eq_true, ite_false, ite_true]
      · simp only [ite_true, Protocol.run_bob]
        cases hbit : (nodes.getD cur defaultNode).sendBits.getD j.val false
        · simp only [Bool.cond_false]
          rw [run_toProtocol nodes fuel _ i j]
          dsimp only [stepNode]
          simp only [hleaf, hbob, hbit, Bool.false_eq_true, ite_false, ite_true]
        · simp only [Bool.cond_true]
          rw [run_toProtocol nodes fuel _ i j]
          dsimp only [stepNode]
          simp only [hleaf, hbob, hbit, Bool.false_eq_true, ite_false, ite_true]
    · simp only [ite_true, Protocol.run_output]
      rw [stepNode_fix_of_leaf hleaf (fuel + 1)]

/-- Soundness of `checkMinCC`: an accepted flat table yields a valid protocol of depth `≤ x.k`. -/
private theorem sound_checkMinCC (x : MinCCInstance) (nodes : List ProtoNode)
    (h : checkMinCC (x, nodes) = true) : x ∈ MinCC := by
  simp only [checkMinCC, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hrect, hall⟩ := h
  refine ⟨hrect, ?_⟩
  refine Protocol.ecomplexityFun_le_iff.2 ⟨toProtocol nodes (depthBudget x) 0, ?_, ?_⟩
  · funext i j
    rw [run_toProtocol]
    have hval := hall i.val i.isLt j.val j.isLt
    rw [List.getD_eq_getElem _ _ i.isLt] at hval
    exact hval
  · exact (depth_toProtocol_le nodes (depthBudget x) 0).trans
      (by rw [depthBudget_eq]; exact Nat.min_le_right _ _)

/-- Flatten a protocol into a pre-order table of `ProtoNode`s starting at index `off`. -/
private def flattenProtocol {m n : ℕ} (off : ℕ) :
    Protocol (Fin m) (Fin n) Bool → List ProtoNode
  | .output b => [⟨true, b, 0, 0, []⟩]
  | .alice s p₀ p₁ =>
    let l₀ := flattenProtocol (off + 1) p₀
    let l₁ := flattenProtocol (off + 1 + l₀.length) p₁
    ⟨false, false, off + 1, off + 1 + l₀.length, List.ofFn s⟩ :: (l₀ ++ l₁)
  | .bob s p₀ p₁ =>
    let l₀ := flattenProtocol (off + 1) p₀
    let l₁ := flattenProtocol (off + 1 + l₀.length) p₁
    ⟨false, true, off + 1, off + 1 + l₀.length, List.ofFn s⟩ :: (l₀ ++ l₁)

private theorem length_flattenProtocol_pos {m n : ℕ} (off : ℕ) (p : Protocol (Fin m) (Fin n) Bool) :
    1 ≤ (flattenProtocol off p).length := by
  cases p <;> simp [flattenProtocol]

private theorem length_flattenProtocol_add_one_le {m n : ℕ} :
    ∀ (off : ℕ) (p : Protocol (Fin m) (Fin n) Bool),
      (flattenProtocol off p).length + 1 ≤ 2 ^ (p.depth + 1)
  | _, .output _ => by simp [flattenProtocol]
  | off, .alice _ p₀ p₁ | off, .bob _ p₀ p₁ => by
    have h₀ := length_flattenProtocol_add_one_le (off + 1) p₀
    have h₁ := length_flattenProtocol_add_one_le
      (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁
    simp only [flattenProtocol, List.length_cons, List.length_append, Protocol.depth_alice,
      Protocol.depth_bob]
    have hmax₀ : 2 ^ (p₀.depth + 1) ≤ 2 ^ (max p₀.depth p₁.depth + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hmax₁ : 2 ^ (p₁.depth + 1) ≤ 2 ^ (max p₀.depth p₁.depth + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (max p₀.depth p₁.depth + 1 + 1) =
        2 ^ (max p₀.depth p₁.depth + 1) + 2 ^ (max p₀.depth p₁.depth + 1) := by
      rw [pow_succ', two_mul]
    omega

private theorem mem_flattenProtocol_branch_bounds {m n off : ℕ}
    {p₀ p₁ : Protocol (Fin m) (Fin n) Bool} {flag : Bool} {sendBits : List Bool}
    {nd : ProtoNode} (hsend : sendBits.length ≤ max m n)
    (h0 : ∀ nd ∈ flattenProtocol (off + 1) p₀,
      nd.leftIdx < off + 1 + (flattenProtocol (off + 1) p₀).length ∧
      nd.rightIdx < off + 1 + (flattenProtocol (off + 1) p₀).length ∧
      nd.sendBits.length ≤ max m n)
    (h1 : ∀ nd ∈ flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁,
      nd.leftIdx < off + 1 + (flattenProtocol (off + 1) p₀).length +
        (flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁).length ∧
      nd.rightIdx < off + 1 + (flattenProtocol (off + 1) p₀).length +
        (flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁).length ∧
      nd.sendBits.length ≤ max m n)
    (hnd : nd ∈ ⟨false, flag, off + 1,
        off + 1 + (flattenProtocol (off + 1) p₀).length, sendBits⟩ ::
      (flattenProtocol (off + 1) p₀ ++
        flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁)) :
    nd.leftIdx < off + (1 + ((flattenProtocol (off + 1) p₀).length +
      (flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁).length)) ∧
    nd.rightIdx < off + (1 + ((flattenProtocol (off + 1) p₀).length +
      (flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁).length)) ∧
    nd.sendBits.length ≤ max m n := by
  have hpos₀ := length_flattenProtocol_pos (off + 1) p₀
  have hpos₁ := length_flattenProtocol_pos (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁
  simp only [List.mem_cons, List.mem_append] at hnd
  rcases hnd with rfl | hm0 | hm1
  · dsimp only
    exact ⟨by omega, by omega, hsend⟩
  · obtain ⟨a, b, c⟩ := h0 nd hm0
    exact ⟨by omega, by omega, c⟩
  · obtain ⟨a, b, c⟩ := h1 nd hm1
    exact ⟨by omega, by omega, c⟩

private theorem mem_flattenProtocol_bounds {m n : ℕ} :
    ∀ (off : ℕ) (p : Protocol (Fin m) (Fin n) Bool) (nd : ProtoNode),
      nd ∈ flattenProtocol off p →
      nd.leftIdx < off + (flattenProtocol off p).length ∧
      nd.rightIdx < off + (flattenProtocol off p).length ∧
      nd.sendBits.length ≤ max m n
  | off, .output b, nd, hnd => by
    have hnd' : nd = ⟨true, b, 0, 0, []⟩ := by simpa [flattenProtocol] using hnd
    rw [hnd']
    simp [flattenProtocol]
  | off, .alice s p₀ p₁, nd, hnd => by
    simpa only [flattenProtocol, List.length_cons, List.length_append, Nat.add_comm 1] using
      mem_flattenProtocol_branch_bounds (flag := false) (sendBits := List.ofFn s)
        (by rw [List.length_ofFn]; exact Nat.le_max_left m n)
        (mem_flattenProtocol_bounds (off + 1) p₀)
        (mem_flattenProtocol_bounds (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁) hnd
  | off, .bob s p₀ p₁, nd, hnd => by
    simpa only [flattenProtocol, List.length_cons, List.length_append, Nat.add_comm 1] using
      mem_flattenProtocol_branch_bounds (flag := true) (sendBits := List.ofFn s)
        (by rw [List.length_ofFn]; exact Nat.le_max_right m n)
        (mem_flattenProtocol_bounds (off + 1) p₀)
        (mem_flattenProtocol_bounds (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁) hnd

private theorem eval_flattenProtocol_branch {m n off fuel : ℕ}
    {p₀ p₁ : Protocol (Fin m) (Fin n) Bool} {flag bit : Bool} {sendBits : List Bool}
    {pre suf : List ProtoNode} {i : Fin m} {j : Fin n}
    (hpre : pre.length = off)
    (hsbit : sendBits.getD (if flag then j.val else i.val) false = bit)
    (ih₀ : ∀ (pre' suf' : List ProtoNode), pre'.length = off + 1 →
      ((pre' ++ flattenProtocol (off + 1) p₀ ++ suf').getD
        ((stepNode (pre' ++ flattenProtocol (off + 1) p₀ ++ suf') i.val j.val)^[fuel] (off + 1))
        defaultNode).flag = p₀.run i j)
    (ih₁ : ∀ (pre' suf' : List ProtoNode),
      pre'.length = off + 1 + (flattenProtocol (off + 1) p₀).length →
      ((pre' ++ flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁ ++ suf').getD
        ((stepNode
          (pre' ++ flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁ ++ suf')
          i.val j.val)^[fuel] (off + 1 + (flattenProtocol (off + 1) p₀).length))
        defaultNode).flag = p₁.run i j) :
    let l₀ := flattenProtocol (off + 1) p₀
    let l₁ := flattenProtocol (off + 1 + l₀.length) p₁
    let headNd : ProtoNode := ⟨false, flag, off + 1, off + 1 + l₀.length, sendBits⟩
    let nodes := pre ++ (headNd :: (l₀ ++ l₁)) ++ suf
    (nodes.getD ((stepNode nodes i.val j.val)^[fuel + 1] off) defaultNode).flag =
      cond bit (p₁.run i j) (p₀.run i j) := by
  dsimp only
  set l₀ := flattenProtocol (off + 1) p₀
  set l₁ := flattenProtocol (off + 1 + l₀.length) p₁
  set headNd : ProtoNode := ⟨false, flag, off + 1, off + 1 + l₀.length, sendBits⟩
  set nodes := pre ++ (headNd :: (l₀ ++ l₁)) ++ suf
  have hpos₀ : 1 ≤ l₀.length := length_flattenProtocol_pos (off + 1) p₀
  have hpos₁ : 1 ≤ l₁.length := length_flattenProtocol_pos (off + 1 + l₀.length) p₁
  have hnodes_len : nodes.length = off + (l₀.length + l₁.length + 1) + suf.length := by
    simp [nodes, hpre]
    omega
  have hget : nodes.getD off defaultNode = headNd := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [nodes, hpre]
  rw [Function.iterate_succ_apply]
  have hstep : stepNode nodes i.val j.val off =
      if bit then off + 1 + l₀.length else off + 1 := by
    unfold stepNode
    rw [hget]
    dsimp only [headNd]
    have hsel : (if flag = true then sendBits.getD j.val false else sendBits.getD i.val false) =
        bit := by
      cases flag <;> simpa using hsbit
    simp only [Bool.false_eq_true, ite_false, hsel]
    cases bit
    · simp only [Bool.false_eq_true, ite_false]
      have hlt : off + 1 < nodes.length := by omega
      simp only [hlt, ite_true]
    · simp only [ite_true]
      have hlt : off + 1 + l₀.length < nodes.length := by omega
      simp only [hlt, ite_true]
  rw [hstep]
  cases bit
  · simp only [Bool.false_eq_true, ite_false, Bool.cond_false]
    have hnodes : nodes = (pre ++ [headNd]) ++ l₀ ++ (l₁ ++ suf) := by
      simp [nodes, List.append_assoc]
    rw [hnodes]
    exact ih₀ (pre ++ [headNd]) (l₁ ++ suf) (by simp [hpre])
  · simp only [ite_true, Bool.cond_true]
    have hnodes : nodes = (pre ++ [headNd] ++ l₀) ++ l₁ ++ suf := by
      simp [nodes, List.append_assoc]
    rw [hnodes]
    exact ih₁ (pre ++ [headNd] ++ l₀) suf (by simp [hpre]; omega)

private theorem eval_flattenProtocol {m n : ℕ} :
    ∀ (off : ℕ) (p : Protocol (Fin m) (Fin n) Bool) (pre suf : List ProtoNode)
      (fuel : ℕ) (i : Fin m) (j : Fin n),
      pre.length = off → p.depth ≤ fuel →
      let nodes := pre ++ flattenProtocol off p ++ suf
      (nodes.getD ((stepNode nodes i.val j.val)^[fuel] off) defaultNode).flag = p.run i j
  | off, .output b, pre, suf, fuel, i, j, hpre, _ => by
    dsimp only
    set nodes := pre ++ flattenProtocol off (.output b) ++ suf
    have hget : nodes.getD off defaultNode = ⟨true, b, 0, 0, []⟩ := by
      have hlt : off < nodes.length := by simp [nodes, flattenProtocol, hpre]
      rw [List.getD_eq_getElem _ _ hlt]
      simp [nodes, flattenProtocol, hpre]
    have hfix := stepNode_fix_of_leaf (nodes := nodes) (i := i.val) (j := j.val)
      (by rw [hget]) fuel
    rw [hfix, hget]
    rfl
  | off, .alice s p₀ p₁, pre, suf, fuel, i, j, hpre, hfuel => by
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      rw [Protocol.run_alice]
      exact eval_flattenProtocol_branch (flag := false) (bit := s i) (sendBits := List.ofFn s) hpre
        (by rw [ite_eq_right Bool.false_ne_true, List.getD_eq_getElem _ _ (by simp [i.isLt]),
          List.getElem_ofFn])
        (fun pre' suf' h' => eval_flattenProtocol (off + 1) p₀ pre' suf' fuel i j h'
          (by simp only [Protocol.depth_alice] at hfuel; omega))
        (fun pre' suf' h' => eval_flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length)
          p₁ pre' suf' fuel i j h' (by simp only [Protocol.depth_alice] at hfuel; omega))
  | off, .bob s p₀ p₁, pre, suf, fuel, i, j, hpre, hfuel => by
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      rw [Protocol.run_bob]
      exact eval_flattenProtocol_branch (flag := true) (bit := s j) (sendBits := List.ofFn s) hpre
        (by rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn])
        (fun pre' suf' h' => eval_flattenProtocol (off + 1) p₀ pre' suf' fuel i j h'
          (by simp only [Protocol.depth_bob] at hfuel; omega))
        (fun pre' suf' h' => eval_flattenProtocol (off + 1 + (flattenProtocol (off + 1) p₀).length)
          p₁ pre' suf' fuel i j h' (by simp only [Protocol.depth_bob] at hfuel; omega))

/-! ### Polynomial-time computability of `checkMinCC` -/

private theorem computableInPolyTime_depthBudget :
    ComputableInPolyTime depthBudget encMinCCInstance encUnary := by
  have hbound : ComputableInPolyTime (fun x : MinCCInstance => Nat.clog 2 x.rows.length + 1)
      encMinCCInstance encUnary := by
    fun_prop
  have hbits : ComputableInPolyTime (fun x : MinCCInstance => (encNat x.k).reverse)
      encMinCCInstance encBits :=
    bitsReverse.comp (encoding_comp (by fun_prop))
  exact bitsBoundedBinaryValueWithInput hbound hbits

/-- Fixed parameter bundle `(nodes, row, col)` carried across the `stepNode` iteration. -/
private structure StepPar where
  /-- Flat protocol-tree node table. -/
  nodes : List ProtoNode
  /-- Alice's row index `i` (unary). -/
  row : ℕ
  /-- Bob's column index `j` (unary). -/
  col : ℕ

/-- Private right-nested `encProd` framing for `StepPar`: `nodes` (`encProtoTable`), unary `row`
(`encUnary`), and unary `col` (`encUnary`) in field order. Purely private helper inside
`computableInPolyTime_stepNode` and `computableInPolyTime_evalProto`; does not affect any public
encoding. -/
private enc_structure encStepPar : StepPar where
  nodes : encProtoTable, row : encUnary, col : encUnary

/-- Input bundle `(nodes, fuel, row, col)` for evaluating a flat protocol table (`evalProto`). -/
private structure EvalProtoIn where
  /-- Flat protocol-tree node table. -/
  nodes : List ProtoNode
  /-- Number of transition steps `fuel` (unary). -/
  fuel : ℕ
  /-- Alice's row index `i` (unary). -/
  row : ℕ
  /-- Bob's column index `j` (unary). -/
  col : ℕ

/-- Private flattened right-nested `encProd` framing for `EvalProtoIn`: `nodes` (`encProtoTable`),
unary `fuel`, `row`, and `col` (`encUnary`) in field order. Purely private helper inside
`computableInPolyTime_evalProto` and `computableInPolyTime_checkMinCC`; does not affect any public
encoding. -/
private enc_structure encEvalProtoIn : EvalProtoIn where
  nodes : encProtoTable, fuel : encUnary, row : encUnary, col : encUnary

private theorem computableInPolyTime_stepNode :
    ComputableInPolyTime
      (fun p : StepPar × ℕ => stepNode p.1.nodes p.1.row p.1.col p.2)
      (encProd encStepPar encUnary) encUnary := by
  unfold stepNode defaultNode
  fun_prop

private theorem stepNode_le_length (nodes : List ProtoNode) (i j cur : ℕ)
    (hcur : cur ≤ nodes.length) : stepNode nodes i j cur ≤ nodes.length := by
  dsimp only [stepNode]
  split_ifs <;> omega

private theorem stepNode_iterate_le_length (nodes : List ProtoNode) (i j : ℕ) :
    ∀ k, (stepNode nodes i j)^[k] 0 ≤ nodes.length
  | 0 => Nat.zero_le _
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact stepNode_le_length nodes i j _ (stepNode_iterate_le_length nodes i j k)

private theorem computableInPolyTime_evalProto :
    ComputableInPolyTime
      (fun p : EvalProtoIn => evalProto p.nodes p.fuel p.row p.col)
      encEvalProtoIn encBool := by
  have hiter : ComputableInPolyTime
      (fun p : EvalProtoIn => (stepNode p.nodes p.row p.col)^[p.fuel] 0)
      encEvalProtoIn encUnary := by
    refine iterateWith
      (par := fun p : EvalProtoIn => (⟨p.nodes, p.row, p.col⟩ : StepPar))
      (count := fun p => p.fuel)
      (init := fun _ => 0)
      (step := fun par cur => stepNode par.nodes par.row par.col cur)
      (by fun_prop) (by fun_prop) (const 0) computableInPolyTime_stepNode
      (bound := fun p => p.nodes.length)
      (PolyBounded.of_forall_le 1 1 fun p => by
        have h1 : p.nodes.length ≤ (encProtoTable p.nodes).length :=
          length_le_length_encList encProtoNode p.nodes
        have h2 := encEvalProtoIn_nodes_length_le p
        simp only [one_mul, pow_one]
        omega)
      fun p k _ => by
        simpa [encUnary_apply, List.length_replicate] using
          stepNode_iterate_le_length p.nodes p.row p.col k
  unfold evalProto defaultNode
  fun_prop

private theorem computableInPolyTime_checkMinCC :
    ComputableInPolyTime checkMinCC (encProd encMinCCInstance encProtoTable) encBool := by
  have hbudget : ComputableInPolyTime (fun p : MinCCInstance × List ProtoNode => depthBudget p.1)
      (encProd encMinCCInstance encProtoTable) encUnary :=
    computableInPolyTime_depthBudget.comp (fst encMinCCInstance encProtoTable)
  have hnumCols : ComputableInPolyTime (fun x : MinCCInstance => x.numCols)
      encMinCCInstance encUnary := by
    unfold MinCCInstance.numCols
    fun_prop
  have heval : ComputableInPolyTime
      (fun q : ((MinCCInstance × List ProtoNode) × ℕ) × ℕ =>
        evalProto q.1.1.2 (depthBudget q.1.1.1) q.1.2 q.2)
      (encProd (encProd (encProd encMinCCInstance encProtoTable) encUnary) encUnary) encBool :=
    computableInPolyTime_evalProto.comp'
      (g := fun q : ((MinCCInstance × List ProtoNode) × ℕ) × ℕ =>
        ⟨q.1.1.2, depthBudget q.1.1.1, q.1.2, q.2⟩)
      (encEvalProtoIn_mk_polyTime (fst _ _).fst'.snd' (hbudget.comp (fst _ _).fst')
        (fst _ _).snd' (snd _ _))
  have hentry : ComputableInPolyTime
      (fun q : ((MinCCInstance × List ProtoNode) × ℕ) × ℕ =>
        (q.1.1.1.rows.getD q.1.2 []).getD q.2 false)
      (encProd (encProd (encProd encMinCCInstance encProtoTable) encUnary) encUnary) encBool := by
    fun_prop
  have hinner : ComputableInPolyTime
      (fun q : (MinCCInstance × List ProtoNode) × ℕ =>
        (List.range q.1.1.numCols).all fun j =>
          decide (evalProto q.1.2 (depthBudget q.1.1) q.2 j =
            (q.1.1.rows.getD q.2 []).getD j false))
      (encProd (encProd encMinCCInstance encProtoTable) encUnary) encBool :=
    allWithInput (by
      have : ComputableInPolyTime (fun q : (MinCCInstance × List ProtoNode) × ℕ => q.1.1.numCols)
          (encProd (encProd encMinCCInstance encProtoTable) encUnary) encUnary :=
        hnumCols.comp (fst _ _).fst'
      fun_prop) (decide_eq' heval hentry)
  have houter : ComputableInPolyTime
      (fun p : MinCCInstance × List ProtoNode =>
        (List.range p.1.rows.length).all fun i =>
          (List.range p.1.numCols).all fun j =>
            decide (evalProto p.2 (depthBudget p.1) i j =
              (p.1.rows.getD i []).getD j false))
      (encProd encMinCCInstance encProtoTable) encBool :=
    allWithInput (by fun_prop) hinner
  have hrect : ComputableInPolyTime
      (fun p : MinCCInstance × List ProtoNode =>
        p.1.rows.all fun r => decide (r.length = p.1.numCols))
      (encProd encMinCCInstance encProtoTable) encBool := by
    refine allWithInput (by fun_prop) (decide_eq' (by fun_prop) (hnumCols.comp (fst _ _).fst'))
  exact bool_and' hrect houter

/-! ### Quadratic length bound on flattened protocol witnesses -/

private theorem length_encProtoNode_le (nd : ProtoNode) :
    (encProtoNode nd).length ≤ 16 * nd.leftIdx + 8 * nd.rightIdx + 2 * nd.sendBits.length + 50 := by
  enc_len [encProtoNode_apply, encProtoNodeFields]

private theorem numRows_le_enc (x : MinCCInstance) :
    x.numRows ≤ (encMinCCInstance x).length := by
  have h1 : x.rows.length ≤ (encBoolMatrix x.rows).length :=
    length_le_length_encList encBits x.rows
  rw [encMinCCInstance_apply]
  enc_len [MinCCInstance.numRows]

private theorem numCols_le_enc (x : MinCCInstance) :
    x.numCols ≤ (encMinCCInstance x).length := by
  cases h : x.rows with
  | nil => simp [MinCCInstance.numCols, h]
  | cons r rs =>
    have h1 : (encBits r).length ≤ (encBoolMatrix (r :: rs)).length := by
      simp only [encBoolMatrix, encList_cons, List.length_append, length_delimit]
      omega
    have h2 : (encBoolMatrix (r :: rs)).length ≤ (encMinCCInstance x).length := by
      rw [encMinCCInstance_apply, encMinCCInstanceFields]
      simp only [h, length_encProd]
      omega
    simp only [MinCCInstance.numCols, h, List.headD_cons]
    have h3 : r.length = (encBits r).length := rfl
    omega

/-- `MinCC` belongs to `NP` (`MultiTapeTM` verifier over `encMinCCInstance`, combining
`encBoolMatrix` with binary `k` and `Protocol.ecomplexityFun`), after [Yao1979] and
[HiraharaIlangoLoff2025]. -/
theorem mem_NP : MinCC ∈ NP encMinCCInstance := by
  let poly : Polynomial ℕ :=
    Polynomial.C 5000 * Polynomial.X ^ 2 + Polynomial.C 5000 * Polynomial.X + Polynomial.C 5000
  refine mem_NP_of_check (p := poly) protoTableDecoder computableInPolyTime_checkMinCC
    sound_checkMinCC fun x hx => ?_
  obtain ⟨hrect, hcc⟩ := hx
  have htriv : Protocol.ecomplexityFun x.matrix ≤ Nat.clog 2 x.numRows + 1 := by
    simpa [Fintype.card_fin] using Protocol.ecomplexityFun_le_clog_card_succ x.matrix
  have hle_budget : Protocol.ecomplexityFun x.matrix ≤ depthBudget x := by
    rw [depthBudget_eq]
    exact le_min htriv hcc
  obtain ⟨p, hprun, hpdepth⟩ := Protocol.ecomplexityFun_le_iff.1 hle_budget
  let nodes := flattenProtocol 0 p
  refine ⟨nodes, ?_, ?_⟩
  · simp only [checkMinCC, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨hrect, fun i hi j hj => ?_⟩
    have heval := eval_flattenProtocol 0 p [] [] (depthBudget x) ⟨i, hi⟩ ⟨j, hj⟩ rfl hpdepth
    simp only [List.nil_append, List.append_nil] at heval
    have hmat : p.run ⟨i, hi⟩ ⟨j, hj⟩ = (x.rows.getD i []).getD j false := by
      rw [hprun, MinCCInstance.matrix, List.getD_eq_getElem _ _ hi]
      rfl
    exact heval.trans hmat
  · set L := (encMinCCInstance x).length
    have hmL : x.numRows ≤ L := numRows_le_enc x
    have hnL : x.numCols ≤ L := numCols_le_enc x
    have hpdepth_le : p.depth ≤ Nat.clog 2 x.numRows + 1 := by
      rw [depthBudget_eq] at hpdepth
      exact hpdepth.trans (Nat.min_le_left _ _)
    have hnodes_len : nodes.length ≤ 8 * (L + 1) := by
      have h1 : nodes.length + 1 ≤ 2 ^ (p.depth + 1) := length_flattenProtocol_add_one_le 0 p
      have h2 : 2 ^ (p.depth + 1) ≤ 2 ^ (Nat.clog 2 x.numRows + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (Nat.clog 2 x.numRows + 2) = 4 * 2 ^ Nat.clog 2 x.numRows := by
        calc 2 ^ (Nat.clog 2 x.numRows + 2) = 2 ^ 2 * 2 ^ Nat.clog 2 x.numRows := by
              rw [← pow_add, Nat.add_comm]
          _ = 4 * 2 ^ Nat.clog 2 x.numRows := rfl
      have h4 := Nat.two_pow_clog_two_le x.numRows
      omega
    have hnode_bound : ∀ nd ∈ nodes, (encProtoNode nd).length ≤ 194 * L + 242 := by
      intro nd hnd
      have hbounds := mem_flattenProtocol_bounds 0 p nd hnd
      change nd.leftIdx < 0 + nodes.length ∧ nd.rightIdx < 0 + nodes.length ∧
        nd.sendBits.length ≤ max x.numRows x.numCols at hbounds
      obtain ⟨ha, hb, hc⟩ := hbounds
      have hlen := length_encProtoNode_le nd
      have hmax : max x.numRows x.numCols ≤ L := max_le hmL hnL
      omega
    have henc_le := length_encList_le encProtoNode nodes hnode_bound
    have hpoly : poly.eval L = 5000 * L ^ 2 + 5000 * L + 5000 := by
      simp [poly]
    rw [hpoly]
    have hprod : nodes.length * (2 * (194 * L + 242) + 1) ≤
        8 * (L + 1) * (2 * (194 * L + 242) + 1) :=
      Nat.mul_le_mul_right _ hnodes_len
    nlinarith

end MinCC

end Cslib.Complexity
