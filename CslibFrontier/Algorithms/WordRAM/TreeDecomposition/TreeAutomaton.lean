/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.TreeAutomaton.Model
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.PrefixFrame
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import Mathlib.Data.List.GetD

/-!
# Linear-time Word-RAM evaluator for bottom-up binary tree automata

This module certifies one fixed exact-basis Word-RAM (`Cslib.WordRAM.Program .exact r`) program
evaluating any serialized bottom-up deterministic finite binary tree automaton on a post-order
serialized binary ranked tree (`BinaryDFTAInstance.encode`) in `O(inst.numNodes)` instructions,
with constant factor independent of the automaton state count `Q` and symbol counts.

## Computational model and scope

* **External preprocessing (uncharged by the Word-RAM):**
  - Materializing the flat transition tables (`delta0`, `delta1`, `delta2`, `accept`) and the
    4-word-per-node post-order tree array (`encodeBinaryTreeNodes`) in `BinaryDFTAInstance.encode`
    (or `BinaryDFTAInstance.ofTreeAutomaton`) happens before `State.init inst.encode`.
* **Charged Word-RAM evaluation pass (`runBinaryDFTAProg`):**
  - Reads the 5-word header (`numStates`, `numSym0`, `numSym1`, `numSym2`, `numNodes`), computes
    the flat table pointers in `O(1)` exact-basis arithmetic, and allocates a `numNodes`-word
    state array via `Memory.allocDirty`.
  - Runs a single bottom-up pass `0 .. numNodes - 1` (`forRangeFoldProg`) dispatching on node
    arity `0`, `1`, or `2` with `O(1)` flat-table indexing (`delta0[sym]`,
    `delta1[sym * Q + s0]`, `delta2[(sym * Q + s0) * Q + s1]`), writing each node's state into
    `state[i]` and returning the root state as the fold accumulator.
  - Reads `accept[rootState]` and returns `1` for acceptance or `0` for rejection.
* **Word-width and step bounds:**
  - Every run takes at most `C * (inst.numNodes + 1) + 1` exact-basis instructions (`C`
    independent of `Q` and symbol counts) whenever `Fits w inst.wordBound` holds.
  - By `BinaryDFTAInstance.wordBound_le`, logarithmic word width
    `w = O(log(numNodes + numSym0 + numSym1 * Q + numSym2 * Q ^ 2 + Q))` suffices.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.runBinaryDFTAProg`: top-level `Memory.Prog ℕ`
  evaluator over `BinaryDFTAInstance.encode`.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.inputFits_encode`:
  `Fits w inst.wordBound` implies `InputFits w inst.encode` for every valid `BinaryDFTAInstance`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.runBinaryDFTAProg_spec`: end-to-end history
  validity, output agreement with `BinaryDFTAInstance.result`, and linear memory-cost bound
  `≤ inst.stepBound`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.runBinaryDFTAProg_realizesBounded`: frontier-bounded
  `RealizesBounded .exact` realization certificate for `runBinaryDFTAProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.exists_program_evalBinaryDFTA`: fixed
  `Program .exact r` deciding `BinaryDFTAInstance.result` in `≤ C * (inst.numNodes + 1) + 1`
  instructions at every fitting word width `Fits w inst.wordBound`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.uniformComputableInTime_evalBinaryDFTA`:
  `UniformComputableInTime .exact` certificate over valid binary DFTA instances.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.exists_program_treeAutomaton_linear`: `O(t.size)`
  Word-RAM membership decision for any bottom-up `Cslib.Automata.Tree.TreeAutomaton` over a
  ranked alphabet with `A.maxRank ≤ 2`.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968]
* B. Courcelle and J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretic Approach* (Cambridge University Press, 2012), Theorem 6.3(1).
* Builds directly and transitively on in-repo modules authored by Edward Lockhart
  (`CslibFrontier/Computability/Automata/Tree/Basic.lean`), Renfei Zhou
  (`CslibFrontier/Computability/WordRAM/Realization/BoundedTactic.lean`), vvauted
  (`CslibFrontier/DataStructure/Memory/TripleFrame.lean`), and Samuel Schlesinger
  (`CslibFrontier/Algorithms/WordRAM/TreeDecomposition/TreeAutomaton/Model.lean`,
  `CslibFrontier/Computability/WordRAM/Function.lean`,
  `CslibFrontier/Computability/WordRAM/Realization/*`,
  `CslibFrontier/Tactic/*`).
-/

public section

universe u

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Automata.Tree
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Bottom-up pass environment and `Memory.Prog` implementation -/

/-- Memory-layout environment threaded through the bottom-up binary DFTA evaluation pass. -/
private structure BinaryDFTAEvalEnv where
  /-- Number of automaton states `Q`. -/
  numStates : ℕ
  /-- Base address of the flat rank-`0` transition table `delta0`. -/
  delta0Ptr : ℕ
  /-- Base address of the flat rank-`1` transition table `delta1`. -/
  delta1Ptr : ℕ
  /-- Base address of the flat rank-`2` transition table `delta2`. -/
  delta2Ptr : ℕ
  /-- Base address of the 4-word-per-node post-order tree array. -/
  nodesPtr : ℕ
  /-- Base address of the allocated `numNodes`-word bottom-up state array. -/
  stateBase : ℕ

/-- Tuple equivalence giving the 6-word register encoding of `BinaryDFTAEvalEnv`. -/
private def BinaryDFTAEvalEnv.equiv : BinaryDFTAEvalEnv ≃ ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun e := (e.numStates, e.delta0Ptr, e.delta1Ptr, e.delta2Ptr, e.nodesPtr, e.stateBase)
  invFun := fun (q, d0, d1, d2, nd, st) => ⟨q, d0, d1, d2, nd, st⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding BinaryDFTAEvalEnv := .ofEquiv BinaryDFTAEvalEnv.equiv

/-- Evaluate one post-order binary tree node `i`, write its state to `env.stateBase + i`, and
return that state as the fold accumulator. -/
private def evalNodeStep (p : (BinaryDFTAEvalEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((env, i), _) := p
  let base := env.nodesPtr + 4 * i
  let arity ← Memory.read base
  let sym ← Memory.read (base + 1)
  let q ←
    if arity = 0 then
      Memory.read (env.delta0Ptr + sym)
    else if arity = 1 then do
      let ch0 ← Memory.read (base + 2)
      let st0 ← Memory.read (env.stateBase + ch0)
      Memory.read (env.delta1Ptr + (sym * env.numStates + st0))
    else do
      let ch0 ← Memory.read (base + 2)
      let ch1 ← Memory.read (base + 3)
      let st0 ← Memory.read (env.stateBase + ch0)
      let st1 ← Memory.read (env.stateBase + ch1)
      Memory.read (env.delta2Ptr + ((sym * env.numStates + st0) * env.numStates + st1))
  Memory.write (env.stateBase + i) q
  pure q

/-- Word-width safety predicate guarding one iteration of `evalNodeStep`. -/
private def evalNodeStepSafe (w : ℕ) (p : (BinaryDFTAEvalEnv × ℕ) × ℕ)
    (s : Memory.State) : Prop :=
  let ((env, i), _) := p
  let base := env.nodesPtr + 4 * i
  let arity := s.mem base
  let sym := s.mem (base + 1)
  Fits w 4 ∧
  Fits w (base + 3) ∧
  Fits w (env.stateBase + i) ∧
  if arity = 0 then
    Fits w (env.delta0Ptr + sym)
  else if arity = 1 then
    let ch0 := s.mem (base + 2)
    let st0 := s.mem (env.stateBase + ch0)
    Fits w (env.stateBase + ch0) ∧
    Fits w (env.delta1Ptr + (sym * env.numStates + st0))
  else
    let ch0 := s.mem (base + 2)
    let ch1 := s.mem (base + 3)
    let st0 := s.mem (env.stateBase + ch0)
    let st1 := s.mem (env.stateBase + ch1)
    Fits w (env.stateBase + ch0) ∧
    Fits w (env.stateBase + ch1) ∧
    Fits w (sym * env.numStates + st0) ∧
    Fits w (env.delta2Ptr + ((sym * env.numStates + st0) * env.numStates + st1))

private theorem realizesBounded_evalNodeStep :
    RealizesBounded .exact evalNodeStep WordEncoding.encode WordEncoding.encode
      evalNodeStepSafe (fun _ _ => 0) := by
  unfold evalNodeStep
  realize
  all_goals
    rcases d with ⟨⟨env, i⟩, acc⟩
    dsimp only [evalNodeStepSafe] at h
    obtain ⟨h4, hbase3, hst, hbr⟩ := h
    fits

private def evalPassProg (d : (BinaryDFTAEvalEnv × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((env, n), init) := d
  forRangeFoldProg evalNodeStep env n init

private theorem realizesBounded_evalPassProg :
    RealizesBounded .exact evalPassProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        let ((env, n), init) := d
        forRangeFoldSafe evalNodeStep evalNodeStepSafe w env n init s)
      (fun _ _ => 0) :=
  realizesBounded_forRangeFoldProg realizesBounded_evalNodeStep fun ⟨⟨_, _⟩, _⟩ _ => by
    unfold evalNodeStep
    dsimp only
    prog_cost

/-- Top-level exact-basis Word-RAM program evaluating a serialized `BinaryDFTAInstance` loaded at
`Memory.State.init inst.encode` in a single bottom-up pass of `O(inst.numNodes)` instructions. -/
def runBinaryDFTAProg (_ : Unit) : Memory.Prog ℕ := do
  let numStates ← Memory.read 1
  let numSym0 ← Memory.read 2
  let numSym1 ← Memory.read 3
  let numSym2 ← Memory.read 4
  let numNodes ← Memory.read 5
  let delta0Ptr := 6
  let delta1Ptr := delta0Ptr + numSym0
  let delta2Ptr := delta1Ptr + numSym1 * numStates
  let acceptPtr := delta2Ptr + numSym2 * numStates * numStates
  let nodesPtr := acceptPtr + numStates
  let stateBase ← Memory.allocDirty numNodes
  let env : BinaryDFTAEvalEnv :=
    ⟨numStates, delta0Ptr, delta1Ptr, delta2Ptr, nodesPtr, stateBase⟩
  let rootState ← evalPassProg ((env, numNodes), 0)
  Memory.read (acceptPtr + rootState)

/-! ### Initial layout, input fit, and bottom-up pass verification -/

/-- Every word of `inst.encode` (and its length) fits within `w` bits when `inst.Valid` and
`Fits w inst.wordBound`. -/
theorem BinaryDFTAInstance.inputFits_encode {w : ℕ} (inst : BinaryDFTAInstance) (hval : inst.Valid)
    (hw : Fits w inst.wordBound) : InputFits w inst.encode := by
  refine ⟨hw.of_le ?_, fun x hx => hw.of_le (inst.mem_encode_le_wordBound hval x hx)⟩
  unfold BinaryDFTAInstance.wordBound
  omega

private abbrev dftaEnv (inst : BinaryDFTAInstance) : BinaryDFTAEvalEnv :=
  let d1 := 6 + inst.numSym0
  let d2 := d1 + inst.numSym1 * inst.numStates
  let acc := d2 + inst.numSym2 * inst.numStates * inst.numStates
  ⟨inst.numStates, 6, d1, d2, acc + inst.numStates, inst.encode.length + 1⟩

private theorem holdsIn_encode_decode {inst : BinaryDFTAInstance} (hval : inst.Valid) :
    let s₀ := Memory.State.init inst.encode
    let env := dftaEnv inst
    let acceptPtr := env.delta2Ptr + inst.numSym2 * inst.numStates * inst.numStates
    s₀.frontier = inst.encode.length + 1 ∧
    s₀.mem 1 = inst.numStates ∧
    s₀.mem 2 = inst.numSym0 ∧
    s₀.mem 3 = inst.numSym1 ∧
    s₀.mem 4 = inst.numSym2 ∧
    s₀.mem 5 = inst.numNodes ∧
    HoldsIn env.delta0Ptr inst.delta0 s₀ ∧
    HoldsIn env.delta1Ptr inst.delta1 s₀ ∧
    HoldsIn env.delta2Ptr inst.delta2 s₀ ∧
    HoldsIn acceptPtr (inst.accept.map fun b => if b then 1 else 0) s₀ ∧
    HoldsIn env.nodesPtr (encodeBinaryTreeNodes inst.nodes) s₀ := by
  let s₀ := Memory.State.init inst.encode
  have hall : HoldsIn 1 inst.encode s₀ := holdsIn_init inst.encode
  simp only [BinaryDFTAInstance.encode, HoldsIn.append_iff, HoldsIn.cons_iff, List.length_append,
    List.length_cons, List.length_nil, List.length_map, hval.delta0_len, hval.delta1_len,
    hval.delta2_len, hval.accept_len, ← Nat.add_assoc, Nat.reduceAdd] at hall
  obtain ⟨⟨⟨⟨⟨⟨_, hm1, _, hm2, _, hm3, _, hm4, _, hm5, _⟩, hd0⟩, hd1⟩, hd2⟩, hacc⟩, hnd⟩ := hall
  refine ⟨rfl, hm1, hm2, hm3, hm4, hm5, hd0, hd1, hd2, hacc, ?_⟩
  simpa only [dftaEnv, Nat.add_assoc] using hnd

private theorem holdsIn_nodes_get {inst : BinaryDFTAInstance} {t : Memory.State}
    (hnd : HoldsIn (dftaEnv inst).nodesPtr (encodeBinaryTreeNodes inst.nodes) t)
    {k : ℕ} (hk : k < inst.nodes.length) :
    let base := (dftaEnv inst).nodesPtr + 4 * k
    let node := inst.nodes[k]'hk
    base + 3 < t.frontier ∧ t.mem base = node.arity ∧ t.mem (base + 1) = node.sym ∧
    t.mem (base + 2) = node.left ∧ t.mem (base + 3) = node.right := by
  have hfr := length_encodeBinaryTreeNodes inst.nodes ▸ hnd.1
  have hg (off : ℕ) (hoff : off < 4) :
      t.mem ((dftaEnv inst).nodesPtr + 4 * k + off) =
        (inst.nodes[k]'hk).encode[off]'(BinaryTreeNode.length_encode _ ▸ hoff) := by
    rw [Nat.add_assoc, hnd.get (4 * k + off) (length_encodeBinaryTreeNodes inst.nodes ▸ by omega)]
    exact encodeBinaryTreeNodes_getElem inst.nodes hk hoff
  exact ⟨by omega, Nat.add_zero _ ▸ hg 0 (by omega), hg 1 (by omega),
    hg 2 (by omega), hg 3 (by omega)⟩

private theorem post_update_prefix {inst : BinaryDFTAInstance} {k q : ℕ} {mem : ℕ → ℕ}
    (hprev : ∀ j < k, mem ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0)
    (hq : q = inst.evalStates.getD k 0) :
    ∀ j < k + 1,
      Function.update mem ((dftaEnv inst).stateBase + k) q ((dftaEnv inst).stateBase + j) =
        inst.evalStates.getD j 0 := by
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
  · simp only [Function.update_self, hq]
  · update_simp
    exact hprev j hlt

private theorem evalNodeStep_spec {w : ℕ} {inst : BinaryDFTAInstance} (hval : inst.Valid)
    (hw : Fits w inst.wordBound) {k acc : ℕ} (hk : k < inst.numNodes) {t : Memory.State}
    (hfr : t.frontier = inst.encode.length + 1 + inst.numNodes)
    (hd0 : HoldsIn (dftaEnv inst).delta0Ptr inst.delta0 t)
    (hd1 : HoldsIn (dftaEnv inst).delta1Ptr inst.delta1 t)
    (hd2 : HoldsIn (dftaEnv inst).delta2Ptr inst.delta2 t)
    (hnd : HoldsIn (dftaEnv inst).nodesPtr (encodeBinaryTreeNodes inst.nodes) t)
    (hprev : ∀ j < k, t.mem ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0) :
    evalNodeStepSafe w ((dftaEnv inst, k), acc) t ∧
    Memory.FramedTriple w t (evalNodeStep ((dftaEnv inst, k), acc)) 8
      (Set.Ico (dftaEnv inst).stateBase ((dftaEnv inst).stateBase + inst.numNodes)) fun r t' =>
        t'.frontier = inst.encode.length + 1 + inst.numNodes ∧
        r = inst.evalStates.getD k 0 ∧
        ∀ j < k + 1, t'.mem ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0 := by
  let nd := inst.nodes[k]'hk
  have hlen := inst.length_encode_of_valid hval
  have hwb : inst.wordBound = inst.encode.length + 1 + inst.numNodes +
      inst.numSym1 + inst.numSym2 + inst.numStates + 6 := rfl
  obtain ⟨hbase_lt, hm0, hm1, hm2, hm3⟩ := holdsIn_nodes_get hnd hk
  have hfit_q : Fits w (inst.evalStates.getD k 0) :=
    hw.of_le ((inst.evalStates_lt hval hk).le.trans (by omega))
  rcases hval.nodes_valid k hk with ⟨ha0, hsym, _, _⟩ | ⟨ha1, hsym, hl, _⟩ | ⟨ha2, hsym, hl, hr⟩
  · have hread := (hd0.getD _ (hval.delta0_len.symm ▸ hsym) 0).trans
      ((inst.evalStates_getD_step hval hk).trans (ite_eq_left ha0)).symm
    dsimp only [dftaEnv, nd] at hbase_lt hm0 hm1 hread
    refine ⟨?_, ?_⟩
    · dsimp only [evalNodeStepSafe, dftaEnv]
      rw [hm0, hm1, ite_eq_left ha0]
      exact ⟨by fits, by fits, by fits, by fits⟩
    · dsimp only [evalNodeStep, dftaEnv]
      framed_triple [hm0, hm1, ha0, hread]
      exact ⟨hfr, rfl, post_update_prefix hprev rfl⟩
  · let s0 := inst.evalStates.getD nd.left 0
    have hst0 := hprev _ hl
    have hs0_lt : s0 < inst.numStates := inst.evalStates_lt hval (hl.trans hk)
    have hidx : nd.sym * inst.numStates + s0 < inst.numSym1 * inst.numStates := by stride_omega
    have hread := (hd1.getD _ (hval.delta1_len.symm ▸ hidx) 0).trans
      ((inst.evalStates_getD_step hval hk).trans
        ((ite_eq_right (by omega)).trans (ite_eq_left ha1))).symm
    dsimp only [dftaEnv, nd, s0] at hbase_lt hm0 hm1 hm2 hst0 hidx hread
    refine ⟨?_, ?_⟩
    · dsimp only [evalNodeStepSafe, dftaEnv]
      rw [hm0, hm1, hm2, hst0, ite_eq_right (by omega), ite_eq_left ha1]
      exact ⟨by fits, by fits, by fits, by fits, by fits⟩
    · dsimp only [evalNodeStep, dftaEnv]
      framed_triple [hm0, hm1, hm2, ha1, hst0, hread]
      exact ⟨hfr, rfl, post_update_prefix hprev rfl⟩
  · let s0 := inst.evalStates.getD nd.left 0
    let s1 := inst.evalStates.getD nd.right 0
    have hst0 := hprev _ hl
    have hst1 := hprev _ hr
    have hs0_lt : s0 < inst.numStates := inst.evalStates_lt hval (hl.trans hk)
    have hs1_lt : s1 < inst.numStates := inst.evalStates_lt hval (hr.trans hk)
    have hmid_lt : nd.sym * inst.numStates + s0 < inst.numSym2 * inst.numStates := by stride_omega
    have hidx : (nd.sym * inst.numStates + s0) * inst.numStates + s1 <
        inst.numSym2 * inst.numStates * inst.numStates := by stride_omega
    have hmid_le : inst.numSym2 * inst.numStates ≤ inst.numSym2 * inst.numStates * inst.numStates :=
      Nat.le_mul_of_pos_right _ hval.numStates_pos
    have hread := (hd2.getD _ (hval.delta2_len.symm ▸ hidx) 0).trans
      ((inst.evalStates_getD_step hval hk).trans
        ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))).symm
    dsimp only [dftaEnv, nd, s0, s1] at hbase_lt hm0 hm1 hm2 hm3 hst0 hst1 hmid_lt hidx hread
    refine ⟨?_, ?_⟩
    · dsimp only [evalNodeStepSafe, dftaEnv]
      rw [hm0, hm1, hm2, hm3, hst0, hst1, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨by fits, by fits, by fits, by fits, by fits, by fits, by fits⟩
    · dsimp only [evalNodeStep, dftaEnv]
      framed_triple [hm0, hm1, hm2, hm3, ha2, hst0, hst1, hread]
      exact ⟨hfr, rfl, post_update_prefix hprev rfl⟩

private theorem evalPassProg_spec {w : ℕ} {inst : BinaryDFTAInstance} (hval : inst.Valid)
    (hw : Fits w inst.wordBound) :
    let env := dftaEnv inst
    let s₀ := Memory.State.init inst.encode
    let s₁ : Memory.State := ⟨s₀.mem, s₀.frontier + inst.numNodes⟩
    let S := Set.Ico env.stateBase (env.stateBase + inst.numNodes)
    forRangeFoldSafe evalNodeStep evalNodeStepSafe w env inst.numNodes 0 s₁ ∧
    Memory.FramedTriple w s₁ (evalPassProg ((env, inst.numNodes), 0)) (8 * inst.numNodes) S
      fun rootState s₂ =>
        s₂.frontier = s₁.frontier ∧
        rootState = inst.evalStates.getD (inst.numNodes - 1) 0 ∧
        HoldsIn (env.delta2Ptr + inst.numSym2 * inst.numStates * inst.numStates)
          (inst.accept.map fun b => if b then 1 else 0) s₂ := by
  obtain ⟨hfr₀, -, -, -, -, -, hd0₀, hd1₀, hd2₀, hacc₀, hnd₀⟩ := holdsIn_encode_decode hval
  have hlen := inst.length_encode_of_valid hval
  have hnn : inst.numNodes = inst.nodes.length := rfl
  have hlo : (dftaEnv inst).delta0Ptr = 6 ∧ (dftaEnv inst).delta1Ptr = 6 + inst.numSym0 ∧
      (dftaEnv inst).delta2Ptr = 6 + inst.numSym0 + inst.numSym1 * inst.numStates ∧
      (dftaEnv inst).nodesPtr = 6 + inst.numSym0 + inst.numSym1 * inst.numStates +
        inst.numSym2 * inst.numStates * inst.numStates + inst.numStates := ⟨rfl, rfl, rfl, rfl⟩
  let s₀ := Memory.State.init inst.encode
  have hpres {base len hi : ℕ} {xs : List ℕ} {t : Memory.State} (h : HoldsIn base xs s₀)
      (hmod : Memory.Modifies (Set.Ico (inst.encode.length + 1) hi)
        ⟨s₀.mem, s₀.frontier + inst.numNodes⟩ t)
      (hxs : xs.length = len) (hhi : base + len ≤ inst.encode.length + 1) : HoldsIn base xs t :=
    (h.of_modifies (Memory.Modifies.allocDirty _ _) (by simp)).of_modifies hmod fun _ _ hlt hmem =>
      absurd hmem.1 (not_le.mpr (lt_of_lt_of_le (hxs ▸ hlt) hhi))
  refine forRangeFoldProg_framed
    (fun k acc t => t.frontier = inst.encode.length + 1 + inst.numNodes ∧
      (0 < k → acc = inst.evalStates.getD (k - 1) 0) ∧
      ∀ j < k, t.mem ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0)
    ⟨hfr₀ ▸ rfl, fun h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk acc t ⟨htfr, _, hprev⟩ hmod => by
      obtain ⟨hsafe, hft⟩ := evalNodeStep_spec hval hw hk htfr
        (hpres hd0₀ hmod hval.delta0_len (by omega)) (hpres hd1₀ hmod hval.delta1_len (by omega))
        (hpres hd2₀ hmod hval.delta2_len (by omega))
        (hpres hnd₀ hmod (length_encodeBinaryTreeNodes _) (by omega)) hprev
      exact ⟨hsafe, hft.mono le_rfl fun r t' ⟨hf', hr', hp'⟩ =>
        ⟨hf', fun _ => Nat.add_sub_cancel k 1 ▸ hr', hp'⟩⟩)
    fun acc t ⟨htfr, hacc_eq, _⟩ hmod =>
      ⟨hfr₀ ▸ htfr, hacc_eq hval.nodes_pos,
        hpres hacc₀ hmod (List.length_map _ ▸ hval.accept_len) (by omega)⟩

/-- End-to-end history validity, output equality with `inst.result`, and linear memory-cost bound
`memoryCost ≤ inst.stepBound` (`= 8 * (inst.numNodes + 1)`) for `runBinaryDFTAProg`. -/
theorem runBinaryDFTAProg_spec {w : ℕ} (inst : BinaryDFTAInstance) (hval : inst.Valid)
    (hw : Fits w inst.wordBound) :
    let s₀ := Memory.State.init inst.encode
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (runBinaryDFTAProg ())) ∧
    (Memory.spec 0).clientResult s₀ (runBinaryDFTAProg ()) = inst.result ∧
    memoryCost (runBinaryDFTAProg ()) s₀ ≤ inst.stepBound := by
  dsimp only
  let s₀ := Memory.State.init inst.encode
  let env := dftaEnv inst
  let acceptPtr := env.delta2Ptr + inst.numSym2 * inst.numStates * inst.numStates
  obtain ⟨hfr₀, hm1, hm2, hm3, hm4, hm5, -, -, -, -, -⟩ := holdsIn_encode_decode hval
  have hlen := inst.length_encode_of_valid hval
  have hwb : inst.wordBound = inst.encode.length + 1 + inst.numNodes +
      inst.numSym1 + inst.numSym2 + inst.numStates + 6 := rfl
  have hfit_alloc : Fits w (s₀.frontier + inst.numNodes) := by
    rw [hfr₀]
    fits
  obtain ⟨-, hpass⟩ := evalPassProg_spec hval hw
  obtain ⟨rootState, s₂, -, -, hpass_eq, -, ⟨hfr₂, hroot_eq, hacc₂⟩⟩ := hpass.exists_eq
  have hroot_lt : rootState < inst.numStates := by
    rw [hroot_eq]
    exact inst.evalStates_lt hval (Nat.sub_lt hval.nodes_pos Nat.zero_lt_one)
  have hacc_lt : acceptPtr + rootState < s₂.frontier := by
    have h1 := hacc₂.1
    rw [List.length_map, hval.accept_len] at h1
    dsimp only [acceptPtr, env, dftaEnv] at h1 ⊢
    omega
  have hacc_read : s₂.mem (acceptPtr + rootState) = inst.result := by
    have hget := hacc₂.get rootState (by
      rw [List.length_map, hval.accept_len]
      exact hroot_lt)
    rw [List.getElem_map] at hget
    rw [hget, BinaryDFTAInstance.result, ← hroot_eq,
      List.getD_eq_getElem _ false (hval.accept_len.symm ▸ hroot_lt)]
  have hft : Memory.FramedTriple w s₀ (runBinaryDFTAProg ()) inst.stepBound Set.univ
      fun r _ => r = inst.result := by
    refine Memory.FramedTriple.mono
      (c := 1 + (1 + (1 + (1 + (1 + (1 + (8 * inst.numNodes + 1)))))))
      ?_ (by
        unfold BinaryDFTAInstance.stepBound
        omega) fun _ _ => id
    unfold runBinaryDFTAProg
    framed_triple [hm1, hm2, hm3, hm4, hm5, hfr₀, hfit_alloc]
  obtain ⟨hv, hc, -, hr⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, hr, hc⟩

/-- Frontier-bounded exact-basis Word-RAM realization certificate for `runBinaryDFTAProg`. -/
theorem runBinaryDFTAProg_realizesBounded :
    RealizesBounded .exact runBinaryDFTAProg WordEncoding.encode WordEncoding.encode
      (fun w _ s =>
        ∃ inst : BinaryDFTAInstance,
          s = Memory.State.init inst.encode ∧
          inst.Valid ∧
          Fits w inst.wordBound)
      (fun _ _ => 0) := by
  unfold runBinaryDFTAProg
  realize [realizesBounded_evalPassProg]
  all_goals
    obtain ⟨inst, rfl, hval, hw⟩ := h
    obtain ⟨hfr₀, hm1, hm2, hm3, hm4, hm5, -, -, -, -, -⟩ := holdsIn_encode_decode hval
    have hlen := inst.length_encode_of_valid hval
    have hwb : inst.wordBound = inst.encode.length + 1 + inst.numNodes +
        inst.numSym1 + inst.numSym2 + inst.numStates + 6 := rfl
    have hmid_le : inst.numSym2 * inst.numStates ≤ inst.numSym2 * inst.numStates * inst.numStates :=
      Nat.le_mul_of_pos_right _ hval.numStates_pos
  all_goals try rw [hm1]
  all_goals try rw [hm2]
  all_goals try rw [hm3]
  all_goals try rw [hm4]
  all_goals try rw [hm5]
  all_goals try exact (evalPassProg_spec hval hw).1
  all_goals try fits
  obtain ⟨-, -, -, -, hroot_eq, -⟩ := framedTriple_iff_realization.mp (evalPassProg_spec hval hw).2
  dsimp only [dftaEnv] at hroot_eq
  rw [← hfr₀] at hroot_eq
  rw [hroot_eq]
  have hroot_lt := inst.evalStates_lt hval (Nat.sub_lt hval.nodes_pos Nat.zero_lt_one)
  fits

/-! ### Top-level Word-RAM linear-time evaluator theorems -/

/-- One fixed exact-basis Word-RAM program evaluates any valid serialized `BinaryDFTAInstance`
in `≤ C * (inst.numNodes + 1) + 1` instructions (with constant `C` independent of `numStates` and
symbol counts) at every word width `w` satisfying `Fits w inst.wordBound` and
`InputFits w inst.encode`. -/
theorem exists_program_evalBinaryDFTA :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      prog.ComputesInTime
        (fun _ inst => inst.encode)
        (fun inst _ => C * (inst.numNodes + 1) + 1)
        (fun inst w => inst.Valid ∧ Fits w inst.wordBound)
        BinaryDFTAInstance.result := by
  obtain ⟨r, C, pc, prog, _, _, hexec⟩ :=
    runBinaryDFTAProg_realizesBounded.toRealizes.exists_standard_init_program_state_from_words
      (0 : Fin 1)
  refine ⟨r, C * 9, prog, fun inst w ⟨hval, hw⟩ hin => ?_⟩
  obtain ⟨hval_hist, hres, hcost⟩ := runBinaryDFTAProg_spec inst hval hw
  have hfit_len : Fits w (inst.encode.length + 1) :=
    hw.of_le (by
      unfold BinaryDFTAInstance.wordBound
      omega)
  obtain ⟨y, n, hruns, hhalt, _, _, hn_le⟩ :=
    hexec w () inst.encode (fun j => Fin.elim0 j) (Nat.zero_le _) hfit_len hin
      ⟨inst, rfl, hval, hw⟩ hval_hist
  rw [clientResult_width, hres] at hhalt
  have hstep_le : memoryCost (runBinaryDFTAProg ()) (Memory.State.init inst.encode) + 0 + 1 ≤
      9 * (inst.numNodes + 1) := by
    unfold BinaryDFTAInstance.stepBound at hcost
    omega
  refine ⟨n + 1, ⟨⟨pc, y⟩, n, hruns, hhalt, rfl⟩, hn_le.trans ?_⟩
  dsimp only
  rw [Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left C hstep_le) 1

/-- Uniform exact-basis Word-RAM computability certificate for valid `BinaryDFTAInstance`
evaluation in linear time `O(inst.numNodes)`. -/
theorem uniformComputableInTime_evalBinaryDFTA :
    ∃ C : ℕ,
      UniformComputableInTime .exact
        (fun inst : { inst : BinaryDFTAInstance // inst.Valid } => inst.val.result)
        (fun _ inst => inst.val.encode)
        (fun inst _ => C * (inst.val.numNodes + 1) + 1)
        (fun inst w => Fits w inst.val.wordBound) := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_evalBinaryDFTA
  refine ⟨C, r, prog, fun inst w hw hin => hcomp inst.val w ⟨inst.property, hw⟩ hin, fun inst => ?_⟩
  obtain ⟨w, hw_le, hin⟩ := InputFits.exists_width inst.val.encode inst.val.wordBound
  exact ⟨w, (fits_self inst.val.wordBound).mono hw_le, hin⟩

/-- **Linear-time Word-RAM membership for bottom-up binary tree automata** (Courcelle and
Engelfriet 2012, Theorem 6.3(1)): one fixed exact-basis Word-RAM program decides `t ∈ M.language`
(returning `1` if `M.eval t ∈ M.accept`, else `0`) from the pre-serialized instance
`BinaryDFTAInstance.ofTreeAutomaton E M eQ t` in `≤ C * (t.size + 1) + 1` instructions (`C`
independent of `M`, `A`, and `Q`) at every word width `w` satisfying `Fits w inst.wordBound`. -/
theorem exists_program_treeAutomaton_linear :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      ∀ {A : RankedAlphabet.{u}}, A.maxRank ≤ 2 → ∀ {Q : ℕ}
        (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q)
        (t : RTree A) (w : ℕ),
        let inst := BinaryDFTAInstance.ofTreeAutomaton E M eQ t
        Fits w inst.wordBound →
        ∃ steps,
          Executes w prog (.init inst.encode) (if M.eval t ∈ M.accept then 1 else 0) steps ∧
          steps ≤ C * (t.size + 1) + 1 := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_evalBinaryDFTA
  refine ⟨r, C, prog, fun {A} hmax {Q} E M eQ t w hw => ?_⟩
  let inst := BinaryDFTAInstance.ofTreeAutomaton E M eQ t
  have hval := BinaryDFTAInstance.valid_ofTreeAutomaton hmax E M eQ t
  obtain ⟨steps, hexec, hsteps⟩ := hcomp inst w ⟨hval, hw⟩ (inst.inputFits_encode hval hw)
  dsimp only [inst] at hexec hsteps
  rw [BinaryDFTAInstance.result_ofTreeAutomaton hmax] at hexec
  rw [BinaryDFTAInstance.numNodes_ofTreeAutomaton hmax] at hsteps
  exact ⟨steps, hexec, hsteps⟩

/-! ### Inline accepting, rejecting, and single-leaf boundary witnesses -/

/-- A 2-state parity DFTA over a binary alphabet (1 leaf symbol `0` with value `1`, 1 unary
negation symbol, 1 binary XOR symbol): accepts a tree iff its bottom-up parity is `1`. -/
private def parityInst (nodes : List BinaryTreeNode) : BinaryDFTAInstance where
  numStates := 2
  numSym0 := 1
  numSym1 := 1
  numSym2 := 1
  delta0 := [1]
  delta1 := [1, 0]
  delta2 := [0, 1, 1, 0]
  accept := [false, true]
  nodes := nodes

/-- Single-leaf accepting witness (`arity = 0`, 1 node -> state `1`, accepted). -/
private example :
    let inst := parityInst [⟨0, 0, 0, 0⟩]
    inst.Valid ∧ inst.result = 1 ∧ inst.numNodes = 1 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst],
    by simp [parityInst], ?_⟩, rfl, rfl⟩
  intro i hi
  have hi0 : i = 0 := by
    simp only [parityInst, List.length_singleton] at hi
    omega
  subst hi0
  exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩

/-- Rejecting binary-tree witness (`XOR(leaf, leaf)` -> state `0`, rejected). -/
private example :
    let inst := parityInst [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 1⟩]
    inst.Valid ∧ inst.result = 0 ∧ inst.numNodes = 3 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst],
    by simp [parityInst], ?_⟩, rfl, rfl⟩
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp only [parityInst, List.length_cons, List.length_nil] at hi
    omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩
  · exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst]⟩)

/-- Accepting unary-over-binary witness (`NOT(XOR(leaf, leaf))` -> state `1`, accepted). -/
private example :
    let inst := parityInst [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 1⟩, ⟨1, 0, 2, 0⟩]
    inst.Valid ∧ inst.result = 1 ∧ inst.numNodes = 4 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst],
    by simp [parityInst], ?_⟩, rfl, rfl⟩
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [parityInst, List.length_cons, List.length_nil] at hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩
  · exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst]⟩)
  · exact Or.inr (Or.inl ⟨rfl, by simp [parityInst], by simp [parityInst], rfl⟩)

end Cslib.Algorithms.WordRAM.TreeDecomposition
