/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ChildCursor
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ChildNumbering
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CoeffScheme
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildPolyTime
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRecovery
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PacketEvaluator
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PacketTerms

/-!
# Tests for native tensor-network evaluators, child cursors, and recovery

Concrete checks, boundary cases (cursor termination, out-of-range ports, zero exponents, vanishing
column bits), and `enc_structure` word-preservation guards (`encState`, `encStepInput`, `encAcc`,
`encChildInput`, `Terms.encNode`, `encPacketDesc`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkNative

open Cslib Cslib.Circuits.Frontier

/-! ### Child cursor and `encState` / `encStepInput` / `encAcc` guards -/

private def ws (t : ℕ) : List ℕ := if t = 0 then [1] else [1, 2]
private def ps (_ : ℕ) : ℕ := 2
private def cursorVal (s : ChildCursor.State) : ℕ := s.node + s.exps.sum + s.group + 1

example : ChildCursor.cursorList ws ps 2 1 2 =
    [⟨0, 0, [0], 0⟩, ⟨0, 0, [0], 1⟩, ⟨0, 0, [1], 0⟩, ⟨0, 0, [1], 1⟩,
      ⟨1, 0, [0, 0], 0⟩, ⟨1, 0, [0, 0], 1⟩, ⟨1, 0, [1, 0], 0⟩, ⟨1, 0, [1, 0], 1⟩] := by
  decide +kernel

example : ChildCursor.cursorStart ws = ⟨0, 0, [0], 0⟩ ∧
    ChildCursor.cursorNext ws ps 2 1 2 ⟨0, 0, [0], 1⟩ = some ⟨0, 0, [1], 0⟩ ∧
    ChildCursor.cursorNext ws ps 2 1 2 ⟨0, 0, [1], 1⟩ = some ⟨1, 0, [0, 0], 0⟩ ∧
    ChildCursor.cursorNext ws ps 2 1 2 ⟨1, 0, [1, 0], 1⟩ = none ∧
    ChildCursor.runAcc ws ps 2 (· * ·) (· + ·) 1 0 cursorVal
      (ChildCursor.cursorList ws ps 2 1 2) ⟨1, 0, []⟩ = ⟨1, 0, [8, 18]⟩ := by
  decide +kernel

-- `encState` agrees bit-for-bit with the former right-nested tuple encoding.
example (s : ChildCursor.State) :
    ChildCursor.encState s =
      Encoding.encProd Turing.MultiTapeTM.encUnary
        (Encoding.encProd Turing.MultiTapeTM.encUnary
          (Encoding.encProd
            (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)
            Turing.MultiTapeTM.encUnary))
        (s.node, s.point, s.exps, s.group) := rfl

-- `encStepInput` agrees bit-for-bit with the former left-grouped tuple encoding.
example (x : ChildCursor.StepInput) :
    ChildCursor.encStepInput x =
      Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))
          (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encUnary)))
        ChildCursor.encState
        (((x.params.counts.numNodes, x.params.counts.numPoints, x.params.counts.numGroups),
          (x.params.nodeData.weights, x.params.nodeData.budget, x.params.nodeData.nextLen)),
          x.state) := rfl

-- `encAcc` agrees bit-for-bit with the former right-nested tuple encoding.
example {S : Type} (encS : S ↪ List Bool) (acc : ChildCursor.Acc S) :
    ChildCursor.encAcc encS acc =
      Turing.MultiTapeTM.encProd encS
        (Turing.MultiTapeTM.encProd encS (Turing.MultiTapeTM.encList encS))
        (acc.prod, acc.sum, acc.stored) := rfl

/-! ### Child numbering, `encChildInput` guard, and native child construction -/

example : ChildNumbering.childEdgeList [0, 1, 0, 1] 0 [(0, 2), (0, 3), (1, 2), (1, 3)]
      [0, 0, 1, 1] = [(0, 2), (0, 2), (1, 2), (1, 3)] ∧
    (List.range 4).map (ChildNumbering.childPorts [(0, 2), (0, 2), (1, 2), (1, 3)]) =
      [[0, 1], [2, 3], [0, 1, 2], [3]] := by
  decide +kernel

-- `encChildInput` agrees bit-for-bit with the former left-grouped tuple encoding.
example (x : ChildNumbering.ChildInput) :
    ChildNumbering.encChildInput x =
      Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
        ((x.selection.groups, x.selection.group), (x.parent.edges, x.parent.packets)) := rfl

private def onesTable (n : ℕ) : VertexDesc (List ℕ) := .inl (List.replicate n 1)

private def childPath : DescribedNetwork (VertexDesc (List ℕ)) :=
  ⟨2, [([1, 0], onesTable 4), ([0], onesTable 2), ([1], onesTable 2)]⟩

private def childNet : DescribedNetwork (VertexDesc (List ℕ)) :=
  NativeChild.nativeChild [1] 1 0 3 (-1) [0] 1 childPath (([[0]], [[0], [1]]), 1, [(0, 0), (0, 1)])
    [] 0

example : childPath.IsRowsFirstBipartite 1 ∧ ¬ childPath.IsRowsFirstBipartite 2 ∧
    childPath.edgeEnds = [(0, 1), (0, 2)] ∧
    childNet.numEdges = 3 ∧
    childNet.vertices.map Prod.fst = [[1, 0], [2], [0, 1, 2]] ∧
    (childNet.vertices.getD 2 ([], .inl [])).2.getRight?.map (fun d => d.ports) =
      some [(true, 0), (true, 1), (false, 0)] ∧
    NativeChild.childRows 1 0 childPath (([[0]], [[0], [1]]), 1, [(0, 0), (0, 1)]) 0 = 2 ∧
    childNet.IsRowsFirstBipartite 2 ∧
    NativeChild.modeWeights 2 2 3 = [1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3] ∧
    NativeChild.betaSlice 0 3 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] 1 = [7, 8, 9, 10, 11, 12] ∧
    NativeChild.portRank [0, 1] 0 [(0, 1)] Prod.fst 3 = 3 := by
  decide

/-! ### Coefficient extraction scheme and `Terms.encNode` guard -/

private def coeffTerms : CoeffScheme.Terms Unit ℕ where
  prec _ := (3, [1, 1])
  modes _ := [0, 2]
  term _ r o := match o with
    | none => [r, 0]
    | some k => [k + 1, 1]

example : coeffTerms.value () [1, 2] [1, 0, 0] = [3, 3] ∧
    coeffTerms.scheme.run coeffTerms.fuel id ⟨(), [1, 2], [1, 0, 0]⟩ = some [3, 3] ∧
    coeffTerms.value () [1, 2] [0, 0, 0] = [2, 0] ∧
    coeffTerms.value () [1] [2, 0, 0] = [0, 0] ∧
    CoeffScheme.count 2 2 = 13 := by
  decide

-- `encNode` agrees bit-for-bit with the former right-nested tuple encoding.
example {C Rw : Type} (encC : C ↪ List Bool) (encRw : Rw ↪ List Bool)
    (x : CoeffScheme.Node C Rw) :
    CoeffScheme.Terms.encNode encC encRw x =
      Turing.MultiTapeTM.encProd encC
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList encRw)
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
        (x.ctx, (x.rows, x.exps)) := rfl

/-! ### Native recovery arithmetic -/

example : NativeRecovery.diffConst 3 [1, 1] 2 5 = [5, 0] ∧
    NativeRecovery.slopeConst 3 [1, 1] 1 3 1 = [2, 0] ∧
    NativeRecovery.slopeConst 3 [1, 1] 1 0 3 = [4, 0] ∧
    GaloisRingArith.tmul 3 [1, 1] 2 [[1, 0], [1, 0]] [[1, 0], [1, 0]] = [[1, 0], [2, 0]] ∧
    GaloisRingArith.shiftDown 1 [6, 2] = [3, 1] ∧
    (NativeRecovery.twoVal 4 12, NativeRecovery.twoVal 4 5, NativeRecovery.twoVal 4 0) =
      (2, 0, 0) ∧
    (NativeRecovery.mult 1 1 1 1, NativeRecovery.mult 1 1 1 3, NativeRecovery.mult 1 1 1 0) =
      (1, 1, 0) ∧
    NativeRecovery.storeValue (NativeRecovery.storeValue [] 1 [4, 0]) 3 [6, 0] =
      [[], [[4, 0]], [], [[6, 0]]] ∧
    NativeRecovery.recover 3 2 [1, 1] 1 1 1 [[0, 0]] [[], [[4, 0]], [], [[6, 0]]] = [5, 0] ∧
    NativeRecovery.recover 3 4 [1, 1] 1 1 1 [[0, 0]] [[], [[4, 0]], [], [[6, 0]]] = [5, 0] := by
  decide

/-! ### Packet evaluator, packet terms, vertex descriptors, and `encPacketDesc` guard -/

private def packetCtx : NativePacket.PacketCtx :=
  ⟨3, [1, 1], 1, 2, 0, 2, 1, 2, true, false, true, [(1, true)], [0, 1]⟩

private def packetDesc : NativePacket.PacketDesc :=
  ⟨packetCtx, [(true, 0), (false, 1)], [0, 0, 0, 0]⟩

private def vertexCtx : NativePacket.PacketCtx :=
  ⟨3, [1, 1], 1, 2, 0, 2, 1, 2, true, false, true, [], [0, 1]⟩

private def vertexDesc : VertexDesc (List ℕ) :=
  .inr ⟨vertexCtx, [(true, 0), (false, 1)], [0, 0, 0, 0]⟩

example : NativePacket.twoVal 12 = 2 ∧ NativePacket.twoVal (-8) = 3 ∧
    NativePacket.twoVal 0 = 0 ∧
    NativePacket.kernelUnitList 3 [1, 1] 2 = [7, 0] ∧
    NativePacket.kernelValueList 3 [1, 1] 1 2 1 1 [0, 1] = [5, 2] ∧
    NativePacket.kernelValueList 3 [1, 1] 1 2 1 0 [0, 0] = [0, 0] ∧
    NativePacket.crossRatioList 3 [1, 1] 1 0 1 0 [1, 0] = [2, 0] ∧
    NativePacket.packetEntryList 3 [1, 1] 1 2 0 1 2 true false true (fun _ => 0)
      [(0, true)] [(1, true)] [0, 1] = [5, 2] ∧
    NativePacket.packetEntryList 3 [1, 1] 1 2 0 1 2 true false true (fun _ => 0)
      [(0, false)] [(1, true)] [0, 1] =
      GaloisRingArith.sub 3 [1, 1] (GaloisRingArith.one [1, 1]) [5, 2] ∧
    NativePacket.packetEntryList 3 [1, 1] 1 2 0 1 2 true false true
      (fun k => if k = 1 then 1 else 0) [(0, true)] [(1, true)] [0, 1] =
      NativePacket.modeCoeffList 3 [1, 1] 1 2 0 1 true 0 0 1 [0, 1] := by
  decide

example : NativePacket.packetEntryNative packetCtx [(0, true)] [0, 0, 0, 0] = [5, 2] ∧
    NativePacket.packetEntryNative packetCtx [(0, true)] [0, 1, 0, 0] =
      NativePacket.modeCoeffList 3 [1, 1] 1 2 0 1 true 0 0 1 [0, 1] ∧
    NativePacket.packetVertexEntry packetDesc [true, true] = [5, 2] ∧
    NativePacket.packetVertexEntry packetDesc [true, false] = [0, 0] ∧
    VertexDesc.entry tableEntry (.inl [3, 5, 7, 9]) [true, false] = [5] ∧
    VertexDesc.entry tableEntry vertexDesc [true, true] = [5, 2] ∧
    VertexDesc.rowPorts vertexDesc [true, true] = 1 ∧
    NativePacket.sidePorts [(true, 3), (false, 1), (true, 2)] [true, false, false] true =
      [(3, true), (2, false)] ∧
    NativePacket.sidePorts [(true, 3), (false, 1), (true, 2)] [true, false, false] false =
      [(1, false)] := by
  decide

-- `encPacketDesc` agrees bit-for-bit with the former right-nested tuple encoding.
example (d : NativePacket.PacketDesc) :
    NativePacket.encPacketDesc d =
      Turing.MultiTapeTM.encProd NativePacket.PacketCtx.enc
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
        (d.ctx, (d.ports, d.exponents)) := rfl

end CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkNative
