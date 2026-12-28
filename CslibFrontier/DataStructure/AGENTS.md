# Data Structures Guide (`CslibFrontier/DataStructure/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/taste.md](../../policy/taste.md),
[choosing-models.md](../../manual/workflows/choosing-models.md), and
[executable-runtime.md](../../review/rubrics/traps/executable-runtime.md). For Word-RAM semantics and
tactics see [Computability/WordRAM/AGENTS.md](../Computability/WordRAM/AGENTS.md).

## Canonical Spine

| Layer | Modules | Key APIs |
|---|---|---|
| State transitions | [StateTransition](StateTransition.lean), [Impl](StateTransition/Impl.lean), [Module](StateTransition/Module.lean), [Resource](StateTransition/Resource.lean) | `StateTransitionSpec`, `Client`, `StateTransitionImpl`, `Module`, `Bound` |
| Refinement & cost | [Refinement](StateTransition/Refinement.lean), [Amortized](StateTransition/Amortized.lean), [ExpectedAmortized](StateTransition/ExpectedAmortized.lean), [Hoare](StateTransition/Hoare.lean), [CostHoare](StateTransition/CostHoare.lean), [SeedCoupled](StateTransition/SeedCoupled.lean) | `Refinement`, `Amortized`, `expectedAmortizedSequence`, `Hoare`, `CostHoare`, `CoupledState` |
| Standard ADTs | [Dynamic/Spec](Dictionary/Dynamic/Spec.lean), [OrderedSet/Spec](OrderedSet/Spec.lean), [PriorityQueue/Spec](PriorityQueue/Spec.lean), [DisjointSet/Spec](DisjointSet/Spec.lean), [Online/Basic](Online/Basic.lean) | `Dynamic.spec`, `OrderedSet.spec`, `minPQSpec`, `indexedMinPQSpec`, `DisjointSet.spec`, `Online.Problem` |
| Memory & records | [Spec](Memory/Spec.lean), [Alloc](Memory/Alloc.lean), [Frame](Memory/Frame.lean), [Field](Memory/Field.lean), [Triple](Memory/Triple.lean), [TripleFrame](Memory/TripleFrame.lean), [Record](Memory/Record.lean), [BitSlice](Memory/BitSlice.lean), [PackedRecord](Memory/PackedRecord.lean) | `Memory.Prog`, `Allocator`, `Framed`, `Triple`, `PackedRecord.Layout`, `PackedRecord.Layout.abs`, `packedWords` |
| Word-RAM & bit-packed | [WordRAM/StateTransition](WordRAM/StateTransition.lean), [BitPackedArray](Dictionary/WordRAM/BitPackedArray.lean), [BitSliceProg](Dictionary/WordRAM/BitPackedArrayProg/BitSlice.lean), [ValidProg](Dictionary/WordRAM/ValidProg.lean), [Tactic/ValidProg](../Tactic/ValidProg.lean) | `WordRAM.StateTransitionImpl`, `readBitSliceGenProg`, `writeBitSliceGenProg`, `ValidMem`, `ValidProg`, `valid_prog`, `prog_cost` |
| Trees & DSU | [AVLTree/PointerMachine](AVLTree/PointerMachine.lean), [Rotation](SearchTree/PointerMachine/Structured/Rotation.lean), [BSTModel](SplayTree/BSTModel.lean), [UnionFind](DisjointSet/UnionFind.lean) | Structured `PointerMachine` programs, zero-`Real` `BSTModel`, `UnionFind` |

## Reuse, Layering & Hygiene

- **One ADT spec & refinement chain:** Target `StateTransitionSpec` (reusing standard ADTs above)
  and prove amortized/expected bounds via `StateTransition.{Refinement,Amortized,ExpectedAmortized,SeedCoupled}`
  instead of a private op/trace calculus.
- **Packed records & Word-RAM ops:** Reuse `Memory.PackedRecord`, `Memory.BitSlice`,
  `BitPackedArrayProg/BitSlice`, `ValidProg`, and `valid_prog` / `prog_cost` rather than manual
  bit-offset framing. Author PointerMachine trees via `Structured` programs (no flat clones), and
  parameterize resizable/pooled variants over shared slot-store ops rather than cloning dispatch
  trees.
- **No `Real` in combinatorial models, no `import all`:** Keep structural/BST/counting models
  (`BSTModel`, `HashFamily/`) free of `Real` when `ℕ`/`ℤ`/`ℚ` suffice; never add `import all`.
- **DAG & hubs:** Keep `StateTransition → Memory → {WordRAM, SearchTree, OrderedSet, Online} → Concrete`
  acyclic (legacy reverse edges are tech debt, not precedent). High-fan-in hubs include
  `StateTransition`, `StateTransition.{Impl,Module,Resource,Amortized,Composition,Hoare,CostHoare,Refinement,ClientMap}`,
  and `Memory.{Spec,Frame}` (check live fan-out with
  [check_hub_impact.py](../../scripts/check_hub_impact.py)). Keep `public import`s minimal and
  modules cohesive (~200–1,200 LOC).
