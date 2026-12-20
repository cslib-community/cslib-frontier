# Algorithms Guide (`CslibFrontier/Algorithms/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/statements.md](../../policy/statements.md),
[policy/taste.md](../../policy/taste.md), and
[manual/canonical-spines.md](../../manual/canonical-spines.md). For Word-RAM algorithm building
blocks, tactics, and `Memory.Prog` idioms, read [WordRAM/AGENTS.md](WordRAM/AGENTS.md) and
[Computability/WordRAM/AGENTS.md](../Computability/WordRAM/AGENTS.md).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| Word-RAM graph & flow | [WordRAM/AGENTS.md](WordRAM/AGENTS.md), [WordRAM/DFS.lean](WordRAM/DFS.lean), [WordRAM/DFS/Programs.lean](WordRAM/DFS/Programs.lean), [WordRAM/Dijkstra/Fibonacci.lean](WordRAM/Dijkstra/Fibonacci.lean), [WordRAM/CostScalingMinCostFlow.lean](WordRAM/CostScalingMinCostFlow.lean) | `topoProgram`, `sccProgram`, `computesListInTime_sccProgram`, `fibonacciStatement`, cost-scaling min-cost flow |
| Pure/functional algorithms | [Lean/Submodular/Basic.lean](Lean/Submodular/Basic.lean), [Lean/MaxFlow/BipartiteMatching.lean](Lean/MaxFlow/BipartiteMatching.lean), [Lean/Parsing/Earley.lean](Lean/Parsing/Earley.lean), [Lean/ChordalColoring/Basic.lean](Lean/ChordalColoring/Basic.lean) | `IsSubmodular`, `isMatching_flowToMatching`, `simulates_cykSchema_buEarleySchema`, `IsChordal.chromaticNumber_eq_cliqueNum` |
| Statistical & spectral recovery | [PlantedClique/EigenvectorPolyTime.lean](PlantedClique/EigenvectorPolyTime.lean), [CommunityDetection/Final.lean](CommunityDetection/Final.lean) | `searchProblem_eigenvector_hasPPTSolver`, `searchProblem_recoverSpectral_failure_le` (see topic `README.md` files for parameter tables) |
| Continuous optimization & LP | [Optimization/FirstOrder/NesterovAGD.lean](Optimization/FirstOrder/NesterovAGD.lean), [LinearProgramming/StronglyPolynomial/RAM.lean](LinearProgramming/StronglyPolynomial/RAM.lean) | `nesterovSCAGD_linear_rate`, `scAGDPotential_step_le`, strongly polynomial LP minor compression & RAM solver |
| Fine-grained & algebraic | [WordRAM/ThreeSum/Decision/Subquadratic.lean](WordRAM/ThreeSum/Decision/Subquadratic.lean), [MatrixMultiplication/Schonhage/Tiling.lean](MatrixMultiplication/Schonhage/Tiling.lean), [SAT/F2PolySystemSAT.lean](SAT/F2PolySystemSAT.lean) | `ThreeSum.Decision.exists_subquadratic_runs`, Schönhage tiling, sub-$2^n$ GF(2) polynomial SAT |

## Authoring, Layering & Cost Conventions

- **Separate functional spec from machine realization:** Prove mathematical correctness and
  invariants on pure Lean structures (`Algorithms/Lean/` or clean state types), then refine into
  `Memory.Prog` + `Realizes` (`Algorithms/WordRAM/`) or native `Turing.MultiTapeTM` certificates
  (`polytime` / `ppt`). Never import `TimeM` or invent an ad-hoc tick monad.
- **Reuse shared primitives before coding inline:** Reuse `Algorithms/WordRAM/` building blocks
  (`CSR`, `MergeSort`, `CountingSort`, `BinarySearch`, `DFS`) and `DataStructure/` containers
  (`DisjointSet`, `PriorityQueue`, `Dictionary`, `Memory/PackedRecord`).
- **Keep pure math free of heavy machine imports:** Modules under `Algorithms/Lean/` should not
  import `WordRAM` unless bridging to a realization; check fan-out with
  [check_hub_impact.py](../../scripts/check_hub_impact.py).

## Golden-Path Exemplars

- **`scoped grind` potential & layout proofs:**
  [Optimization/FirstOrder/NesterovAGD.lean](Optimization/FirstOrder/NesterovAGD.lean) (clean
  potential-drop recurrences with `scoped grind`),
  [LinearProgramming/StronglyPolynomial/RAM.lean](LinearProgramming/StronglyPolynomial/RAM.lean),
  and [WordRAM/MinimumSpanningForest/Partition/Layout.lean](WordRAM/MinimumSpanningForest/Partition/Layout.lean).
- **Clean multi-stage Word-RAM architecture:**
  [WordRAM/DFS.lean](WordRAM/DFS.lean) (`CSR`, `Visit`, `ForwardDFS`, `Transpose`, `Kosaraju`,
  `Programs`) and [WordRAM/CountingSort.lean](WordRAM/CountingSort.lean).
