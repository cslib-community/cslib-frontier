# Circuit Guide (`CslibFrontier/Computability/Circuit/`)

Supplement to [AGENTS.md](../../../AGENTS.md), [policy/taste.md](../../../policy/taste.md), and
[choosing-models.md](../../../manual/workflows/choosing-models.md).

## Canonical Spine

| Layer | Modules | Key APIs |
|---|---|---|
| Core & Boolean | Upstream `Cslib.Computability.Circuit.{Basic,Boolean.Basic}`; [Basic.lean](Basic.lean) | `Circuit`, `Program`, `Signature`, `Boolean.signature`, `Circuit.eval_of_output_eq_gate` |
| Unbounded & formulas | [Unbounded.lean](Boolean/Unbounded.lean), [Boolean/Formula.lean](Boolean/Formula.lean), [Simps.lean](Simps.lean), [Boolean/Simps.lean](Boolean/Simps.lean) | `Unbounded.signature`, `extSignature`, `Formula.{const,not,and,or,orList,andList}`, `circuit_simps`, `circuit_bound` |
| Arithmetic & quantum | [Arithmetic.lean](Arithmetic.lean), [Quantum/Basic.lean](Quantum/Basic.lean) | `arithSignature`, `affineSignature`, `Interpretation.IsPolynomial`, `Quantum.{Gate,Circuit}`, `PlacedGate` |
| `L`-uniformity | [UniformDepth.lean](Boolean/UniformDepth.lean), [Encoding/LogSpace.lean](Encoding/LogSpace.lean), [Boolean/Encoding/LogSpace.lean](Boolean/Encoding/LogSpace.lean) | `Circuit.IsLogspaceUniform`, `LogspaceUniformNC`, `LinearSpaceCodeOn`/`LinearSpaceCode`, `formula_{const,not,and,or}` |
| Uniform NC | [Modular/LogSpace.lean](Boolean/Modular/LogSpace.lean), [MatrixSquaring.lean](Boolean/UniformNC/MatrixSquaring.lean), [IntegerMatrixPowering.lean](Boolean/UniformNC/IntegerMatrixPowering.lean), [LogCFL.lean](Boolean/UniformNC/LogCFL.lean) | `Modular.{sumWords,dotProduct,negWord,vecMatMul,matMul,binPowStep}`, `reachCircuit`, `matPowCircuit`, `LogCFL_subset_LUniformNC_two` |
| Threshold & radix | [WeightedThreshold.lean](Boolean/WeightedThreshold.lean), [CapacityCircuit.lean](Boolean/WeightedThreshold/CapacityCircuit.lean), [RadixSort.lean](../Machines/Turing/MultiTape/Complexity/BigO/RadixSort.lean) | `wireWeight`, `weightedInterpretation`, `BlockDecomposition`, `weightedBlockDecomposition`, `radixSortLSB`, `gatherByKey` |

## Reuse Rules

- **Compositional `L`-uniformity:** Build via `LinearSpaceCodeOn` (`wiring`, `oneGate`, `append`,
  `comp`, `appendFamily`, `pi_uniform`, `stepChain`, `balanced`), conclude uniformity via
  `LinearSpaceCode.computableInLogSpace` (requiring total `LinearSpaceCode`), and reuse
  `formula_{const,not,and,or}`, `Modular.*`, `matPowCircuit`, `reachCircuit`—no hand-rolled
  gate-bit writers or De Morgan coders.
- **Arithmetic & sorting/threshold:** Use Mathlib `MvPolynomial.IsHomogeneous`, `Finsupp.degree`,
  `Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic` (`irreducible_of_totalDegree_eq_one`,
  `irreducible_of_disjoint_support`), not local copies. Reuse `wireWeight`,
  `weightedBlockDecomposition`, `gatherByKey` (`computableInO_gatherByKey`).

## Pitfalls & Hub Discipline

- **Records & encodings:** Named `structure`s (no `.1.2` chains) with `enc_structure`
  ([AGENTS.md](../../../AGENTS.md#structures-for-domain-objects-and-records)).
- **No `[simp]` on step/transition tables:** Use `simp only`, `circuit_simps`, `circuit_bound`.
- **Hubs:** Keep high-fan-in hubs—including [SignatureHom.lean](SignatureHom.lean),
  [Program.lean](Program.lean), [Depth.lean](Depth.lean),
  [CompositionDepth.lean](CompositionDepth.lean), [Pi.lean](Pi.lean), [Formula.lean](Formula.lean),
  [Simulation.lean](Simulation.lean), [Boolean/Formula.lean](Boolean/Formula.lean), and
  [Encoding/Basic.lean](Encoding/Basic.lean) (check live fan-out with
  [check_hub_impact.py](../../../scripts/check_hub_impact.py))—lean: put lemmas in leaves, use
  plain `import` for proof-only deps, never copy `Cslib.Computability.Circuit.Boolean.Basic`.
