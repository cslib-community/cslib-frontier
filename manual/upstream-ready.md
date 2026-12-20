# Upstream-ready Foundations graduation catalog

This catalog identifies 50 clean, reusable, zero-domain-coupling modules under
[CslibFrontier/Foundations/](../CslibFrontier/Foundations/AGENTS.md) that are strong immediate
candidates for upstreaming to Mathlib or CSLib. It complements
[upstream reuse and source credit](design-and-assurance/upstream-and-credit.md) and the live
repository planner (`scripts/upstream_plan.py`).

## Snapshot census and selection criteria

At commit `0e24089be0cd`, `CslibFrontier/Foundations/` contains **3,527** Lean modules
(**820** marked as Mathlib candidates with **378** zero-local-dependency leaves, **456** CSLib
zero-dependency leaves, and only **1** vendored-blocked module). Across the whole repository,
`scripts/upstream_plan.py summary` indexes **20,131** modules (**832** Mathlib candidates,
**386** zero-local-dependency Mathlib leaves, **272** warning-free).

Every module listed below satisfies all six graduation screens on current source:

- **Zero domain coupling:** no imports from outside `CslibFrontier.Foundations.*`,
  `CslibFrontier.Init`, `Mathlib.*`, `Std.*`, or `Init.*` (and no non-`Init` `Cslib.*` imports
  on Mathlib-targeted leaves).
- **Minimal local dependency depth:** at most one local `Foundations` import (**40** of the 50
  are strict zero-dependency leaves depending only on `Init` and Mathlib).
- **Clean proof hygiene:** zero `sorry`, zero custom axioms, zero `native_decide`, zero
  `set_option maxHeartbeats` overrides, zero `erw` calls, and zero brittle positional
  (`swap`/`rotate_left`/`convert ... using`/6+-tuple) tactic chains.
- **Documentation completeness:** module docstring present (`/-!`) and high declaration docstring
  coverage (`>= 75%`).
- **Demonstrated reuse:** active downstream consumers across `CslibFrontier/` (the 50 selected
  modules account for **1,565** direct downstream imports).
- **Track classification:** **47** Mathlib-targeted general mathematics modules and **3**
  CSLib-targeted core `BitString`/Boolean-analysis modules.

## Graduation workflow

Before opening an upstream PR, inspect exact dependency closures, destination hints, and
readiness warnings with the repository scripts:

```sh
# Whole-repository census and zero-dependency leaf list
python3 scripts/upstream_plan.py summary
python3 scripts/upstream_plan.py leaves --kind mathlib

# Inspect or stage a Mathlib candidate with destination and import checks
python3 scripts/upstream_plan.py prepare-mathlib CslibFrontier.Foundations.Data.Finset.Expect

# Preview copying a CSLib candidate with import rewriting and marker removal
python3 scripts/upstream.py CslibFrontier.Foundations.Data.BitString.Sign --cslib ../cslib --dry-run
```

Before submitting a Mathlib PR, verify three polish items on the candidate file:

- **Namespace alignment:** strip any `Cslib.ForMathlib.*` prefix (e.g.,
  `Cslib.ForMathlib.Matrix` or `Cslib.ForMathlib.EuclideanSpace`) to the standard Mathlib
  namespace (`Matrix`, `EuclideanSpace`, `Finset`, `Polynomial`, `ProbabilityTheory`).
- **Upstream marker hygiene:** confirm the `-- upstream:` line names a concrete Mathlib target
  file or directory rather than a free-form note, and drop any `CslibFrontier.Init` import
  during export.
- **Linter and style parity:** run `#lint in <Module>` (zero `docBlame`/`simpNF`/`simpComm`
  findings) and verify general typeclass binders (`[CommRing R]`, `[Field K]`, `[RCLike 𝕜]`).

## Top 50 upstream-ready Foundations modules

Column key: **Target** gives the intended upstream repository (`Mathlib` or `CSLib`); **Deps**
lists `(local Foundations imports / Mathlib imports)`; **In** is the direct importer count across
`CslibFrontier/`; **Thms** is the public theorem/lemma count; **Notes** flags any small
pre-submission polish item (such as removing a `Cslib.ForMathlib` namespace or adding an explicit
Mathlib destination path).

### Linear algebra and matrices (8)

| Module | Target | LOC | Deps (F/M) | In | Thms | Summary & polish notes |
|---|---|---:|---:|---:|---:|---|
| [LinearAlgebra/Matrix/Rank.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean) | Mathlib | 377 | 0/7 | 56 | 16 | Subadditivity of matrix rank and rank factorization (strip `Cslib.ForMathlib.Matrix`; specify target path) |
| [LinearAlgebra/Matrix/Spectral.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/Spectral.lean) | Mathlib | 432 | 0/1 | 48 | 26 | Spectral Calculus, Quadratic Forms, and Gram Realization for Hermitian Matrices (strip `Cslib.ForMathlib.Matrix`; specify target path) |
| [LinearAlgebra/FiniteCount.lean](../CslibFrontier/Foundations/LinearAlgebra/FiniteCount.lean) | Mathlib | 161 | 0/5 | 47 | 8 | Finite Counting for Linear Maps, Hyperplanes, and Matrices (ready now) |
| [LinearAlgebra/Matrix/PosSemidefTrace.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/PosSemidefTrace.lean) | Mathlib | 133 | 0/1 | 24 | 6 | Traces of products of positive semidefinite matrices (specify target path) |
| [LinearAlgebra/Matrix/BlockDiagonalOrder.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/BlockDiagonalOrder.lean) | Mathlib | 109 | 0/2 | 14 | 5 | Loewner order on block-diagonal matrices (specify target path) |
| [LinearAlgebra/Matrix/Vertex.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/Vertex.lean) | Mathlib | 477 | 0/8 | 6 | 28 | Vertices of polyhedra given by inequality systems (ready now) |
| [LinearAlgebra/Matrix/Kronecker.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/Kronecker.lean) | Mathlib | 152 | 1/2 | 14 | 9 | The rank of a Kronecker product, and its action on vectors (specify target path; 1 dep (`LinearAlgebra.Matrix.Rank`)) |
| [LinearAlgebra/Matrix/ExtendBlock.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/ExtendBlock.lean) | Mathlib | 146 | 0/1 | 4 | 9 | Extension of a matrix block by zero (specify target path) |

### Combinatorics, graphs, and expanders (6)

| Module | Target | LOC | Deps (F/M) | In | Thms | Summary & polish notes |
|---|---|---:|---:|---:|---:|---|
| [Combinatorics/SimpleGraph/Connectivity/WalkTransport.lean](../CslibFrontier/Foundations/Combinatorics/SimpleGraph/Connectivity/WalkTransport.lean) | Mathlib | 74 | 0/1 | 22 | 5 | Transport along graph reachability (specify target path) |
| [Combinatorics/PermutationPattern/Basic.lean](../CslibFrontier/Foundations/Combinatorics/PermutationPattern/Basic.lean) | Mathlib | 266 | 0/7 | 10 | 8 | Ordered permutation patterns in finite point sets (re-namespace from `Cslib.PermutationPattern`; tag Mathlib path) |
| [Combinatorics/SmallSubsets.lean](../CslibFrontier/Foundations/Combinatorics/SmallSubsets.lean) | Mathlib | 135 | 1/5 | 32 | 6 | Counting small subsets (specify target path; 1 dep (`Data.Finset.Markov`)) |
| [Combinatorics/SimpleGraph/Metric.lean](../CslibFrontier/Foundations/Combinatorics/SimpleGraph/Metric.lean) | Mathlib | 213 | 1/5 | 13 | 8 | Spheres and balls in graphs of bounded degree (1 dep (`Data.Finset.CardFilter`)) |
| [Combinatorics/SimpleGraph/Ramsey/Basic.lean](../CslibFrontier/Foundations/Combinatorics/SimpleGraph/Ramsey/Basic.lean) | Mathlib | 256 | 1/3 | 8 | 11 | Ramsey numbers of graphs (1 dep (`Combinatorics.SetFamily.Oddtown`)) |
| [Combinatorics/Expander/SimpleGraph.lean](../CslibFrontier/Foundations/Combinatorics/Expander/SimpleGraph.lean) | Mathlib | 177 | 1/3 | 11 | 9 | Rotation maps of simple graphs (re-namespace from `Cslib.RotationMap`; tag Mathlib path; 1 dep (`Combinatorics.Expander.Basic`)) |

### Probability and Gaussian analysis (3)

| Module | Target | LOC | Deps (F/M) | In | Thms | Summary & polish notes |
|---|---|---:|---:|---:|---:|---|
| [Probability/SecondMoment.lean](../CslibFrontier/Foundations/Probability/SecondMoment.lean) | Mathlib | 268 | 0/6 | 10 | 11 | Second-moment concentration for counts of locally dependent events (ready now) |
| [Probability/Gaussian/Multivariate.lean](../CslibFrontier/Foundations/Probability/Gaussian/Multivariate.lean) | Mathlib | 184 | 1/5 | 36 | 13 | Projections of the standard Gaussian measure (1 dep (`Probability.Gaussian.Real`)) |
| [Probability/Gaussian/Stein.lean](../CslibFrontier/Foundations/Probability/Gaussian/Stein.lean) | Mathlib | 121 | 0/3 | 13 | 5 | Gaussian integration by parts (ready now) |

### Analysis, inner product spaces, and lattices (7)

| Module | Target | LOC | Deps (F/M) | In | Thms | Summary & polish notes |
|---|---|---:|---:|---:|---:|---|
| [Analysis/InnerProductSpace/PiL2.lean](../CslibFrontier/Foundations/Analysis/InnerProductSpace/PiL2.lean) | Mathlib | 111 | 0/2 | 18 | 6 | Norms of matrix-vector products on `EuclideanSpace ℂ ι` (strip `Cslib.ForMathlib.EuclideanSpace`) |
| [Analysis/Convex/StdSimplex.lean](../CslibFrontier/Foundations/Analysis/Convex/StdSimplex.lean) | Mathlib | 85 | 0/1 | 16 | 5 | Standard simplex points from finite weight functions (specify target path) |
| [Analysis/InnerProductSpace/GramSchmidtOrtho.lean](../CslibFrontier/Foundations/Analysis/InnerProductSpace/GramSchmidtOrtho.lean) | Mathlib | 444 | 0/2 | 8 | 26 | Characterization and invariance of the Gram–Schmidt process (ready now) |
| [Analysis/Lattice/Minimum.lean](../CslibFrontier/Foundations/Analysis/Lattice/Minimum.lean) | Mathlib | 399 | 0/6 | 10 | 22 | Successive minima and Minkowski's bound (tag Mathlib path) |
| [Analysis/Asymptotics/GrowthDominance.lean](../CslibFrontier/Foundations/Analysis/Asymptotics/GrowthDominance.lean) | Mathlib | 149 | 0/8 | 37 | 8 | Eventual growth-rate dominance bounds (ready now) |
| [Analysis/SpecialFunctions/LogDivLogLog.lean](../CslibFrontier/Foundations/Analysis/SpecialFunctions/LogDivLogLog.lean) | Mathlib | 130 | 0/8 | 13 | 7 | Elementary factorial and `log y / log (log y)` inversion bounds (ready now) |
| [Analysis/ENNRealNatDiv.lean](../CslibFrontier/Foundations/Analysis/ENNRealNatDiv.lean) | Mathlib | 77 | 0/1 | 21 | 5 | Fractions in `ℝ≥0∞` (ready now) |

### Finite sets, averaging, and counting (6)

| Module | Target | LOC | Deps (F/M) | In | Thms | Summary & polish notes |
|---|---|---:|---:|---:|---:|---|
| [Data/Finset/Expect.lean](../CslibFrontier/Foundations/Data/Finset/Expect.lean) | Mathlib | 447 | 0/10 | 250 | 38 | Uniform averages of indicators and second moments (ready now) |
| [Data/List/Finset.lean](../CslibFrontier/Foundations/Data/List/Finset.lean) | Mathlib | 142 | 0/3 | 49 | 10 | Lengths, membership, and sums relating lists and finite sets (ready now) |
| [Data/Fintype/FiberEquiv.lean](../CslibFrontier/Foundations/Data/Fintype/FiberEquiv.lean) | Mathlib | 153 | 0/3 | 15 | 7 | Label-preserving bijections and fiber cardinalities (ready now) |
| [Data/Finset/SumAveraging.lean](../CslibFrontier/Foundations/Data/Finset/SumAveraging.lean) | Mathlib | 110 | 0/4 | 46 | 7 | Strict constant bounds and averaging for finite sums (specify target path) |
| [Data/Finset/Variance.lean](../CslibFrontier/Foundations/Data/Finset/Variance.lean) | Mathlib | 112 | 0/4 | 21 | 6 | Variance and covariance of uniform averages (ready now) |
| [Data/Finset/SymmDiff.lean](../CslibFrontier/Foundations/Data/Finset/SymmDiff.lean) | Mathlib | 112 | 0/5 | 15 | 7 | Symmetric difference on finsets and finite types (ready now) |

### Bit strings, `BitVec`, and natural-number arithmetic (7)

| Module | Target | LOC | Deps (F/M) | In | Thms | Summary & polish notes |
|---|---|---:|---:|---:|---:|---|
| [Data/Nat/Power.lean](../CslibFrontier/Foundations/Data/Nat/Power.lean) | Mathlib | 222 | 0/3 | 70 | 14 | Inequalities on powers of natural numbers (ready now) |
| [Data/Nat/Choose.lean](../CslibFrontier/Foundations/Data/Nat/Choose.lean) | Mathlib | 399 | 0/8 | 48 | 19 | Scaling bounds for binomial coefficients (ready now) |
| [Data/Nat/Bits.lean](../CslibFrontier/Foundations/Data/Nat/Bits.lean) | Mathlib | 130 | 0/4 | 26 | 11 | Recovering a natural number from its binary digits (ready now) |
| [Data/Nat/Clog.lean](../CslibFrontier/Foundations/Data/Nat/Clog.lean) | Mathlib | 150 | 0/2 | 39 | 10 | Ceiling logarithms of powers (ready now) |
| [Data/Nat/Log.lean](../CslibFrontier/Foundations/Data/Nat/Log.lean) | Mathlib | 134 | 0/1 | 85 | 9 | Powers with logarithmic exponents (ready now) |
| [Data/BitString/BitVec.lean](../CslibFrontier/Foundations/Data/BitString/BitVec.lean) | CSLib | 127 | 1/1 | 5 | 9 | Bit strings as `BitVec` words (1 dep (`Data.BitString.Basic`)) |
| [Data/BitString/Sign.lean](../CslibFrontier/Foundations/Data/BitString/Sign.lean) | CSLib | 164 | 0/3 | 103 | 18 | Bits as numbers: `0`/`1` values and `±1` signs (ready now) |

### Univariate and multivariate polynomials (5)

| Module | Target | LOC | Deps (F/M) | In | Thms | Summary & polish notes |
|---|---|---:|---:|---:|---:|---|
| [Data/MvPolynomial/Degrees.lean](../CslibFrontier/Foundations/Data/MvPolynomial/Degrees.lean) | Mathlib | 146 | 0/2 | 40 | 16 | Total-degree bounds without nontriviality assumptions, and the degree vector (ready now) |
| [Algebra/Polynomial/BivariateSwap.lean](../CslibFrontier/Foundations/Algebra/Polynomial/BivariateSwap.lean) | Mathlib | 129 | 0/2 | 18 | 9 | Coefficients, specialization, and Kronecker substitution for bivariate polynomials (specify target path) |
| [Algebra/Polynomial/RootCount.lean](../CslibFrontier/Foundations/Algebra/Polynomial/RootCount.lean) | Mathlib | 99 | 0/1 | 53 | 6 | Root-counting bounds for univariate polynomials (ready now) |
| [Data/Polynomial/LagrangeEval.lean](../CslibFrontier/Foundations/Data/Polynomial/LagrangeEval.lean) | Mathlib | 131 | 0/1 | 34 | 5 | The value of a polynomial at any point from its values at the nodes (ready now) |
| [Data/MvPolynomial/Shift.lean](../CslibFrontier/Foundations/Data/MvPolynomial/Shift.lean) | Mathlib | 265 | 0/4 | 15 | 15 | Shifting the variables of a multivariate polynomial (tag Mathlib path) |

### Boolean analysis, algebra, and geometry (8)

| Module | Target | LOC | Deps (F/M) | In | Thms | Summary & polish notes |
|---|---|---:|---:|---:|---:|---|
| [Algebra/BigOperators/Fin.lean](../CslibFrontier/Foundations/Algebra/BigOperators/Fin.lean) | Mathlib | 188 | 0/7 | 36 | 11 | Truncation, telescoping and summation by parts for finite sums (ready now) |
| [FieldTheory/Finite/Basic.lean](../CslibFrontier/Foundations/FieldTheory/Finite/Basic.lean) | Mathlib | 139 | 0/6 | 14 | 6 | Finite fields, groups with zero, and torus Laurent extraction (specify target path) |
| [Algebra/Negacyclic.lean](../CslibFrontier/Foundations/Algebra/Negacyclic.lean) | Mathlib | 696 | 0/10 | 13 | 59 | The negacyclic ring `R[X] / (X^n + 1)` on coefficient vectors (re-namespace from `Cslib`; tag Mathlib path) |
| [GroupTheory/Perm/Fixing.lean](../CslibFrontier/Foundations/GroupTheory/Perm/Fixing.lean) | Mathlib | 138 | 0/5 | 11 | 4 | Counting the permutations that fix a set (specify target path) |
| [GroupTheory/Perm/Fin.lean](../CslibFrontier/Foundations/GroupTheory/Perm/Fin.lean) | Mathlib | 68 | 0/1 | 21 | 4 | The single cycle of `finRotate` (specify target path) |
| [BooleanAnalysis/BooleanQuotient.lean](../CslibFrontier/Foundations/BooleanAnalysis/BooleanQuotient.lean) | Mathlib | 542 | 1/3 | 10 | 23 | The Boolean-cube quotient of multivariate polynomials (re-namespace from `Cslib.BitString`; 1 dep (`BooleanAnalysis.MultilinearExtension`)) |
| [BooleanAnalysis/Mobius.lean](../CslibFrontier/Foundations/BooleanAnalysis/Mobius.lean) | CSLib | 379 | 1/3 | 24 | 17 | Boolean Möbius reconstruction (1 dep (`BooleanAnalysis.LowDegree`)) |
| [Geometry/CAT0/Toolkit.lean](../CslibFrontier/Foundations/Geometry/CAT0/Toolkit.lean) | Mathlib | 437 | 1/2 | 13 | 19 | CAT(0) spaces: points on geodesics, barycenters, projections and flat rectangles (re-namespace from `Cslib.CAT0`; tag Mathlib path; 1 dep (`Geometry.CAT0.Basic`)) |

## Next-wave polish clusters

Beyond the 50 clean leaves above, three cohesive `Foundations/` families have high downstream
reuse and become zero-blocker Mathlib/CSLib batches after targeted in-place polish:

- **`Foundations/Data/BitString/` (`Basic`, `Flip`, `List`, `Threshold`, `Weight`, `Parity`,
  `PartialAssignment`):** core bit-string algebra imported by 30–234 modules each; ready for
  CSLib graduation once `BitString.Basic` lands upstream.
- **`Foundations/LinearAlgebra/Matrix/` (`Rank`, `Spectral`, `PosSemidefTrace`,
  `BlockDiagonalOrder`, `Kronecker`, `KroneckerRank`, `Farkas`, `Vertex`, `ExtendBlock`):**
  standardize the two `Cslib.ForMathlib.Matrix` files into `Matrix` and add explicit
  `Mathlib/LinearAlgebra/Matrix/...` marker paths.
- **`Foundations/Data/Finset/` and `Foundations/Data/Nat/` (`Expect`, `SumAveraging`,
  `Variance`, `SymmDiff`, `Power`, `Log`, `Clog`, `Bits`, `Choose`):** zero-dependency
  general-purpose Mathlib leaves already imported across 15–250 library modules.
