# Quantum discovery of tensor crosses for exact #SAT counts

Samuel Schlesinger, with OpenAI Codex assistance. Research proposal, 6 December 2026.

## Result and status

This development proposes a quantum algorithm for exact integer tensor contraction,
and hence #SAT, parameterized by the rank of a partially contracted boundary matrix.
It discovers the required rows and columns using quantum search, rather than taking
an exact low-rank decomposition as input. The quantum queries test integer bordered
minors, so no numerical condition-number promise is needed.

For an integer matrix with dimensions `M × N`, actual rational rank `r`, and clean
coherent entry access, the algorithm uses

\[
 O\!\left((r+1)^2(\sqrt{MN}+1)
       \log\frac{r+2}{\delta}\right)
\]

entry-oracle invocations, plus `r` exact row contractions and `r` exact column
contractions. It returns the exact integer total with probability at least
`1 - δ`, for `0 < δ < 1`. With entry access alone, the marginals cost at most
`r(M+N)` additional entry queries. The stated failure probability concerns ideal
quantum operations, with exact predicate arithmetic.

The implementation includes a statevector reference simulator, the complete
adaptive classical controller, an exact CNF tensor-contraction backend, and Lean
proofs of the algebraic reconstruction and one-stage quantum pivot detection.
The complete adaptive probability and resource analysis below is a mathematical
argument, **not an end-to-end Lean-certified quantum running-time theorem**.
The simulator does not execute on quantum hardware.

The proposed contribution is the exact tensor-counting synthesis, including its
rank/sparse-residual tradeoff. Cross interpolation, Schur complements, and quantum
search are established techniques. Targeted literature searches found adjacent
quantum CUR and tensor-interpolation work but did not establish priority for this
particular algorithm. Novelty remains a research question. There is no claimed new
worst-case exponent for unrestricted #SAT.

## 1. The tensor interface

Partition the declared variables of a CNF formula `F` into disjoint sets `X`, `Y`,
and `Z`. Define the integer matrix

\[
 A(x,y)=\sum_{z\in\{0,1\}^{Z}}[F(x,y,z)],\qquad
 M=2^{|X|},\quad N=2^{|Y|}.
\]

Then `#F = Σ_x Σ_y A(x,y)`. An entry fixes both boundary assignments and contracts
the internal variables. A row marginal fixes `x` and contracts `Y ∪ Z`; a column
marginal fixes `y` and contracts `X ∪ Z`. An unmentioned declared variable still
contributes its factor of two. Entry values may be large even when matrix rank is
small; the algorithm does not enumerate satisfying assignments.

The existing `OpenBitNetwork` interface expresses this construction for arbitrary
finite bit networks. `boundaryMatrix` uses the existing contraction, and
`contraction_cap_eq_sum_boundaryMatrix` proves that summing this matrix equals
capping every exterior leg with the all-one tensor. The existing
`OpenBitNetwork.contraction_coarsen` permits exact contraction inside vertex groups
without changing the exterior tensor. This gives a place to use improved tensor
contraction before quantum pivot discovery.

The repository's `EntryContraction.fastCore` and
`CountingSimulation.entryContractionAlgorithm` are potential exact evaluation
backends. The new interface does not assume that their classical implementation
is already a coherent quantum circuit. The Python reference backend instead uses
ordinary exact variable elimination on clause-indicator tensors; it is a small,
independently testable backend, not an implementation of the recent asymptotic
contraction theorem.

The partition and any tensor preprocessing are inputs to the resource analysis.
This algorithm does not find an optimal partition or prove that an arbitrary
formula has low boundary rank.

## 2. Exact cross interpolation and a division-free pivot test

Maintain ordered lists `I` and `J` of `t` row and column indices such that

\[
 C=A[I,J],\qquad \det C\ne0.
\]

Start with the empty lists; the empty determinant is one. Their cross interpolant is

\[
 \widehat A=A[:,J]C^{-1}A[I,:].
\]

It agrees with `A` on every selected row and column. For a proposed pivot `(i,j)`,
use the integer predicate

\[
 E_t(i,j)=\det(C)A_{ij}
          -A[i,J]\operatorname{adj}(C)A[I,j]\ne0.
\]

This expression is exactly the determinant of the bordered `(t+1) × (t+1)`
minor. Since the old determinant is nonzero, it also equals
`det(C) (A_ij - Â_ij)`. Consequently:

1. Every verified nonzero residual adds a new row and a new column.
2. The enlarged core is nonsingular.
3. A nonzero residual implies `t < rank(A)`.
4. If no residual remains, `Â = A`.
5. At `t = rank(A)`, no residual can remain.

These facts use ordinary rank over the rationals. They are not statements about
Boolean rank, nonnegative rank, approximate rank, or rank over a finite field.

The final total is obtained from just the selected marginals:

\[
 u_a=\sum_i A_{i,J_a},\quad
 v_b=\sum_j A_{I_b,j},\qquad
 \sum_{i,j}A_{ij}=u^{\mathsf T}C^{-1}v
 =\frac{u^{\mathsf T}\operatorname{adj}(C)v}{\det C}.
\]

The division is exact on the successful-search event. A nonintegral result detects
some premature stops and is reported by the simulator. An incorrect integral
result can still arise on the failure event; integrality is not a correctness
certificate.

## 3. The adaptive quantum algorithm

At stage `t`, construct a clean phase oracle for `E_t(i,j) != 0` on all `D = MN`
boundary pairs. Run random-iteration Grover search, check every sampled candidate
using exact arithmetic, and append the first verified pivot. If all trials fail,
stop and contract the selected marginals.

The implementation uses the fixed-budget primitive already available as
`Quantum.randomGrover_search`. For a nonempty marked set, choosing the iteration
count uniformly below `floor(sqrt(D)) + 1` gives success probability at least
`1/4`, independent of the unknown number of marked entries. Repeating independently
`L_t` times makes false-negative probability at most `(3/4)^L_t`. A final exact
check ensures that there are no false positives.

Allocate

\[
 \delta_t=\frac{\delta}{2(t+1)(t+2)},\qquad
 L_t=\left\lceil\frac{\log\delta_t}{\log(3/4)}\right\rceil.
\]

The sum of stage budgets is `δ/2`, reserving the other half for the optional
correction phase. Conditional on every earlier history, the current core is
nonsingular because all accepted pivots are verified. Therefore the same search
guarantee applies at each adaptive stage. The union bound shows that an incorrect
termination occurs with probability at most `δ/2`.

Every run has at most `r` accepted pivots, even on failure histories. There are at
most `r+1` searches, including the final search for a residual that does not exist.
This explains both the `r+1` in the bound and the nonzero work for a zero matrix.
The algorithm never asks for the rank as input.

Pseudocode:

```text
I, J, C := empty; det(C) := 1
for t = 0, 1, ...:
    classically compute det(C) and adj(C)
    search quantumly for E_t(i,j) != 0, with false-negative budget δ_t
    if a verified pivot is found:
        append its row and column; enlarge C using 2t+1 entry evaluations
    else:
        compute selected column totals u and selected row totals v by contraction
        return (u^T adj(C) v) / det(C)
```

This is an exact-output, bounded-error algorithm. Failure to find a pivot is
probabilistic evidence, not a deterministic proof that every residual is zero.

## 4. Resource accounting

### Entry queries

With the small core stored classically, evaluating `E_t(i,j)` needs `2t+1` matrix
entries: the target, the selected entries in its row, and the selected entries
in its column. A clean phase query computes these values, computes the predicate,
applies a phase, and uncomputes the arithmetic and entry registers. It therefore
uses at most `2(2t+1)` entry-oracle calls, plus arithmetic. Verification of a
measured candidate needs `2t+1` entry calls. Extending a core also needs `2t+1`
entry calls, since the old core is retained.

Summing over stages gives

\[
 \begin{aligned}
 Q_{\rm entries}
 &\le \sum_{t=0}^{r}(2t+1)
       (2\lfloor\sqrt D\rfloor+1)L_t+r^2\\
 &=O\!\left((r+1)^2(\sqrt D+1)
             \log\frac{r+2}{\delta}\right).
 \end{aligned}
\]

There are additionally `2r` marginal contractions. If implemented by summing
entries, they contribute `r(M+N)` value queries. If implemented by tensor
contraction, charge their actual contraction costs instead.

No complete rows or columns are loaded into QRAM. The selected indices and small
core are classical control data. A coherent entry evaluator recomputes the
needed cross entries from the current row and column registers.

### Bit arithmetic, gates, and space

The following bounds assume `M,N ≥ 1`; an empty matrix returns zero immediately.
Suppose entries have magnitude below `2^b`. The determinant expansion bounds the
absolute value of a `t × t` core determinant by `t! 2^(bt)`. The core determinants,
cofactors, and bordered-minor computations therefore require
`O((t+1)(b+log(t+2)))` bits. Exact rational elimination can compute the small
adjugate classically; a fraction-free implementation is another option.

Let `d = ceil(log2(D+1))` and `B = b+d+1`. A row marginal needs up to
`b+ceil(log2(N))+1` signed bits, a column marginal needs up to
`b+ceil(log2(M))+1`, and the final total needs up to `B` bits. Intermediate
products with the adjugate also include its `O((t+1)(b+log(t+2)))`-bit growth.

Let `C_entry` be the gate cost of a **clean reversible** entry evaluation, and
let `A(t,b)` bound reversible residual arithmetic. A conservative polynomial bound
can use schoolbook integer arithmetic. Separately, let `G(D,t,δ)` cover index
manipulation, loading the selected classical indices, uniform-state preparation,
reflection, random-iteration control, and measurement/control overhead per search
step or trial. This cost depends on the register size and cannot be absorbed in
arithmetic depending only on `t` and `b`. The total hybrid gate/bit-operation cost
is of the form

\[
 P+\sum_{t=0}^{r} O\!\left((\sqrt D+1)L_t\right)
       \left((t+1)C_{\rm entry}+A(t,b)+G(D,t,\delta)\right)
   +r(C_{\rm row}+C_{\rm column})+\operatorname{poly}(r,B,d).
\]

Here `P` includes representation and partition preprocessing. The final polynomial
covers all small-core updates, selected-index storage, marginal products, and
exact output division, with the larger bit widths just described. Arithmetic and
reflection overhead are paid on every Grover iteration. Temporary registers must
be uncomputed. The bit-boundary domain has power-of-two size, so its uniform state
uses Hadamard gates; a general matrix or dyadic subinterval must also charge its
chosen state-preparation implementation or use padded domains. Compilation into a
finite gate set introduces an additional approximation budget, which the ideal
query analysis does not include. Oracle count alone does not certify this gate
bound for a particular implementation.

A classical `T`-time, `S`-space tensor evaluator does not automatically yield
both linear reversible overhead and polynomial quantum workspace. Bennett's
time/space tradeoff gives, for each fixed positive `ε`, a reversible simulation
with `O(T^(1+ε))` time and `O(S log T)` space. This preserves the subexponential
form of the recent contraction bounds when their hypotheses apply, with changed
constants. It still requires an implementation/proof of that compiler for the
specific evaluator; this PR does not provide one.

### Relation to the recent contraction results

The OpenAI manuscript's Boolean tensor-contraction interface admits succinct
entries and provides a subexponential exact classical backend under stated wire,
degree, coefficient-ring, and entry-cost hypotheses. Pinning and capping expose
the entries and marginals needed here. The new quantum stage addresses discovery
of a semantic cross representation of the surviving boundary tensor.

The manuscript's coefficient ring is `(Z/2^P Z)[V]/(V^ell)`, not the integers.
For a CNF on `n` declared variables, every pinned count and marginal lies between
zero and `2^n`, so a modulus `2^P` with `P > n` allows unique nonnegative integer
recovery, provided the chosen backend's hypotheses admit that precision. Compute
the signed bordered minor from these recovered integers. Testing a minor only
modulo `2^P` is insufficient: a nonzero integer minor may vanish modulo that
modulus. A concrete integration must justify the precision, integer recovery,
pinning/capping hypotheses, and reversible implementation together.

Always compare the derived quantum bound with directly contracting the entire
network, and with classical sliced contraction. A large exposed boundary can make
the quantum method slower than direct classical contraction. Taking the better
algorithm, or scheduling a resource-limited portfolio, is a further algorithmic
choice; the simulator exposes direct contraction as `oracle.contract()` but does
not implement a certified cost-based portfolio scheduler.

In particular, the bound does not halve the exponent of the recent general #SAT
algorithm. Nor does low rank follow merely from small network size. With no
internal variables and a balanced split, the bound is approximately
`(r+1)^2 2^(n/2)` entry queries plus marginal work, so it is useful only in
appropriate rank and oracle-cost regimes.

## 5. A rank/sparse-residual tradeoff

It can be preferable to stop cross discovery after a chosen `k` pivots. Let

\[
 H=\{(i,j):E_k(i,j)\ne0\},\qquad K=|H|.
\]

Enumerate this support with quantum search and return

\[
 \sum A_{ij}=
 \frac{u^{\mathsf T}\operatorname{adj}(C)v+
       \sum_{(i,j)\in H}E_k(i,j)}{\det C}.
\]

The implementation enumerates support with a dyadic tree of intervals. At each
node it searches for a marked index, splits the interval only when a verified
witness is found, and records marked singleton leaves. For `D = 2^d`, the number
of tested nodes at depth `l ≥ 1` is at most `min(2^l, 2K)`. Each test uses
`O(sqrt(D/2^l))` search queries before error amplification. Splitting the geometric
sum at `l ≈ log2(K+1)` gives

\[
 \sum_l \min(2^l,2K)\sqrt{D/2^l}
   =O(\sqrt{D(K+1)}).
\]

The zero-support case consists of the root test. For general domain sizes, padding
to the next power of two changes the bound only by a constant; the implementation
also directly supports unequal last splits. Allocate the correction-phase budget
`δ/2` among visited tests using `δ/(2j(j+1))`, `j=1,2,...`. There are at most
`2D-1` tested nodes, so amplification adds only logarithmic factors. This yields
the entry-query tradeoff

\[
 \widetilde O\!\left((k+1)^2\sqrt D+
                 (k+1)\sqrt{D(K+1)}\right)
\]

plus `2k` marginal contractions. The separately charged exact residual-value
reads cost `O((k+1)K)`, which the displayed bound absorbs because `K ≤ D`.
There is no coherent lookup in an ever-growing excluded-item list.

`K` is the support of the residual of the **actual selected cross**. It is not the
minimum distance to an arbitrary rank-`k` matrix, and no matrix-rigidity claim is
made. A poor pivot cross can spread sparse errors. Optimal quantum marked-item
enumeration is prior art; this dyadic variant is a transparent composition of
the already formalized fixed-budget search primitive.

## 6. What Lean checks

| Component | Scope |
|---|---|
| `Matrix.crossResidualNumerator_eq` | Bordered determinant equals the exact scaled discrepancy |
| `Matrix.crossInterpolation_rows`, `crossInterpolation_cols` | Exact agreement on selected rows and columns |
| `Matrix.rank_lt_of_ne_crossInterpolation` | A discrepancy certifies strictly greater matrix rank |
| `Matrix.crossInterpolation_eq_of_rank_le` | A nonsingular core reaching the rank reconstructs the matrix |
| `Matrix.sum_crossInterpolation` | Reconstruct the total using contracted marginals |
| `OpenBitNetwork.contraction_cap_eq_sum_boundaryMatrix` | The total is the contraction of the actual capped network |
| `OpenBitNetwork.cross_reconstruct_or_search` | Exact reconstruction, or an actual Grover stage detecting a discrepancy with probability at least `1/4` in `floor(sqrt(D))` residual phase queries |

The tests use a nonsymmetric rectangular weighted matrix, an isolated residual,
empty and singular cores, and an actual one-vertex NAND tensor. They do not only
restate signatures. The general theorem allows empty row or column variable sets;
each has one boundary assignment.

The adaptive loop, its union bound, the dyadic enumeration analysis, the coherent
entry compiler, and the full bit/gate implementation are not yet certified in
Lean. The original PR retains these as explicit remaining objectives. The Python
implementation is tested independently against direct Boolean enumeration and
ordinary tensor contraction; it is not a trusted extraction of the Lean code.

## 7. Running the reference implementation

```bash
python3 scripts/quantum_tensor_cross.py --seed 7 --rows 1,2 --columns 3,4
python3 scripts/quantum_tensor_cross.py formula.cnf --rows 1,2 --columns 3,4
python3 scripts/quantum_tensor_cross.py formula.cnf --pivot-budget 1
python3 -B -m unittest discover -s scripts -p test_quantum_tensor_cross.py -v
```

The default six-variable example has count `16`; the displayed `4 × 4` boundary
matrix has rank two, with two internal variables contracted per entry. The JSON
reports logical phase queries, an entry-query upper bound, marginal contractions,
and host simulation work separately. It does not present host timings or counts
as evidence of a quantum speedup. The statevector backend has a size limit because
classical simulation materializes all basis amplitudes. Error budgets that underflow
the simulator's floating-point allocation are rejected with an explicit error;
this implementation limit is separate from the ideal probability analysis.

`--backend exhaustive` uses deterministic pivot search to check the controller.
`--pivot-budget k` switches to dyadic residual enumeration after `k` accepted pivots;
without it, the algorithm continues until it finds no further pivot. Row and
column variable numbers in the CLI are one-based DIMACS indices; omitted variables
remain inside the tensor contraction. The default split exposes all declared
variables. An empty `--rows ''` or `--columns ''` is permitted.

Regression tests include 128 signed integer matrices, 72 seeded CNFs with internal
variables, dense and single-solution formulas, unused declared variables, repeated
and tautological literals, empty clauses, all marked masks through size eight,
Grover rotation probabilities, and dyadic enumeration on non-power-of-two domains.
A deliberately broken search backend demonstrates that an incorrect integral
answer is possible on a false-negative event; there is no hidden exhaustive
verification that would erase the stated probability model.

## 8. Prior art and boundaries of the proposal

- **Classical matrix/tensor cross interpolation:** Núñez Fernández et al.,
  *Learning Feynman Diagrams with Tensor Trains*, PRX 12, 041018 (2022),
  [§III.A, equation (6), properties (P1) and (P2)](https://journals.aps.org/prx/pdf/10.1103/PhysRevX.12.041018).
  The interpolation and exact-rank identities are standard.
- **Quantum search:** Boyer, Brassard, Høyer, and Tapp,
  [*Tight Bounds on Quantum Searching*](https://arxiv.org/abs/quant-ph/9605034),
  especially the random-iteration analysis in §§3–4. The repository's
  `UnknownSearch.lean` documents its fixed-budget realization and source mapping.
- **Quantum CUR:** Prakash's 2014 dissertation,
  [*Quantum Algorithms for Linear Algebra and Machine Learning*](https://escholarship.org/uc/item/5v9535q4),
  chapters 2–4, gives approximate CX/CUR algorithms with augmented QRAM and
  spectral/precision parameters. Its relative-error CUR guarantee is itself exact
  when the target rank equals the matrix rank. Exactness alone therefore does not
  distinguish this proposal. The proposed differences are clean entry access,
  adaptive rank discovery without a spectral promise, and contraction of the
  implicit total through marginal tensors. This is not the first quantum CUR
  algorithm.
- **Quantum rank:** Belovs,
  [*Span-program-based quantum algorithm for the rank problem*](https://arxiv.org/abs/1103.0842),
  gives a rank-threshold algorithm with an inverse-singular-value promise. The
  integer bordered-minor predicate here does not use that promise.
- **Rare pivots and tensor interpolation:** Stoudenmire and Waintal,
  [*Opening the Black Box inside Grover's Algorithm*](https://doi.org/10.1103/PhysRevX.14.041029),
  PRX 14, 041029 (2024), §VI.C, discuss why interpolation in the computational basis
  can miss exponentially rare solution entries. Their procedure uses classical
  circuit simulation. Global quantum residual search is a proposed way to address
  the rare-pivot obstruction with a coherent entry oracle.
- **Sparse quantum enumeration:** van Apeldoorn, Gribling, and Nieuwboer,
  [*Basic quantum subroutines: finding multiple marked elements and summing numbers*](https://quantum-journal.org/papers/q-2024-03-14-1284/),
  Quantum 8, 1284 (2024), establish optimal marked-item query bounds with controlled
  gate overhead. Sparse enumeration itself is not a novelty claim here.
- **Exact counting limitation:** Brassard, Høyer, Mosca, and Tapp,
  [*Quantum Amplitude Amplification and Estimation*](https://arxiv.org/html/quant-ph/0005055v1),
  Theorem 17, gives output-sensitive exact counting with bounded error. Its
  worst-case query cost is linear in the number of truth-table entries. The
  present low-rank structure is an additional restriction, not a way around that
  general lower-bound phenomenon.
- **Recent tensor backend:** OpenAI's
  [Boolean tensor-contraction interface](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex)
  and the repository's `EntryContraction` development. Its coefficient-ring and
  resource hypotheses must be checked for any chosen backend. Manuscript bounds
  and separately formalized bounds should not be silently identified.
- **Reversibility:** Bennett,
  [*Time/Space Trade-Offs for Reversible Computation*](https://doi.org/10.1137/0218053)
  (1989), supplies the standard simulation tradeoff; it is not a completed
  quantum compiler in this PR.

The key research question is whether useful CNF families or tensor transformations
give low boundary rank, or small residual support after a discoverable cross,
while preserving cheap coherent entry evaluation and cheap marginal contraction.
This PR supplies the algorithm and checked algebra needed to investigate that
question without assuming a decomposition or silently replacing exact counting
by approximate amplitude estimation.
