<a id="cole1988"></a>
## cole1988

Richard Cole.
"Parallel Merge Sort."
*SIAM Journal on Computing* 17(4), 770–785, 1988 (bibliography key `Cole1988`).
DOI: [10.1137/0217049](https://doi.org/10.1137/0217049).
[Ranks.lean](../../CslibFrontier/Algorithms/Lean/Sort/Cole/Ranks.lean) formalizes zero-based strict ranks and right-aligned regular samples as in §2, proving the interval density bound `new ≤ 2 * old + 4` when merging disjoint streams and sampling every fourth entry.
[Cole.lean](../../CslibFrontier/Algorithms/PRAM/Sort/Cole.lean) implements a non-uniform CREW PRAM merge sort adapting §2 with three-stage level advances, rank-search windows of up to six entries in each direction, and separate barriers for the two rank columns.
`Layout.program_spec` sorts `N = 2 ^ H` distinct `w`-bit unsigned word keys (`M ≤ 2 ^ w`) on `P ≥ 7 * bankSize H = 14 * N` processors in `O(log N + 1)` steps, `O(N (log N + 1))` active word work, and `M + O(N)` live words, rather than `n` processors on arbitrary comparison-model keys.
Static job lists and lane programs are supplied per `(H, M, P)` and excluded from the execution bound, and key comparisons are not counted separately from word instructions.
The journal text was not inspected directly in this note; exact theorem numbering and pagination within §2 remain unverified.

<a id="liutarjan2022"></a>
## liutarjan2022

S. Cliff Liu and Robert E. Tarjan.
"Simple Concurrent Connected Components Algorithms."
*ACM Transactions on Parallel Computing* 9(2), 2022 (bibliography key `LiuTarjan2022`; algorithm and theorem numbering follows [arXiv:1812.06177v5](https://arxiv.org/abs/1812.06177v5)).
DOI: [10.1145/3543546](https://doi.org/10.1145/3543546).
[LiuTarjan.lean](../../CslibFrontier/Algorithms/Lean/LiuTarjan.lean) formalizes the hook-and-flatten rounds of Algorithm S (§3) on finite parent maps and proves the `2 * ⌈log₂ n⌉` and largest-component-diameter round bounds (`round_iterate_ker` and `round_iterate_ker_of_diameter`), adapting the root-count and distance arguments from the proof of Theorem 6 (§4.1).
[LiuTarjanProgram.lean](../../CslibFrontier/Algorithms/PRAM/ComponentLabeling/LiuTarjanProgram.lean) implements Algorithm S on a synchronous shared-memory PRAM parameterized by a `MinimumScatter.Backend`, with `Workspace.crcwBackend` instantiating minimum-combining CRCW (`.minCrcw`) on `2 * n + e` processors and zero extra scratch words.
Unlike the paper's per-shortcut change test, each round executes a fixed `Nat.clog 2 n` simultaneous pointer-jumping shortcuts, and the outer loop runs an explicit crossing-edge reduction over all `e` edge slots initially and after each round (charging the initial test even at diameter zero and adding an `O(log(n + e))` factor per round).
The program also accepts an arbitrary incoming parent map `old` and edge-enable flags, and charges execution of supplied non-uniform lane code while excluding code generation and instruction storage.
The preprint and journal texts were not independently re-audited in this note; exact page locators remain unverified.
