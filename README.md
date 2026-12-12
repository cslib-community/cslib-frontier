# cslib-frontier

[![CI powered by Namespace](https://namespace.so/oss/badge.svg)](https://namespace.so/github-actions/?utm_source=oss&utm_campaign=cslib)

## Three main theorems on real communication, monotone formulas and proof depth

### 1. Lifting deterministic communication lower bounds to real communication

**Any deterministic communication lower bound for a search problem lifted with
8-entry balanced Index transfers, up to a constant factor, to real communication
with 16-entry balanced Index.** The outer relation stays the same. The transfer
uses the full deterministic lower bound, even when no polynomial degree argument
is known for it.

**General theorem in the manuscript.** For every promise search relation
$R\subseteq\{0,1\}^m\times\mathcal A$ with finitely many answers,

$$
\boxed{D_{\mathbb R}\bigl(R\circ\mathrm{BInd}_{16}^{m}\bigr)
\ \ge\ \Omega\!\left(D^{\mathrm{cc}}\bigl(R\circ\mathrm{BInd}_{8}^{m}\bigr)\right).}
$$

Here $\mathrm{BInd}_q(a,Y)=Y_a$ for $a\in[q]$ and $Y\in\{0,1\}^q$ of weight $q/2$.
Alice holds the $m$ addresses, Bob the $m$ tables. They must output a valid answer
for the string of lookup bits. $D^{\mathrm{cc}}$ counts deterministic bits and
$D_{\mathbb R}$ counts adaptive comparisons of arbitrary private real values.
The implied constant is independent of $m$ and $R$.

**Protocol simulation proved in Lean.** Write $\mathrm{Ind}_q$ for Index with
unrestricted tables. For every unsatisfiable CNF $F$ on $m$ variables, let
$\mathrm{Search}(F)$ ask for a falsified clause. For $R=\mathrm{Search}(F)$,
and more generally whenever each answer is valid on a subcube or nowhere,

$$
D_{\mathbb R}\bigl(R\circ\mathrm{Ind}_{256}^{m}\bigr)
\ \ge\ \frac{1}{775}\,D^{\mathrm{cc}}\bigl(R\circ\mathrm{Ind}_{16}^{m}\bigr).
$$

The proof runs in the reverse direction. A protocol using $r$ real comparisons
on the larger tables yields a deterministic protocol using at most $775r$ bits
on the smaller tables, independently of clause width. For arbitrary promise
relations the Lean simulation gives

$$
D^{\mathrm{cc}}\bigl(R\circ\mathrm{Ind}_{16}^{m}\bigr)
\ \le\ 768\,D_{\mathbb R}\bigl(R\circ\mathrm{Ind}_{256}^{m}\bigr)
+\lceil\log_2(4m+1)\rceil.
$$

The general balanced-table simulation above remains outside the formalization.

**All-field degree bound proved in Lean.** For every such promise relation and
every field $\mathbb F$, repetition removes the additive term in the degree bound,

$$
D_{\mathbb R}\bigl(R\circ\mathrm{Ind}_{256}^{m}\bigr)
\ \ge\ \frac{d_{\mathbb F}(R)}{3072}.
$$

Here $d_{\mathbb F}(R)$ is the minimum of $\max_j\deg p_j$ over multilinear
polynomials satisfying $\sum_j p_j(z)=1$ and $p_j(z)=0$ whenever $j$ is invalid
at $z$. All answers are allowed off the promise.
For clause search this bounds Boolean-cube Nullstellensatz degree.
[The linear dependence on degree is sharp](CslibFrontier/Computability/Circuit/Monotone/README.md#constant-size-lifting-to-real-communication).

### 2. Optimal monotone formula lower bounds for linear-size circuits

For every integer $n\ge 2^{70}$, put $b=\lfloor n/(2^{56}\lfloor\log_2 n\rfloor)\rfloor$.
There exists a monotone Boolean function on $n$ bits with a binary monotone Boolean
circuit of **at most $4n$ gates**. For this same function, every monotone real
formula has **more than $2^b$ input leaves**, every monotone real circuit has
depth greater than $b$, and every monotone span program over any field has more
than $2^b$ rows. Real gates may be arbitrary coordinatewise nondecreasing
functions of arity at most two. Correctness is required on all Boolean inputs.
[The optimal formula size is $2^{\Theta(n/\log n)}$ in the worst case](CslibFrontier/Computability/Circuit/Monotone/README.md#optimal-monotone-formula-size).

### 3. Optimal Stabbing Planes depth with linear-length Resolution

For every integer $k\ge32$, let $m$ be the vertex count of the Paul–Tarjan–Celoni
graph at parameter $k$ and put $N=264m$. The lifted pebbling CNF is unsatisfiable,
has width at most 27 and at most $(m+1)2^{24}$ clauses, and admits a Resolution
refutation of at most $(m+1)2^{793}$ lines. On this same CNF,

$$
N\le 2^{37}\lfloor\log_2 N\rfloor\,h
$$

for the depth $h$ of **every** Stabbing Planes refutation, every binary semantic
Cutting Planes refutation with arbitrary integer coefficients, and every real
protocol finding a false clause with Alice holding the addresses and Bob the tables.
[Stabbing Planes depth and real search cost are optimal at $\Theta(N/\log N)$](CslibFrontier/Computability/Circuit/Monotone/README.md#optimal-proof-depth-with-short-resolution-refutations).

Lean proves the finite circuit and proof bounds above. The linked explanations give the matching upper bounds separately.

## About cslib-frontier

We’re building a library of computer science results, from algorithms to cryptography. We write
proofs in Lean, a language that lets a computer check each step. Our work builds on
[CSLib](https://github.com/leanprover/cslib).

## Explore a proof

An employee table has four rows and a department table has three. How can joining them on
department ID give six? Follow the matches by hand, then see how Lean checks the counting rule.
[Read the SQL walkthrough](https://www.cslib.io/cslib-frontier/guide/SQL-Query-Semantics/)
or [browse the guide](https://www.cslib.io/cslib-frontier/guide/). From the
[project site](https://www.cslib.io/cslib-frontier/) you can also explore the
[complexity-class inclusion table](https://www.cslib.io/cslib-frontier/class-inclusions/), the
[codebase and results views](https://www.cslib.io/cslib-frontier/viz/), and
[API declaration search](https://www.cslib.io/cslib-frontier/search.html).

## Get involved

**Share an idea.** What result do you wish you could look up here? Describe it in your own
words. A textbook page, a paper, or a small example can help someone else write the Lean proof.
[Suggest an idea](https://github.com/cslib-community/cslib-frontier/issues/new?body=I%27d+like+to+see+...%0A%0AA+source+or+example+is+...).

**Bring an AI coding agent.** Pick an open issue that interests you. Try asking your agent,
“What’s already proved here? Show me a small example we could add.” Compare its statement
with the source, check it in Lean, and say how the agent helped when you share it for review.
[Browse open issues](https://github.com/cslib-community/cslib-frontier/issues) ·
[Contributing with AI](CONTRIBUTING.md#ai-assistance-and-review).

For setup instructions and the library index, see the [manual](manual/README.md).
