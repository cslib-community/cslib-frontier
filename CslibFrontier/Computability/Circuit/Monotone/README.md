# How much does sharing save in a monotone circuit?

A circuit can compute an intermediate value once and feed it to many gates. A formula
is a tree, so it must either repeat that computation or find a different way to compute
the function. How large can the **smallest** equivalent formula be?

For a budget of $s$ binary AND and OR gates, the worst-case answer is
**$2^{\Theta(s/\log s)}$ input leaves** for monotone formulas. Allowing arbitrary monotone
real gates of fan-in at most two preserves the order of the exponent. Lean proves the
lower bound. The matching upper bound follows from a pebbling theorem, as explained below.

## One function, three lower bounds

For every sufficiently large $n$, there is a monotone Boolean function on $n$ bits with
a monotone Boolean circuit of at most $4n$ gates. The following bounds hold for that
**same function**.

| Model | Resource | Lower bound |
| --- | --- | --- |
| Monotone Boolean or real formula | Input occurrences | $2^{\Omega(n/\log n)}$ |
| Monotone Boolean or real circuit, with no size restriction | Depth | $\Omega(n/\log n)$ |
| Monotone span program over any field | Rows | $2^{\Omega(n/\log n)}$ |

All gates have fan-in at most two. A real gate can apply any coordinatewise
nondecreasing function, with unrestricted precision. Only the answers on Boolean
inputs have to agree with the Boolean function. Taking minimum and maximum for AND
and OR gives the Boolean cases. Formula size counts each occurrence of an input
variable and gives constants zero cost.

The precise theorem is [`exists_linear_circuit_hard_real_formula`](RealGenerationPadding.lean).
For $n\ge 2^{70}$, put $b=\lfloor n/(2^{56}\lfloor\log_2 n\rfloor)\rfloor$.
The bounds are strictly greater than $2^b$ leaves, $b$ levels and $2^b$ rows,
respectively. This is an existence theorem. Lean chooses the graphs noncomputably,
and padding can leave some inputs unused. The [Boolean-only theorem](GenerationPadding.lean)
has better constants.

## What improves on earlier work?

Karchmer and Wigderson proved a superpolynomial monotone formula lower bound for
connectivity. Raz and McKenzie obtained an exponential separation using **generation**
(GEN), where rules can require two previously generated objects.
[Bonet, Esteban, Galesi and Johannsen, Theorem 3.14][begj] showed that even monotone
real formulas for GEN require size $2^{\Omega(m^\varepsilon)}$ for some $\varepsilon>0$,
where $m$ counts the objects in GEN.

The closest quantitative comparison is
[de Rezende, Meir, Nordström, Pitassi, Robere and Vinyals, FOCS 2020, Theorem 4][focs].
They gave an explicit family on $n$ **input bits** with polynomial-size monotone Boolean
circuits and a $2^{\Omega(n/\mathrm{polylog}\,n)}$ monotone Boolean formula lower bound.
Their footnote 2 also covers monotone span programs. They singled out constant-size
lifting as a way to reach $n/\log n$ in the exponent. The result here attains that
exponent with a linear circuit budget and extends the formula lower bound to real gates.

The circuit budget matters. [Pitassi and Robere, STOC 2017, Theorem 1][strong] obtained
$2^{\Omega(n)}$ monotone Boolean formula size for an explicit monotone function in NP.
Requiring a linear-size monotone circuit rules out such a bound.

## Why a logarithm is unavoidable

Here is the upper-bound argument, outside the Lean proof. For a nonconstant function,
trim an $s$-gate circuit to the ancestors of its output. If the output is a gate, at most
$2s$ input vertices feed the gates, so at most $3s$ vertices remain. In the
[monotone Karchmer–Wigderson game](KarchmerWigderson.lean),
Alice has $x$ with $f(x)=1$ and Bob has $y$ with $f(y)=0$. They seek an input
$i$ with $x_i=1$ and $y_i=0$.

Color a vertex red if it evaluates to 1 for Alice and 0 for Bob, and blue otherwise.
The output is red. By [Chan, Corollary 1.1 and Definition 3.2][chan], the players can
find a red vertex with all predecessors blue in $O(s/\log s)$ color queries. Each
query costs two bits, one gate value from each player. Monotonicity forces every red
internal gate to have a red predecessor, so the vertex they find must be an input.

Replace Alice's protocol nodes by OR gates, Bob's by AND gates and the leaves by the
reported input variables. This gives a monotone formula of depth $O(s/\log s)$ and at
most $2^{O(s/\log s)}$ leaves. Taking $n=\lfloor s/4\rfloor$ in the lower bound matches
this up to constants in the exponent. The same upper bound on rows follows for
nonconstant functions by [compiling the formula into a span program](../SpanProgram/RankLowerBound.lean).

## How the lower bound works

**Keep the circuit small.** Start with a DAG on $m$ vertices of indegree at most two
and a designated target $t$. Give each vertex 256 copies. For a vertex $v$ with parents $u,w$,
each rule $(u,i),(w,j)\to(v,k)$ has its own enable bit. A source needs no parents.
Accept if a generated target copy has its exit bit set. The [generation circuit](Generation.lean)
computes availability once per copy in topological order. There are at most $256^3$
rules per vertex, so the input length is $\Theta(m)$ and the circuit size is $O(m)$.
Letting the number of copies grow with $m$ would cost extra input bits per vertex.

**Hide a pebbling contradiction in the game.** Alice chooses one copy of each vertex
and enables the rules and exit for those copies. Bob marks an arbitrary subset of
copies at each vertex. He disables precisely the rules taking marked parents to an
unmarked copy, and permits exits only from unmarked copies. Alice can exit. Bob can
generate only marked copies, so he cannot exit.

Let $z_v$ say whether Bob marked Alice's chosen copy at $v$. A Karchmer–Wigderson
answer now gives a violated implication $\bigwedge_{u\to v}z_u\Rightarrow z_v$ or
a violation of $\neg z_t$ at the target $t$. Each $z_v$ is a lookup into Bob's table
at Alice's address. This is the lifted pebbling search problem.

**Preserve the degree bound with a fixed table.** In reversible pebbling, one may place
or remove a pebble at a vertex only while all its parents carry pebbles. On the
[Paul–Tarjan–Celoni graphs](../../Pebbling/ReversiblePTC.lean), reaching the target
requires $d=\Omega(m/\log m)$ pebbles. This gives a [degree gap](../../Pebbling/DegreeGap.lean).
There is a polynomial of degree $m$ that agrees, on the inputs falsifying any one
clause, with a polynomial of degree at most $m-d$ that can depend on the clause.

The constant-rank case of
[Pitassi and Robere, STOC 2018, Theorem 3.4][pr] assumes a linear gap. For a search
problem of finding a false clause in an $m$-variable CNF of Nullstellensatz degree $d$,
[de Rezende et al., Theorem 1][focs] require gadget rank at least $cm/d$ for a constant
$c$. At $d=\Theta(m/\log m)$ this grows like $\log m$. The
[rank argument here](../../Communication/Lifting/RankGap.lean) uses a fixed 16-entry
lookup. In a tensor basis indexed by tree levels, the full-degree term gives a large
diagonal block. The lower-degree polynomials give matrices supported on higher levels
with fewer rows or columns. The resulting rank ratio forces $2^{\Omega(d)}$ leaves
in a bit protocol and $2^{\Omega(d)}$ rows in a [span program](GenerationSpan.lean).

**Allow real comparisons.** A [balanced search](RealFormula.lean) in a formula with
$L$ input leaves solves the game in $O(\log L)$ comparisons of private real values.
Each clause violation fixes a set of bits and leaves the rest free. For such answers,
the [simulation](../../Communication/Lifting/SubcubeSimulation.lean) turns a protocol
using $r$ comparisons on 256-entry tables into one using at most $775r$ bits on
16-entry tables. The bit lower bound therefore gives $\log L=\Omega(d)$.

## Related results in Lean

For general finite search relations, [repetition](../../Communication/Lifting/RealDegree.lean)
removes the simulation's additive overhead in the degree bound. A depth-$r$ real
protocol on the 256-entry lift yields one polynomial per answer over any field.
They sum to one, vanish wherever their answer is invalid, and have degree at most
$3072r$. For [clause search](../../../Logics/Propositional/CNF/IndexLifting.lean)
this bounds Boolean-cube Nullstellensatz degree.

The [proof-complexity application](../../Pebbling/PTCProofDepth.lean) gives CNFs on
$N$ variables of width at most 27 with linear-length Resolution refutations. On the
same formulas, Stabbing Planes and binary semantic Cutting Planes require depth
$\Omega(N/\log N)$. Finding a false clause takes that many real comparisons under
the address/table partition. The point is the coexistence of short proofs and large
depth. [Fleming et al., Theorem 1.6][fg] already proved linear semantic Cutting
Planes depth for Tseitin formulas.

The [weighted Möbius rectangle lemma](../../Communication/Lifting/WeightedRectangle.lean)
is a separate analytic result for balanced tables with $k\ge 4$ address bits. It
bounds the weighted sum of absolute multilinear coefficients of a rectangle's
conditional density given the lookup bits, with a row-density exponent strictly
greater than $1/2$.

The separation and lifting arguments are from Sam McGuire's working manuscript
*Optimal monotone formula lower bounds for linear-size monotone circuits*.

[begj]: https://www.cs.upc.edu/~bonet/revistas/siam4.pdf
[focs]: https://jakobnordstrom.se/docs/publications/LiftingWithSimpleGadgets_FOCS.pdf
[strong]: https://www.cs.toronto.edu/~toni/Papers/rp-stoc17.pdf
[chan]: https://eccc.weizmann.ac.il/report/2013/042/download/
[pr]: https://www.cs.toronto.edu/~toni/Papers/pr-stoc18.pdf
[fg]: https://www.cs.mun.ca/~nfleming/papers/StabbingPlanes2.pdf
