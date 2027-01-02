/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import CslibFrontier.Computability.Complexity.ProofSystem
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution
import CslibFrontier.Logics.Propositional.CuttingPlanes.Separation
import CslibFrontier.Logics.Propositional.Frege.Pigeonhole
import CslibFrontier.Logics.Propositional.Resolution.CDCLSimulation
import CslibFrontier.Logics.Propositional.Resolution.ExactWidth
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrincipleWidth
import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
import CslibFrontier.Logics.Propositional.Resolution.Space
import CslibFrontier.Logics.Propositional.Resolution.TimeSpaceTradeoff
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Proof Complexity" =>
%%%
tag := "proof-complexity"
%%%

If `n + 1` pigeons sit in `n` holes, some hole holds two pigeons. This is easy to see, but how long
is a proof of it? The answer depends on the rules of the proof system. Proof complexity studies how
long the shortest proof of a statement must be when the rules are fixed.

This chapter follows the pigeonhole principle through three proof systems. In resolution, which
underlies many SAT solvers, its proofs are exponentially long. In cutting planes, which can count,
and in Frege systems, which reason with arbitrary formulas, they have polynomial size.

```
import CslibFrontier.Logics.Propositional.CuttingPlanes.Separation
import CslibFrontier.Logics.Propositional.Frege.Pigeonhole
import CslibFrontier.Logics.Propositional.Resolution.ExactWidth
import CslibFrontier.Logics.Propositional.Resolution.SizeWidth

open Cslib Cslib.Logic.PL
```

```lean -show
open Cslib Cslib.Logic.PL
```

# Formulas and Refutations
%%%
tag := "pc-formulas"
%%%

A {name}`Cslib.Logic.PL.CNF` formula is a list of clauses, all of which must hold. A clause is a list
of literals, at least one of which must hold. The literal `(v, true)` says that the variable `v` is
true, and `(v, false)` says that it is false.

The formula {name}`Cslib.Logic.PL.CNF.pigeonhole` `m n` claims that `m` pigeons fit into `n` holes.
Its variable `(i, j)` means "pigeon `i` sits in hole `j`". There is a clause for every pigeon, saying
that it sits in some hole, and a clause for every hole and pair of pigeons, saying that they do not
both sit there. With two pigeons and one hole there are three clauses:

```lean
example : CNF.pigeonhole 2 1 =
    [[((0, 0), true)],
     [((1, 0), true)],
     [((0, 0), false), ((1, 0), false)]] := by
  decide
```

The formula can be satisfied exactly when there are enough holes:

```lean
example (m n : ℕ) : (CNF.pigeonhole m n).Satisfiable ↔ m ≤ n :=
  CNF.satisfiable_pigeonhole_iff
```

So for `m > n` the formula is false under every assignment. A proof of this fact is called a
_refutation_: it starts from the clauses and derives a contradiction. The pigeonhole principle for
`n + 1` pigeons and `n` holes becomes the statement that `CNF.pigeonhole (n + 1) n` has a refutation.

# Resolution
%%%
tag := "pc-resolution"
%%%

Resolution has one rule. If one clause contains `v` and another contains `¬v`, then at least one of
the _other_ literals of the two clauses must hold, whatever the value of `v`. The new clause, made of
those other literals, is the {name}`Cslib.Logic.PL.Clause.resolvent`:

```lean
example : Clause.resolvent
    [("rain", true), ("sun", true)]
    [("rain", false), ("clouds", true)] "rain" =
    [("sun", true), ("clouds", true)] := by
  decide
```

{name}`Cslib.Logic.PL.CNF.IsProof` says that a list of clauses is a resolution proof: each line is a
clause of the formula or the resolvent of two earlier lines. The list is written with the last line
first, so a proof grows at the front. A refutation is a proof that contains the empty clause `[]`,
which no assignment satisfies. {name}`Cslib.Logic.PL.CNF.RefutableInSize` `φ s` says that `φ` has a
refutation with at most `s` lines.

Here is a complete refutation for two pigeons and one hole. The three clauses are followed by two
resolution steps, one for each pigeon:

```lean
def pigeon (i : Fin 2) : Fin 2 × Fin 1 := (i, 0)

example : (CNF.pigeonhole 2 1).RefutableInSize 5 := by
  -- The three clauses, with the last one first.
  have h₀ : (CNF.pigeonhole 2 1).IsProof
      [[(pigeon 0, false), (pigeon 1, false)],
       [(pigeon 1, true)],
       [(pigeon 0, true)]] :=
    .mem (.mem (.mem .nil (by decide)) (by decide)) (by decide)
  -- Pigeon 0 is in the hole, so pigeon 1 is not.
  have h₁ := h₀.resolvent (pigeon 0)
    (c₁ := [(pigeon 0, true)])
    (c₂ := [(pigeon 0, false), (pigeon 1, false)])
    (by decide) (by decide) (by decide) (by decide)
  -- But pigeon 1 is in the hole: contradiction.
  have h₂ := h₁.resolvent (pigeon 1)
    (c₁ := [(pigeon 1, true)]) (c₂ := [(pigeon 1, false)])
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, h₂, by decide, by decide⟩
```

Resolution is _sound_, meaning that it refutes only unsatisfiable formulas, and _complete_, meaning
that it refutes all of them:

```lean
example {V : Type} [DecidableEq V] (φ : CNF V) :
    (∃ s, φ.RefutableInSize s) ↔ ¬ φ.Satisfiable :=
  CNF.exists_refutableInSize_iff_not_satisfiable
```

Completeness says that some refutation exists, but not that a short one does.

# Pigeonhole Is Hard for Resolution
%%%
tag := "pc-haken"
%%%

Haken proved that resolution needs exponentially many lines for the pigeonhole principle. In the
library's version, every refutation for `n + 1` pigeons and `n` holes has at least `2 ^ (n / 24)`
lines, where `n / 24` is rounded down:

```lean
example {n s : ℕ} (h : (CNF.pigeonhole (n + 1) n).RefutableInSize s) :
    2 ^ (n / 24) ≤ s :=
  CNF.two_pow_le_of_refutableInSize_pigeonhole h
```

This is a statement about every possible refutation, not about one method for finding them. The
constant `24` keeps the proof simple and is not meant to be the best possible, so the bound says
little about small `n`. For `720` holes, it already gives more than a billion lines:

```lean
example {s : ℕ} (h : (CNF.pigeonhole 721 720).RefutableInSize s) :
    1000000000 < s :=
  lt_of_lt_of_le (by norm_num)
    (CNF.two_pow_le_of_refutableInSize_pigeonhole h)
```

The proof follows Beame and Pitassi's simplification of Haken's argument. For each
pigeon and hole, consider the partial assignment that puts that pigeon in that hole, and so keeps the
pigeon out of the other holes and the other pigeons out of that hole. Call a clause _large_ if many of
these assignments satisfy it; this is not the same as containing many literals. Every refutation
contains a large clause. By averaging, some pair satisfies at least a fixed fraction of the large
clauses. Making that assignment removes them, and leaves a refutation of a smaller pigeonhole formula.
If there were few large clauses, repeating this would remove them all, although the smaller
refutation still needs one.

# Counting Makes It Easy
%%%
tag := "pc-cutting-planes"
%%%

People prove the pigeonhole principle by counting, which clauses do badly. The _cutting planes_
system replaces clauses by linear inequalities with integer coefficients, over variables that are `0`
or `1`. {name}`Cslib.Logic.PL.CNF.toIneqs` translates a formula. The pigeonhole clauses become:

* `x i 0 + x i 1 + ... ≥ 1` for each pigeon `i`, which sits in at least one hole;
* `-x i j - x i' j ≥ -1` for each hole `j` and pair of pigeons, which are not both in that hole.

New lines come from the axioms `x ≥ 0` and `-x ≥ -1`, from adding two lines, from multiplying a line
by a positive integer, and from dividing a line by a positive integer that divides all its
coefficients. After such a division the left side is still an integer, so the bound on the right can
be rounded _up_.
The goal is the contradiction `0 ≥ 1`, called {name}`Cslib.Logic.PL.Ineq.contra`.

For two pigeons and one hole, adding the three inequalities already gives `0 ≥ 1`:

```lean
example :
    CuttingPlanes.RefutableInSize (CNF.pigeonhole 2 1).toIneqs 5 := by
  have line (c) (hc : c ∈ CNF.pigeonhole 2 1) :=
    CuttingPlanes.DerivableInSize.hyp (CNF.toIneq_mem_toIneqs hc)
  have h := ((line [(pigeon 0, true)] (by decide)).add
    (line [(pigeon 1, true)] (by decide))).add
    (line [(pigeon 0, false), (pigeon 1, false)] (by decide))
  have hsum :
      Clause.toIneq [(pigeon 0, true)] +
        Clause.toIneq [(pigeon 1, true)] +
        Clause.toIneq [(pigeon 0, false), (pigeon 1, false)] =
      Ineq.contra := by
    ext v
    · simp [Clause.toIneq, pigeon]
      ring
    · simp [Clause.toIneq, pigeon]
  rwa [hsum] at h
```

Rounding matters from three pigeons on. Adding the inequalities for the three pairs of pigeons in
one hole gives `-2a - 2b - 2c ≥ -3`. Dividing by two gives `-a - b - c ≥ -3/2`, which rounds up to
`-1`. This says that at most one of the three pigeons is in the hole. In Lean, `a`, `b` and `c` are
the coefficient vectors of the three variables:

```lean
example (a b c : ℕ →₀ ℤ) :
    (⟨-2 • (a + b + c), -3⟩ : Ineq ℕ).div 2 =
      ⟨-(a + b + c), -1⟩ := by
  ext v
  · simp
    omega
  · rfl
```

The same idea works for any number of pigeons, one at a time. That gives one inequality for each
hole, saying that it holds at most one pigeon. Adding them to the inequalities for the pigeons
compares `n + 1` pigeons with `n` holes, and gives `0 ≥ 1`. The number of lines is polynomial in `n`:

```lean
example (n : ℕ) :
    CuttingPlanes.RefutableInSize
      (CNF.pigeonhole (n + 1) n).toIneqs ((n + 1) * (n + 2) ^ 2) :=
  CuttingPlanes.refutableInSize_pigeonhole_succ n
```

For `720` holes this is fewer than `400` million lines, while resolution needs more than a billion,
and the gap grows quickly from there. No polynomial bound can turn cutting planes refutations into
resolution refutations:

```lean
example : ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
    CuttingPlanes.RefutableInSize (CNF.pigeonhole (n + 1) n).toIneqs s →
      (CNF.pigeonhole (n + 1) n).RefutableInSize (f s) :=
  CuttingPlanes.not_exists_polynomiallyBounded_refutableInSize_pigeonhole
```

In the other direction, cutting planes can follow any resolution refutation. For a formula with `N`
variables, the number of lines grows by a factor of at most `8 * N + 1`
({name}`Cslib.Logic.PL.CNF.RefutableInSize.cuttingPlanes`).

Both sizes here count lines, not symbols. A cutting planes line can contain large numbers, so in
general the number of lines may hide how long a proof is to write down.

# Reasoning With Arbitrary Formulas
%%%
tag := "pc-frege"
%%%

_Frege systems_ are the usual textbook systems. Their lines are arbitrary propositional formulas
rather than clauses or inequalities. The library fixes one of them. It has axiom schemes for `→`,
`∧` and `∨`, listed in {name}`Cslib.Logic.PL.Frege.IsAxiom`, and one rule, _modus ponens_: from `φ`
and `φ → ψ`, derive `ψ`.

{name}`Cslib.Logic.PL.Frege.IsProof` `Γ L` says that the list `L` is a proof from the hypotheses
`Γ`. As before, the last line comes first. Even `p → p` takes five lines here, two of them obtained by
modus ponens. Read the proof below from the bottom up:

```lean
open Frege Frege.Formula in
example (p : Formula ℕ) : IsProof []
    [imp p p,
     imp p (imp p p),
     imp (imp p (imp p p)) (imp p p),
     imp p (imp (imp p p) p),
     imp (imp p (imp (imp p p) p))
       (imp (imp p (imp p p)) (imp p p))] := by
  have h₁ := IsProof.nil (Γ := []).ax (.s p (imp p p) p)
  have h₂ := h₁.ax (.k p (imp p p))
  have h₃ := h₂.mp (φ := imp p (imp (imp p p) p))
    (ψ := imp (imp p (imp p p)) (imp p p)) (by simp) (by simp)
  have h₄ := h₃.ax (.k p p)
  exact h₄.mp (φ := imp p (imp p p)) (by simp) (by simp)
```

To refute a CNF formula, {name}`Cslib.Logic.PL.Clause.toFormula` turns each clause into a
hypothesis, and the goal is a proof that contains `⊥`.

There are no numbers here, so it is not obvious that a Frege system can count. Buss showed that it
can: formulas can describe the binary digits of a sum, and short proofs can establish the facts
about addition that the counting argument needs. So the pigeonhole principle has refutations of
polynomial size:

```lean
example (n : ℕ) :
    ∃ L, Frege.IsProof
        ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L ∧
      (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧
      Frege.proofSize L ≤ 2 ^ 92 * (n + 2) ^ 20 :=
  CNF.exists_frege_refutation_pigeonhole_poly n
```

This time the size counts symbols: {name}`Cslib.Logic.PL.Frege.proofSize` adds up the sizes of all
the formulas in the proof, counting each variable as one symbol. Every line has at least one
symbol, so this also bounds the number of lines. The constants are enormous, and what matters is
that the bound is a polynomial. Resolution therefore cannot keep up with Frege systems either
({name}`Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole`).

For Frege systems in general, nobody knows a family of formulas that needs refutations of more than
polynomial size.

# Short Proofs Are Narrow
%%%
tag := "pc-width"
%%%

Haken's argument is tailored to the pigeonhole formulas. A more general way to prove that
resolution refutations are long is to prove that they are _wide_. The width of a clause is its
number of distinct literals, and {name}`Cslib.Logic.PL.CNF.RefutableInWidth` `φ w` says that `φ`
has a refutation in which every line has width at most `w`. The length of that refutation does not
matter.

For the pigeonhole formulas with at least two holes, the smallest possible width is the number of
holes:

```lean
example {n w : ℕ} (hn : 2 ≤ n) :
    (CNF.pigeonhole (n + 1) n).RefutableInWidth w ↔ n ≤ w := by
  rw [CNF.refutableInWidth_pigeonhole_iff (Nat.lt_succ_self n),
    ite_eq_right (by omega), max_eq_right hn]
```

Ben-Sasson and Wigderson showed that a short refutation can be turned into a narrow one. Suppose
that the clauses of `φ` have width at most `k` and that `φ` has at most `N` variables. If `φ` has a
refutation with `s` lines, it also has one of width at most `k + 2 * √(2 * N * log s) + 2`, where
`log` is the natural logarithm:

```lean
example {V : Type} [DecidableEq V] {φ : CNF V} {k s N : ℕ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (hN : φ.vars.toFinset.card ≤ N)
    (hs : φ.RefutableInSize s) :
    ∃ w : ℕ, φ.RefutableInWidth w ∧
      (w : ℝ) ≤ k + 2 * √(2 * N * Real.log s) + 2 :=
  CNF.exists_refutableInWidth_le_of_refutableInSize hk hN hs
```

The narrow refutation may be much longer than the short one. Read backwards, the theorem turns
lower bounds on width into lower bounds on size. If every refutation of `φ` has width at least `W`,
and `W ≥ k + 2`, then every refutation has at least `exp ((W - k - 2) ^ 2 / (8 * N))` lines
({name}`Cslib.Logic.PL.CNF.exp_le_of_refutableInSize`).

This says nothing about the pigeonhole formulas themselves. A pigeon's clause already has one
literal for each hole, so `k` is as large as the width of the best refutation. The method works
when the clauses are narrow but every refutation is wide. The library applies it to _Tseitin
formulas_, which state an impossible parity condition on the edges of a graph. On well-chosen
graphs these give formulas with clauses of bounded width whose resolution refutations are
exponentially long in the number of vertices, once the graphs are large enough
({name}`Cslib.Logic.PL.CNF.exists_forall_refutableInSize_exp_le`).

# Can Short Resolution Proofs Need Large Clause Space?
%%%
tag := "pc-clause-space"
%%%

Yes. Even formulas with at most three literals per input clause can have short general resolution
refutations but require many clauses in memory at once. If we also forbid reuse of derived clauses,
the shortest refutation can grow exponentially.

Size counts all proof lines; width counts distinct literals in the widest line. _Clause space_
counts something else: the maximum number of clauses held simultaneously during a refutation.
With {name}`Cslib.Logic.PL.CNF.ConfigStep`, start with an empty set of clauses, download an input
clause, add a resolvent while keeping both its premises, or erase a clause. Finish when the set
contains the empty clause. {name}`Cslib.Logic.PL.CNF.RefutableInSpace` bounds the size of every
configuration. The set counts distinct clause lists, so two different orderings of the same
literals count separately if both are stored. This is a proof-space measure, not bits of memory
or a bound on a SAT solver's RAM use.

## Two seven-node proofs, different schedules

Consider the clauses `x`, `¬x ∨ y`, `¬y ∨ z`, and `¬z`. Resolve the first two to obtain `y`, erase
both premises, and continue with `¬y ∨ z` to obtain `z`. Resolve with `¬z` for the empty clause.
At each inference at most three clauses are stored, and three are necessary in this model when
the empty clause is not an input clause ({name}`Cslib.Logic.PL.CNF.RefutableInSpace.three_le`).

Now take all four clauses on two variables: `x ∨ y`, `x ∨ ¬y`, `¬x ∨ y`, `¬x ∨ ¬y`.
Derive `x` from the first pair and keep it while deriving `¬x` from the other pair. This schedule
uses four clauses at its peak, then resolves the two unit clauses. Both illustrated proof trees
have four leaves and three internal nodes. The four-clause example demonstrates an upper bound
on space, not a proof that every refutation of that formula requires four clauses.

These are illustrations of the maintained checked examples [in the tree-like space tests][pc-tree-tests].
The distinction is captured by {name}`Cslib.Logic.PL.CNF.Derivation.strahler`, the Horton–Strahler
number: zero at a leaf; at a binary inference, take the larger premise number, adding one when
the numbers are equal. The chain has number one and the balanced tree has number two. The
proof of {name}`Cslib.Logic.PL.CNF.Derivation.refutableInSpace` derives the premise with the
larger number first, retains its result and then derives the other premise. It gives clause
space at most the Strahler number plus two. A tree of `S` nodes therefore gives space at most
`log₂(S + 1) + 1`, with the logarithm rounded down
({name}`Cslib.Logic.PL.CNF.Derivation.refutableInSpace_log`).

```
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrincipleWidth

open Cslib Cslib.Logic.PL
```

```lean
example {V : Type} [DecidableEq V] {φ : CNF V}
    (d : φ.Derivation []) :
    φ.RefutableInSpace (d.strahler + 2) :=
  d.refutableInSpace
```

Change the proof model: a general resolution proof is a directed acyclic graph (DAG), in which
one earlier line can be used repeatedly. A proof tree instead counts every occurrence, even when
two subproofs are identical. A general refutation of `s` lines can be replayed in clause space
at most `s` ({name}`Cslib.Logic.PL.CNF.RefutableInSize.refutableInSpace`), by never erasing
anything. The logarithmic bound above applies to tree size, not general proof length.

## Tree-like versus DAG-like resolution

The extended ordering principle {name}`Cslib.Logic.PL.CNF.orderingExt` `n` encodes a strict
partial order of `n` elements with no minimal element. Every element must have a predecessor
distinct from itself; asymmetry and transitivity rule out cycles. For `n ≥ 1` this is impossible.
Auxiliary variables split each long predecessor disjunction into clauses of width at most three.
The case `n = 0` is satisfiable, so the positive-size hypothesis matters.

The checked {name}`Cslib.Logic.PL.CNF.dag_vs_treelike_resolution_separation` combines three bounds:

* Some general resolution refutation uses at most `5 * n^3` lines.
* Every refutation needs clause space at least `n / 2`, rounded down.
* Every tree-like refutation has at least `2^(n / 2 - 1) - 1` nodes when `n ≥ 2`.

For the last two bounds the proof builds a partial-assignment strategy for the existential
pebble game: only a limited number of elements and predecessors are exposed at a time, so a
fresh element can act as a smaller predecessor without changing previously exposed values.
This gives a space lower bound; the logarithmic tree-space theorem turns that bound into a
tree-size lower bound. The upper bound instead repeatedly eliminates elements, reusing
derived predecessor clauses.

For `n = 100`, the following examples specialize the checked upper and lower bounds. Change
`100` and the numerical bounds together to explore the difference.

```lean
example : (CNF.orderingExt 100).RefutableInSize 5000000 :=
  CNF.refutableInSize_orderingExt (n := 100) (by decide)

example {s : ℕ} (h : (CNF.orderingExt 100).RefutableInSpace s) :
    50 ≤ s :=
  CNF.le_of_refutableInSpace_orderingExt h

example (d : (CNF.orderingExt 100).Derivation []) :
    562949953421312 ≤ d.size + 1 :=
  CNF.two_pow_le_size_add_one_orderingExt d
```

Thus there is a general refutation of at most five million lines, every refutation must at some
point store at least fifty clauses, and every tree refutation has at least 562,949,953,421,311
nodes. These are separate bounds, not exact optima or a joint time-space guarantee for a single
refutation.

The [ordering-principle upper-bound record][pc-ordering-upper] and [separation record][pc-ordering-sep]
give the source mapping: the former traces the classical cubic proof through Bonet and Galesi's
Theorems 3.1–3.2; the latter includes the Atserias–Dalmau pebble strategy and the derivation of the
tree bound from Esteban–Torán. The Strahler proof follows Torán's 2004 survey, Theorem 9; the
survey permits moving a pebble from a premise to a conclusion in one inference, whereas this
clause model adds the conclusion before erasure. The resulting space bounds differ by one.
See the source and convention notes attached to the declarations and records; the prose schedules
above are explanatory, while the examples and linked theorems are Lean-checked.

[pc-tree-tests]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/ProofComplexity/TreeLikeSpace.lean
[pc-ordering-upper]: https://www.cslib.io/cslib-frontier/viz/results.html#r=stalmarck-ordering-principle-resolution-upper-bound
[pc-ordering-sep]: https://www.cslib.io/cslib-frontier/viz/results.html#r=bonet-galesi-ordering-principle-resolution-separation

# Resolution Time-Space Tradeoffs: Can Saving Space Force a Longer Proof?
%%%
tag := "pc-time-space"
%%%

Yes, even without requiring a tree-like proof. A formula can have a short general resolution
refutation and also have a refutation using little clause space, but no refutation that
achieves both bounds at once. The lower bound is on the _same formula_ in the general
configuration-style model, not on a more restricted proof system.

Recall the seven-node chain in the preceding section. Erasing a premise after using it
reduces storage, but if we need that clause again, we must download or derive it again.
{name}`Cslib.Logic.PL.CNF.RefutableInSpaceAndTime` requires a single sequence of
configuration moves with at most `s` clauses present at any point and at most `L` moves in
total. Downloads, inferences and erasures all count as moves. A proof with `q` lines can
also be replayed as a configuration refutation in at most `q` moves and at most `q` clauses:
the construction in {name}`Cslib.Logic.PL.CNF.RefutableInSize.refutableInSpace` performs
one download or inference per line and never erases. This move-count observation follows
from that construction; the linked theorem itself states the space bound.

## A concrete tradeoff on one formula

Frontier's {name}`Cslib.Logic.PL.CNF.PebblingSpace.unconditional_resolution_time_space_tradeoff`
constructs a family of bounded-width CNFs from layered expander graphs. For layer parameter
`k = 17` and layer width `m = 1048576`, there exists a formula with at most 754,974,720
variable slots and at most six distinct literals per input clause with these guarantees:

* A refutation of at most 9,814,671,365 proof lines, every line of width at most six.
* A refutation storing at most 220 clauses at once, with no stated move budget.
* Every refutation storing at most 653 clauses at once requires at least
  17,179,869,183 configuration moves.

Thus the time lower bound is larger than the move count of the unrestricted no-erasure
replay. Low-space refutations really exist; their length lower bound is not vacuous.
The space bounds are budgets, not exact minima, and the theorem does not give a bit-space
or wall-clock running-time guarantee for a SAT solver.

```
import CslibFrontier.Logics.Propositional.Resolution.TimeSpaceTradeoff

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Logic.PL.CNF.PebblingSpace Cslib.Pebbling
```

The following specialization adapts the maintained [tradeoff test][pc-tradeoff-tests]. A
single existential wiring `f` occurs before all three guarantees, so we are comparing
refutations of the very same CNF.

```lean
open Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.PebblingSpace Cslib.Pebbling in
example :
    ∃ f : Fin 1048576 → Fin 20 → Fin 1048576,
      let G := layeredExpanderDAG 17 1048576 (by decide) f
      let t := layeredExpanderDAGSink 17 1048576 (by decide)
      let φ := xorPebbling G t
      Fintype.card (LayeredVertex 17 1048576 20 × Bool) ≤ 754974720 ∧
      (∀ c ∈ φ, c.width ≤ 6) ∧
      (∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 9814671365 ∧
        ∀ c ∈ ls, c.width ≤ 6) ∧
      φ.RefutableInSpace 220 ∧
      ∀ L, φ.RefutableInSpaceAndTime 653 L → 17179869183 ≤ L := by
  obtain ⟨f, hN, hw, href, hsp, hlb⟩ :=
    unconditional_resolution_time_space_tradeoff 17 1048576 (by decide)
  obtain ⟨ls, hproof, hnil, hlen, hwidth⟩ := href
  refine ⟨f, ?_, hw, ⟨ls, hproof, hnil, ?_, hwidth⟩, ?_, ?_⟩
  · omega
  · omega
  · simpa only [show 10 * 17 + 2 * Nat.clog 2 1048576 + 10 =
      220 by decide] using hsp
  · intro L hst
    have := hlb 653 L hst (by decide)
    omega
```

## Why does the cutoff matter?

In {name}`Cslib.Logic.PL.CNF.PebblingSpace.xorPebbling`, the value at each graph vertex
is the exclusive-or of two Boolean variables. Source values are true; a vertex must be true
if all its predecessors are true; the sink is required to be false. The graph is finite and
acyclic, so the requirements contradict one another. Evaluating a vertex from its
predecessors is analogous to placing a pebble on it.

The proof uses the checked
{name}`Cslib.Logic.PL.CNF.PebblingSpace.chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling`
simulation. For a graph of in-degree at most two, a refutation of length at most `L` with
clause space `s` gives a visiting black-white pebbling with at most `2 * s + 4` pebbles,
partitioned into at most `L + 1` chunks, each touching at most `2 * s + 3` vertices.
The layered expansion bound
{name}`Cslib.Logic.PL.CNF.PebblingSpace.le_length_of_chunkedBWPebbling_layeredExpanderDAG`
forces at least `4 ^ k` chunks for the qualifying expander wiring when
`8 * (2 * s + 4) ≤ m / 100` (natural-number division). The parametric theorem proves
existence of such a wiring; it does not assert expansion for an arbitrary graph.
This yields `4 ^ k ≤ L + 1`, including the extra one from the simulation.

Change the space cap while keeping the formula parameters fixed. At 653 the premise holds;
at 654 it fails. The latter is not evidence that a short refutation exists at 654—it means
that this particular lower-bound theorem no longer applies.

```lean
example :
    (8 * (2 * 653 + 4) : ℕ) ≤ 1048576 / 100 ∧
    ¬ (8 * (2 * 654 + 4) : ℕ) ≤ 1048576 / 100 := by
  decide
```

The formal [tradeoff development][pc-tradeoff-source] credits Ben-Sasson and Nordström,
_Understanding Space in Proof Complexity: Separations and Trade-offs via Substitutions_
(ICS 2011), and Nordström, _Pebble Games, Proof Complexity, and Time-Space Trade-offs_
(LMCS 2013). Its statements give Frontier's specific parameters and clause/configuration
conventions; this section does not claim correspondence to a numbered source theorem.
The expander wiring is existential, not an explicit efficient construction; the module
covers the sublinear clause-space regime, not the later superlinear-space tradeoff.
The first example specializes a maintained Lean theorem; the second checks the cutoff
arithmetic. The no-erasure replay and pebbling explanation are explanatory derivations in
the stated models.

[pc-tradeoff-tests]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/Logics/Propositional/Resolution/Regular.lean
[pc-tradeoff-source]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Logics/Propositional/Resolution/TimeSpaceTradeoff.lean

# Why It Matters and Where to Go Next
%%%
tag := "pc-next"
%%%

Is there a proof system in which every unsatisfiable formula has a short refutation? Cook and
Reckhow showed that this is a question about complexity classes. A
{name}`Cslib.Complexity.ProofSystem` is any polynomial-time function that maps strings to the
statements they prove and reaches exactly the true ones. It is polynomially bounded if every true
statement has a proof of polynomial length. For unsatisfiable CNF formulas, such a system exists
exactly when `NP = coNP`
({name}`Cslib.Complexity.ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded`). Lower bounds like
Haken's rule out one proof system at a time.

From here, the library continues in several directions:

* *SAT solvers.* Conflict-driven clause learning can match resolution with polynomially many steps, if
  it makes the right decisions and restarts
  ({name}`Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_firstUIP`).
* *Algebraic systems.* {name}`Cslib.Logic.PL.PC.IsProof` defines polynomial calculus, which reasons
  about polynomial equations, and {name}`Cslib.Logic.PL.SOS.Refutation` defines sum-of-squares
  refutations.

The [area guide][logics-guide] lists the main modules, and the [test clients][pc-tests] contain more
small refutations. The lower bound is due to Haken, _The intractability of resolution_; the short
cutting planes refutations to Cook, Coullard and Turán, _On the complexity of cutting-plane proofs_;
the Frege refutations to Buss, _Polynomial size proofs of the propositional pigeonhole principle_;
and the width bound to Ben-Sasson and Wigderson, _Short proofs are narrow—resolution made simple_.
The library's docstrings give exact references, including where its statements differ from
the originals.

[logics-guide]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Logics/AGENTS.md
[pc-tests]: https://github.com/cslib-community/cslib-frontier/tree/main/CslibFrontierTests/ProofComplexity
