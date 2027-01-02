/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import Cslib.Computability.Circuit.Boolean.Lupanov
import Cslib.Computability.Circuit.Boolean.Shannon
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.ACC0
import CslibFrontier.Computability.Circuit.Boolean.ACC0.PrimePower
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Computability.Circuit.Boolean.GateElimination
import CslibFrontier.Computability.Circuit.Boolean.PPolyHard
import CslibFrontier.Computability.Circuit.Boolean.ParityNC1
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.ShannonSynthesis
import CslibFrontier.Computability.Circuit.Boolean.Smolensky
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Majority
import CslibFrontier.Computability.Circuit.Boolean.TC0
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Boolean Circuits" =>
%%%
tag := "boolean-circuits"
%%%

A program runs for a while and may repeat its steps. A _Boolean circuit_ is simpler: a fixed network
of small gates, each of which combines one or two bits into a new one. The inputs go in at one end,
and the answer comes out at the other.

Because circuits are so simple, we can ask precise questions about them. How many gates does a
function need? Are there functions that need very many? This chapter shows how to build a circuit in
Lean and prove what it computes, and then proves that some functions have no small circuits. After
that, it compares circuits with programs that run in polynomial time, and shows a simple function
that circuits of constant depth cannot compute. The basics of Lean are enough to follow it.

```
import Cslib.Computability.Circuit.Boolean.Lupanov
import Cslib.Computability.Circuit.Boolean.Shannon
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.ACC0
import CslibFrontier.Computability.Circuit.Boolean.ACC0.PrimePower
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Computability.Circuit.Boolean.GateElimination
import CslibFrontier.Computability.Circuit.Boolean.PPolyHard
import CslibFrontier.Computability.Circuit.Boolean.ParityNC1
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.ShannonSynthesis
import CslibFrontier.Computability.Circuit.Boolean.Smolensky
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Majority
import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
```

```lean -show
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
```

# Gates and Circuits
%%%
tag := "circuits-gates"
%%%

Our circuits have gates for AND, OR and NOT, and gates without inputs for the constants `true` and
`false`. A circuit is a list of gates in order. Each gate says what it does and where its arguments
come from: from an input, or from the result of an earlier gate. Since a gate can only use earlier
ones, there are no loops. The result of a gate can be used many times.

Our first circuit computes the _exclusive or_ of two bits, which is `true` if exactly one of them is
`true`. That means at least one of them is `true`, but not both. We start with an empty list, and
`|>.gate` adds a gate at the end:

```lean
def xorCircuit : Circuit signature 2 1 where
  size := 4
  program := (.empty : Program signature 2 0)
    -- Gate 0: is at least one input `true`?
    |>.gate ⟨.or, ![.input 0, .input 1]⟩
    -- Gate 1: are both inputs `true`?
    |>.gate ⟨.and, ![.input 0, .input 1]⟩
    -- Gate 2: are they not both `true`?
    |>.gate ⟨.not, ![.gate 1]⟩
    -- Gate 3: at least one, but not both.
    |>.gate ⟨.and, ![.gate 0, .gate 2]⟩
  outputs := ![.gate 3]
```

In the type `Circuit signature 2 1`, the numbers say that there are two inputs and one output, and
{name}`Cslib.Circuits.Boolean.signature` is the list of allowed gates. The meaning of the gates is a
separate object, {name}`Cslib.Circuits.Boolean.interpretation`. We pass it to {name}`Circuit.eval`
to run the circuit:

```lean
example : xorCircuit.eval interpretation ![true, false] =
    ![true] := by decide

example : xorCircuit.eval interpretation ![true, true] =
    ![false] := by decide
```

A few tests are not a proof. {name}`Circuit.Computes` says that a circuit gives the right answer on
every input. A circuit can have several outputs, so its answer is a list of bits, and
{name}`Cslib.Circuits.single` turns a function with one answer into this form. In Lean, `^^` is the
exclusive or of two bits. There are only four inputs, so `decide` can check them all:

```lean
theorem xorCircuit_computes :
    xorCircuit.Computes interpretation
      (single fun x => x 0 ^^ x 1) := by
  unfold Circuit.Computes
  decide
```

# Size and Depth
%%%
tag := "circuits-size-depth"
%%%

There are two ways to measure a circuit. Its _size_ is the number of gates. Its _depth_ is the
largest number of gates on a path from an input or a constant to an output. If all gates work at the
same time and each needs one step, the depth is the time until the answer is ready.

The size is the first field of a circuit, and Lean checks that it fits the list of gates. The
exclusive or has four gates, and its longest path goes through gates 1, 2 and 3:

```lean
example : xorCircuit.size = 4 := rfl

example : xorCircuit.depth = 3 := by decide
```

Two circuits for the same function can have the same size and different depths. Here are two ways to
find out if four bits are all `true`. The first adds one bit at a time, and the second works on two
pairs at the same time:

```lean
def andChain : Circuit signature 4 1 where
  size := 3
  program := (.empty : Program signature 4 0)
    |>.gate ⟨.and, ![.input 0, .input 1]⟩
    |>.gate ⟨.and, ![.gate 0, .input 2]⟩
    |>.gate ⟨.and, ![.gate 1, .input 3]⟩
  outputs := ![.gate 2]

def andTree : Circuit signature 4 1 where
  size := 3
  program := (.empty : Program signature 4 0)
    |>.gate ⟨.and, ![.input 0, .input 1]⟩
    |>.gate ⟨.and, ![.input 2, .input 3]⟩
    |>.gate ⟨.and, ![.gate 0, .gate 1]⟩
  outputs := ![.gate 2]

example : andChain.eval interpretation =
    andTree.eval interpretation := by decide

example : andChain.size = 3 ∧ andTree.size = 3 := by decide

example : andChain.depth = 3 ∧ andTree.depth = 2 := by decide
```

With more bits the difference grows: for `2 ^ k` bits, a chain has depth `2 ^ k - 1`, and a tree has
depth `k`.

Size also measures how hard a function is. The {name}`complexity` of a function is the size of its
smallest circuit. It always exists, because every function on `n` bits has a circuit: for each input
where the answer is `true`, test if this is the input, and combine the tests with OR gates. To show
that the complexity is at most some number, it is enough to give a circuit:

```lean
example : complexity interpretation
    (single fun x : Fin 2 → Bool => x 0 ^^ x 1) ≤ 4 :=
  (complexity_le_of_computes xorCircuit xorCircuit_computes).trans_eq
    rfl
```

A bound in the other direction is much harder, because it speaks about all circuits, including very
clever ones. The library has one for `parity n`, which is the exclusive or of `n` bits. It is `true`
if the number of `true` bits is odd:

```lean
example (n : ℕ) :
    3 * (n - 1) ≤
      complexity interpretation (single (parity n)) :=
  three_mul_le_complexity_parity n
```

This already holds if only the AND and OR gates are counted
({name}`three_mul_le_cost_of_computes_parity`). Our circuit has three of them for `n = 2`, so in
that count, nobody can do better.

# Most Functions Are Hard
%%%
tag := "circuits-counting"
%%%

The bound for parity grows only as fast as `n`. Are there functions that need many more gates? In
1949, Claude Shannon found a surprisingly short answer: there are more functions than small
circuits, so some functions have no small circuit.

First we count the functions. There are `2 ^ n` inputs of length `n`, and a function can choose
`true` or `false` for each of them. The library writes {name}`BooleanFunction` `n` for these
functions:

```lean
example (n : ℕ) :
    Fintype.card (BooleanFunction n) = 2 ^ 2 ^ n := by simp
```

This number is huge. For `n = 16`, it has almost twenty thousand digits.

Then we count the functions with small circuits. A circuit is a list of gates, and there are only a
few choices for each gate: what it does, and where its arguments come from. The set
{name}`Cslib.Circuits.Boolean.computableFunctions` `n s` contains the functions on `n` bits that
have a circuit with at most `s` gates. The library shows that for `s = 2 ^ n / (5 * n)`, it has at
most `2 ^ (2 ^ n / 4)` elements. In Lean, `/` on natural numbers rounds down:

```lean
example {n : ℕ} (hn : 16 ≤ n) :
    (computableFunctions n (2 ^ n / (5 * n))).ncard ≤
      2 ^ (2 ^ n / 4) :=
  card_computableFunctions_two_pow_div_five_mul_le hn
```

This is less than the number of all functions, so some function is missing from the set. That
function needs more gates:

```lean
theorem exists_function_without_small_circuit {n : ℕ}
    (hn : 16 ≤ n) :
    ∃ f : BooleanFunction n,
      2 ^ n / (5 * n) < complexity interpretation (single f) := by
  -- Suppose every function had a small circuit.
  by_contra! h
  have hall : computableFunctions n (2 ^ n / (5 * n)) = Set.univ :=
    Set.eq_univ_of_forall fun f => complexity_le_iff.mp (h f)
  -- Then the bound above would hold for the number of all functions.
  have hcard := card_computableFunctions_two_pow_div_five_mul_le hn
  rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  -- But there are more functions than that.
  have hlt : 2 ^ (2 ^ n / 4) < 2 ^ 2 ^ n :=
    Nat.pow_lt_pow_right one_lt_two
      (Nat.div_lt_self (by positivity) (by norm_num))
  simp at hcard
  omega
```

In fact the small circuits reach only a tiny part of all functions, so most functions are hard. A
more careful count removes the factor `5` for large `n`:

```lean
example : ∃ N : ℕ, ∀ n ≥ N, ∃ f : BooleanFunction n,
    ∀ c : Circuit signature n 1,
      c.Computes interpretation (single f) →
        2 ^ n / (n : ℝ) < (c.size : ℝ) :=
  Boolean.Shannon.exists_hard_function
```

This is close to the worst that can happen. No function on `n ≥ 16` bits needs more than
`27 * 2 ^ n / n` gates:

```lean
example {n : ℕ} (hn : 16 ≤ n) (f : BooleanFunction n) :
    ∃ c : Circuit signature n 1,
      c.Computes interpretation (single f) ∧
      c.size ≤ 27 * 2 ^ n / n :=
  ShannonSynthesis.exists_circuit hn f
```

For large `n`, the factor `27` can be replaced by any number above `1`
({name}`Cslib.Circuits.Boolean.Lupanov.complexity_le`).

The counting argument has a strange side. It proves that hard functions are everywhere, but it does
not name one. For the functions that we care about, such as the problems in the chapter
{ref "np-completeness"}[NP-Completeness], nobody has been able to prove such a strong bound. Finding
hard functions that can be described easily is one of the big open questions about circuits.

# One Circuit per Length
%%%
tag := "circuits-ppoly"
%%%

A circuit has a fixed number of inputs, but a problem usually has inputs of every length. So we use
a family of circuits, one for each length. We need a few more definitions:

```lean
open Cslib.Complexity
```

A problem is a {name}`Language` `Bool`, the set of the bit strings for which the answer is yes. For
each `n`, `L.slice n` is the function on `n` bits that gives the answers for the strings of length
`n`. In the other direction, `Language.ofSlices` makes a language from one function for each length.

The class {name}`PPoly`, written _P/poly_ in textbooks, contains the languages that have circuits of
polynomial size:

```lean
example (L : Language Bool) :
    L ∈ PPoly ↔
      ∃ (C : ∀ n, Circuit signature n 1) (p : ℕ → ℕ),
        PolynomiallyBounded p ∧
        ∀ n, (C n).size ≤ p n ∧
          (C n).Computes interpretation (single (L.slice n)) :=
  mem_PPoly_iff_exists_circuits
```

The circuits for different lengths can be completely different. Nothing says that a computer has to
be able to find them. This has a surprising consequence. If the answer depends only on the length of
the input, one constant gate is enough for each length. So the language is in {name}`PPoly`, even if
no program can compute the answers:

```lean
example (b : ℕ → Bool) :
    Language.ofSlices (fun n _ => b n) ∈ PPoly :=
  PPoly.of_slice_const b fun n x => by
    rw [Language.slice_ofSlices]
```

How does this compare to the classes in {ref "complexity-beyond-np"}[Complexity Beyond NP]? They
contain problems about any type `α`, with an encoding `enc` of its elements as bit strings.
{name}`PPolyOn` `enc` is the version of {name}`PPoly` for such problems. It contains everything that
a program can solve in polynomial time, because the run of a machine on inputs of a fixed length can
be written out as a circuit. It even contains {name}`BPP`:

```lean
section
variable {α : Type} {enc : α ↪ List Bool}

example : P enc ⊆ PPolyOn enc := P_subset_PPolyOn
example : BPP enc ⊆ PPolyOn enc := BPP_subset_PPolyOn
end
```

The second inclusion says that circuits do not need random bits. By repeating an algorithm with
random bits, its error can be made so small that one choice of the random bits is right for all
inputs of the same length. Such a choice can be built into the circuit.

But {name}`PPoly` does not contain everything. If we take a hard function from the last section for
each large length, we get a language without small circuits:

```lean
example : ∃ L : Language Bool, L ∉ PPoly := PPoly.exists_not_mem
```

# What Shallow Circuits Cannot Do
%%%
tag := "circuits-ac0"
%%%

To prove that a particular function is hard, it helps to allow only some of the circuits. In this
section the depth has to stay below a fixed number, however long the input is. With gates that have
two inputs, the output could then depend only on a fixed number of bits. So we now allow AND and OR
gates with any number of inputs. A single gate can check if all bits are `true`. Here `id` connects
its inputs to the inputs of the circuit, in the same order:

```lean
def allTrue (n : ℕ) : Circuit Unbounded.signature n 1 :=
  Circuit.oneGate (.and n) id

theorem allTrue_computes (n : ℕ) :
    (allTrue n).Computes Unbounded.interpretation
      (single fun x => decide (∀ i, x i = true)) := by
  intro x
  funext i
  fin_cases i
  rfl
```

The class {name}`AC0` contains the languages that have such circuits with polynomial size and
constant depth. The language of the strings with only `true` bits is one of them:

```lean
example : Language.ofSlices
    (fun n (x : Fin n → Bool) => decide (∀ i, x i = true)) ∈
      AC0 := by
  refine ConstDepth.mem_iff.mpr
    ⟨1, fun _ => 1, .const 1, fun n => ⟨allTrue n, ?_,
      (Circuit.depth_oneGate _ _).le, le_rfl⟩⟩
  rw [Language.slice_ofSlices]
  exact allTrue_computes n
```

Parity is not in this class, although it is such a simple function:

```lean
example : Language.ofSlices parity ∉ AC0 := parity_notMem_AC0
```

In the 1980s this was one of the first big successes of circuit complexity. The library proves a
version of a theorem by Johan Håstad, which also says how many gates are needed. For a fixed depth,
the number of gates grows faster than every polynomial:

```lean
example {n s : ℕ} {C : Circuit Unbounded.signature n 1}
    (hC : C.Computes Unbounded.interpretation (single (parity n)))
    (hs : 2 ≤ s) (hn : s * (16 * s + 1) ^ C.depth ≤ n) :
    2 ^ s ≤ C.size :=
  Unbounded.two_pow_le_size_of_computes_parity hC hs hn
```

The idea of the proof is to choose most of the input bits at random and fix them. An AND gate with
many inputs probably gets a `false` and becomes constant, and an OR gate probably gets a `true`. In
this way, the circuit loses one layer after the other, until its output depends on fewer bits than
are still free. But parity always depends on every free bit, so a small circuit of constant depth
cannot compute it.

A little more depth is enough, even if every gate has at most two inputs. In a tree, we can combine
the bits in pairs, then the results in pairs, and so on. The depth then grows like the logarithm of
`n`. The languages with circuits of polynomial size and this depth form the class {name}`NC` `1`:

```lean
example : Language.ofSlices parity ∈ NC 1 := parity_mem_NC_one
```

# Does a Different Modulus Make Shallow Circuits Stronger?
%%%
tag := "circuits-modular-gates"
%%%

Parity is hard for AC⁰, so suppose we allow gates that test a count modulo 2. Would replacing
2 by 4 make the class stronger? No: `AC⁰[4]` and `AC⁰[2]` are the same class. Replacing 4 by 6
does make it strictly stronger, even though 4 does not divide 6. In this comparison it is
the additional prime factor, not the larger number of possible remainders, that matters.

The class {name}`AC0Mod` `q`, written `AC⁰[q]`, uses AND, OR, NOT and MOD gates of unbounded
fan-in (NOT has one input). For each input length there is a separate circuit, with a
polynomial bound on the number of gates and a constant bound on depth across all lengths.
The modulus `q` is fixed across all input lengths. There is no uniform construction-time
requirement, and the same wire may feed several inputs of a gate.

One MOD gate is not a class of circuits. Let `w` be the number of true bits among its inputs.
The library's {name}`modGate` returns true when `w % q` is nonzero. Some textbooks use the
opposite convention (true for divisibility); one NOT gate switches between them. Here a
MOD₂ gate alone cannot distinguish counts 2 and 4, while a MOD₄ gate can:

```lean
example : modGate 2 4 ![true, true, false, false] = false ∧
    modGate 4 4 ![true, true, false, false] = true := by
  decide

example : modGate 2 4 ![true, true, true, true] = false ∧
    modGate 4 4 ![true, true, true, true] = false := by
  decide
```

## Testing more than one binary digit

Make an AND gate for each unordered pair of different input positions. The number of these
gates returning true is the binomial coefficient `w.choose 2`. Use two MOD₂ gates: one
to read the parity of the original inputs and one to read the parity of the pairwise AND
outputs. OR the two results. When `w` is 2, the second count is 1, so the two tests together
detect a nonzero residue modulo 4. When `w` is 4, the second count is 6, so both tests return
false. As `w` runs through 0, 1, 2, 3 and 4, the pairs of parity bits are `(0, 0)`,
`(1, 0)`, `(0, 1)`, `(1, 1)` and `(0, 0)`, so the OR returns false exactly at the
multiples of four. The pattern repeats every four counts.

More generally, Lucas's theorem identifies the `i`-th base-`p` digit of `w` with
`w.choose (p ^ i)` modulo the prime `p`. The maintained
{name}`Cslib.ForMathlib.Nat.pow_dvd_iff_forall_dvd_choose` proves the resulting divisibility
criterion: `p ^ k` divides `w` exactly when each of the `k` indicated binomial coefficients
is divisible by `p`. For each such coefficient, make one conjunction per subset
of input positions of the appropriate size, count their outputs modulo `p`, and OR
the resulting digit tests.

The noncomputable circuit construction {name}`primePowerGateCircuit` implements this rule.
These Lean examples specialize its semantic correctness and depth bound at every arity `m`:

```lean
example (m : ℕ) :
    (primePowerGateCircuit 2 2 m).Computes
      (Unbounded.extInterpretation (modGate 2))
      (single (modGate 4 m)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact computes_primePowerGateCircuit 2 2 m

example (m : ℕ) : (primePowerGateCircuit 2 2 m).depth ≤ 3 :=
  depth_primePowerGateCircuit_le 2 2 m
```

The construction uses polynomially many gates for fixed `p` and `k`. For arbitrary circuits,
including repeated wires, {name}`exists_modGate_prime_simulation_primePow` bounds the increase
in depth by a factor of three and the gate count by a polynomial. It proves existence and
resource bounds for the simulated circuits, not a machine running-time bound for a compiler.
Conversely we can implement MOD₂ with MOD₄ by feeding each input in twice. Therefore the
prime-power collapse {name}`AC0Mod_prime_power_eq` gives equality of the two classes.

## Adding a new prime factor

With MOD₆ gates we can simulate MOD₂ by repeating each wire three times, or MOD₃ by repeating
it twice. This is the general {name}`modGate_mul_right` identity: multiplying every input count
and the modulus by the same positive factor preserves the zero-residue test. It yields
{name}`AC0Mod_subset_AC0Mod_of_dvd`.

The MOD₃ language is now easy, but it does not belong to `AC⁰[2]` by the Razborov–Smolensky
lower bound for distinct primes. Consequently it does not belong to `AC⁰[4]` either.
The following examples exhibit the separating language and then specialize both class-level
theorems. Here `⊂` means strict inclusion of sets of languages.

```lean
example : Language.ofSlices (modGate 3) ∈ AC0Mod 6 :=
  AC0Mod_subset_AC0Mod_mul_right 3 (k := 2) (by decide)
    (modGate_mem_AC0Mod 3)

example : Language.ofSlices (modGate 3) ∉ AC0Mod 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Smolensky.modGate_notMem_AC0Mod_primePow (p := 2) (q := 3)
    (r := 3) Nat.prime_three (by decide) (by decide) (by decide) 2

example : AC0Mod 4 = AC0Mod 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact AC0Mod_prime_power_eq 2 (k := 2) (by decide)

example : AC0Mod 4 ⊂ AC0Mod 6 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Smolensky.AC0Mod_primePow_ssubset_mul (p := 2) (q := 3)
    Nat.prime_three (by decide) 2
```

The proof starts by approximating shallow circuits using low-degree polynomials over a field
of the gate basis's prime characteristic. For a different target prime `r`, consider the
counting function on inputs padded with 1 through `r - 1` additional true bits. The shifted
divisibility tests identify the residue of the original weight: if none of the shifted gates returns false,
the residue is zero. Encoding each residue by a distinct power of a primitive `r`-th root
of unity yields a low-degree approximator to a multiplicative character of the input weight.
A dimension bound forbids too much agreement ({name}`Smolensky.modGate_notMem_AC0Mod`).
The prime-power collapse transfers that lower bound to the larger prime-power basis.

The class {name}`ACC0` is the union over fixed moduli `q ≥ 2`. These arguments separate
`AC⁰[4]` from `AC⁰[6]`; they do not prove a lower bound against every composite modulus, or
separate ACC⁰ from TC⁰. In the [class-inclusion atlas][modular-atlas], select Nonuniform Boolean
circuits to see the maintained comparisons between AC⁰, `AC⁰[2]`, ACC⁰ and other circuit classes.

The binomial-coefficient argument is based on [Beigel–Tarui, On ACC, §2.1.1, Lemma 2.1
and Fact 2.2][modular-beigel-tarui]; the distinct-prime lower bound appears in
[Arora–Barak, chapter draft, §13.2, Theorem 13.5][modular-arora-barak]. The maintained
[prime-power MOD circuit collapse result record][modular-collapse] and
[Razborov–Smolensky modular circuit separation result record][modular-separation] document
the checked source correspondence and its scope (independent agent review, not human review).
The circuit construction is by vhalan anandarajah; the divisibility bridge and prime-power
separations are by Samuel Schlesinger. The examples above are Lean statements; the digit pattern
and explanatory proof sketches are editorial.

# Where to Go Next
%%%
tag := "circuits-next"
%%%

* *Counting gates.* See {ref "circuits-modular-gates"}[modular gates and prime-power collapse]
  for the distinction between `AC⁰[q]` and ACC⁰.
* *Majority gates.* {name}`TC0` adds gates that find out if at least half of their inputs are
  `true`. Nobody has found a problem in {name}`NP` that is not in this class.
* *P and NP.* If some problem in {name}`NP` had no circuits of polynomial size, then {name}`P` and
  {name}`NP` would be different, because {name}`P` is contained in P/poly. Whether there is such a
  problem is open. The _Karp–Lipton theorem_ is a reason to believe it: otherwise the polynomial
  hierarchy would be equal to its second level ({name}`PH_eq_SigmaP_two_of_NP_subset_PPoly`).
* *Proofs.* The chapter {ref "proof-complexity"}[Proof Complexity] asks a similar question about the
  size of proofs.
* *Quantum circuits.* The next chapter, {ref "quantum-computing"}[Quantum Computing], replaces the
  bits by quantum bits.

[modular-atlas]: https://www.cslib.io/cslib-frontier/class-inclusions/
[modular-beigel-tarui]: https://www.cs.umd.edu/~gasarch/TOPICS/ryan/acc.pdf#page=5
[modular-arora-barak]: https://users.cs.duke.edu/~reif/courses/complectures/books/AB/circuitlbchap.pdf#page=7
[modular-collapse]: https://www.cslib.io/cslib-frontier/viz/results.html#r=ac0mod-prime-power-collapse
[modular-separation]: https://www.cslib.io/cslib-frontier/viz/results.html#r=ac0mod-prime-power-separations
