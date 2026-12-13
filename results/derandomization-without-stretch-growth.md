# Derandomization without a stretch growth assumption

Christian Reitwiessner originated [issue #5452](https://github.com/cslib-community/cslib-frontier/issues/5452).
Samuel Schlesinger prepared this proof note with Codex assistance.

[The current Lean proofs](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/GeneralTime.lean) use longer seeds to absorb the machine-dependent constants in the running time, coin budget, and circuit size.
That argument needs a growth assumption on the stretch.
The proof below keeps the target seed length up to a machine-dependent constant factor even when the stretch has arbitrarily long plateaus.
The full simulation is a paper proof. The appendix checks the averaging inequality used in the proof in Lean.

## Statement

Let $G$ be a canonical derandomizer in Goldreich’s Definition 8.14 and let $L_j$ be its output length on seeds of length $j$.
Fix an instance encoding into binary words and let $n$ be the encoded input length.
Suppose a fair-coin multitape machine decides a language with error at most $1/3$ and every branch halts by $at(n)+b$, where $a,b$ are machine constants.
For any schedule $k(n)$ with $L_{k(n)}\ge t(n)$, the language has a deterministic multitape decider running in $2^{O(k(n))}$ time.
The exponent constant may depend on the machine and $G$.
The decider never has to evaluate $t$ or $k$.
[Goldreich, draft r4, Definition 8.14 and Proposition 8.15](https://www.wisdom.weizmann.ac.il/~oded/CC/r4.pdf#page=75)

The same statement holds for an $S(\ell)$-pseudorandom generator from Arora–Barak’s Definition 16.2.
The proof uses the $L^2$ test budget and error $1/6$ for Goldreich, and the $L^3$ budget and error $1/10$ for Arora–Barak.

Taking $k(n)=\min\lbrace j:L_j\ge t(n)\rbrace$ gives the bound of Goldreich’s Proposition 8.15, with the polynomial degree allowed to depend on the simulated machine.
Taking $k(n)=\ell(n)$ and $t(n)=S(\ell(n))$ gives Arora–Barak’s Lemma 16.4.
Arora–Barak’s proof explicitly budgets at most $S(\ell(n))$ coins.
The simulation here covers the machine’s full $O(S(\ell(n)))$ coin budget.
[Arora–Barak, draft of January 8, 2007, Definition 16.2 and Lemma 16.4](https://theory.cs.princeton.edu/complexity/book.pdf#page=299)

## Lowering the error on one block

Let $X=G(U_j)$ be the distribution of one $L$-bit block and let $U$ be uniform on the same cube.
Suppose $X$ fools every De Morgan circuit of size at most $S$ with error at most $1/6$.
Let $Y_r$ be the bitwise XOR of $r$ independent copies of $X$, and put $\delta_r=2^{1-r}/6$.
For each fixed $r\ge1$, there is a constant $K_r$ such that $Y_r$ fools every size-$s$ circuit with error at most $\delta_r$ whenever $K_r(s+L+1)\le S$.

The case $r=1$ is the hypothesis, with $K_1=1$.
For the induction step fix a size-$s$ Boolean circuit $f$, set $\mu=\mathbb E_U f$, and let $h(x)=\mathbb E_{Y_r} f(x\oplus Y_r)$.
Each shift of $f$ uses at most $L$ extra NOT gates and preserves its uniform mean.
The induction hypothesis gives $\lvert h(x)-\mu\rvert\le\delta_r$ for all $x$, and translation invariance gives $\mathbb E_U h=\mu$.

Draw $m=\lceil36/\delta_r^2\rceil$ independent shifts from $Y_r$.
For each $x$ the empirical mean of the shifted tests estimates $h(x)$ with mean absolute error at most $1/(2\sqrt m)$, by the Bernoulli variance bound and Cauchy–Schwarz.
Clip this mean to $[\mu-\delta_r,\mu+\delta_r]$.
Since $h(x)$ lies in that interval, clipping can only improve the estimate.
The expected clipped estimate approximates $h(x)$ within $\delta_r/12$ for every $x$.

Normalize the clipped estimate to $[0,1]$.
With the shifts fixed, its possible values $a_0\le\cdots\le a_m$ depend only on how many of the shifted tests accept.
This score is a mixture of the Boolean tests $\mathrm{count}\ge i$ with weights $a_i-a_{i-1}$, where $a_{-1}=0$, and the constant-zero test with weight $1-a_m$.
Average this mixture over the sampled shifts.
Each constituent is now a deterministic circuit of size at most $m(s+L)+C_m$, where $C_m$ bounds the size of the thresholds and constant tests.
All its shifts are hardwired, so the circuit pays no cost to evaluate $G$.
The choice $K_{r+1}=\max(2K_r,m+C_m+1)$ pays for both the translated circuits in the induction hypothesis and these threshold circuits.

Each Boolean constituent is fooled by $X$ within $1/6$.
Rescaling their mixture by $2\delta_r$ and allowing $\delta_r/12$ of approximation error under each distribution gives

$$
\big|\mathbb E_X h-\mathbb E_U h\big|
\le 2\delta_r/6+2\delta_r/12=\delta_r/2.
$$

The left side is the discrepancy of $f$ on $Y_{r+1}$ and $U$. This proves the induction.

## Clocked simulation

Fix $B\ge\max(1,a+b)$.
With $B$ blocks of $L\ge1$ coins available, run the randomized machine for at most $BL$ steps.
A step uses at most one coin.
Consider two Boolean predicates on the $BL$ coins, one for each verdict by that clock, with timeout making both false.
With uniform coins the wrong verdict has probability at most $1/3$ at every clock.
The correct verdict has probability at least $2/3$ once the clock covers the full computation.

The clocked machine can visit only $O(BL)$ input cells.
A fixed replay transducer takes a unary clock, that prefix of the input (including the end marker if it occurs), and the coins.
It initializes the simulated tapes, replays the computation, and produces the verdict indicators in $O(BL)$ steps.
For a fixed input and clock, hardwire the prefix and clock into the circuit.
Pippenger and Fischer’s Theorem 4 gives $O(BL\log(BL+2))$ gates per predicate, with a constant-factor conversion to De Morgan gates.
The usual step-by-cell compiler gives $O((BL)^2)$ gates and suffices for Arora–Barak’s cubic budget.
Fixing all but one block preserves these bounds.
[Pippenger–Fischer, Theorem 4](https://www.khoury.northeastern.edu/~viola/classes/papers/PippengerF-Oblivious.pdf)

Choose $r$ so that $\delta_r\le 1/(12B)$.
For all $L\ge L_0$, for a fixed threshold $L_0\ge1$, the original generator’s test budget pays for the amplified one-block tests.
Indeed $L\log(L+2)=o(L^2)$ for Goldreich and $L^2=o(L^3)$ for Arora–Barak.
Replace the $B$ uniform blocks one at a time by independent copies of $Y_r$, conditioning on the other blocks.
Each replacement changes a verdict probability by at most $\delta_r$.
The wrong verdict therefore occurs on at most $5/12$ of the seed tuples at any clock.
When the clock covers the full computation, the correct verdict occurs on at least $7/12$.

First replay exactly at the constant clock $BL_0$ by enumerating uniform coins and return a verdict if it has a strict majority.
Then try $j=0,1,\ldots$, evaluating $G$ on the all-zero seed to learn $L_j$.
Skip stages with $L_j<L_0$.
At other stages enumerate the $2^{jBr}$ seed tuples, build the $B$ amplified blocks, and return a verdict as soon as one has a strict majority.
Every returned verdict is correct.
If $L_{k(n)}<L_0$, the constant clock already covers the computation. Otherwise stage $k(n)$ does.
Reading and resetting the input head only costs time proportional to the visited prefix, including when $t(n)$ is sublinear.

For Goldreich, the range test from Exercise 8.18 gives $L_j=O(2^j)$.
A disjunction of the at most $2^j$ exact-word tests has size $O(2^j(L_j+1))$.
If $L_j$ exceeds a sufficiently large constant times $2^j$, this size fits $L_j^2$ and the test distinguishes with advantage at least $1/2$.
For Arora–Barak, the evaluation bound itself gives $L_j\le 2^{O(j)}$.
In both cases generating the blocks, replaying the machine, and counting the verdicts over all tuples take $2^{O(j)}$ time per stage.
Summing through stage $k(n)$ gives $2^{O(k(n))}$.

## Relation to the Lean development

For the replay, [MultiTapePTM.runClosed_take](../CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/PrefixLocality.lean) gives prefix locality, and [computableInO_decide_runClosedCoins](../CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/ReplayVerdict.lean) gives a linear-time test for the output `[true]`.
A verdict-only machine can emit its one-bit verdict on halting, after tracking in finite control whether the original output is empty, a singleton, or longer.
This makes timeout distinct from both verdicts.
The [quadratic circuit compiler](../CslibFrontier/Computability/Circuit/Boolean/PolynomialTime.lean) suffices for Arora–Barak.
Goldreich still needs a native simulator that fits his quadratic test budget after the constant-factor costs.
The fixed-size stretch-amplification question for Arora–Barak’s Theorem 10.17 is separate.

<details>
<summary>Lean check of the averaging inequality</summary>

The hypotheses describe a uniform approximation by a rescaled mixture of Boolean tests.
The proof establishes that its discrepancy is at most the scale times the error on the tests, plus twice the approximation error.
The sampling and circuit arguments that construct the mixture are in the paper proof above.

```lean
import CslibFrontier.Probability.PMF.Expect

namespace DerandomizationScratch

open Finset
open Cslib.Probability.PMF
open scoped BigOperators

noncomputable def mean {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * f x

private theorem abs_mean_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {r : ℝ} (h : ∀ x, |f x| ≤ r) : |mean p f| ≤ r := by
  calc
    |mean p f| ≤ ∑ x, |(p x).toReal * f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (p x).toReal * r := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg
    _ = r := by rw [← Finset.sum_mul, sum_toReal, one_mul]

private theorem mean_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    mean p (fun x => f x - g x) = mean p f - mean p g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

/-- A score uniformly approximated by a rescaled mixture of fooled tests has discrepancy at
most the scale times the tests' error, plus twice the approximation error. -/
theorem abs_discrepancy_le_of_approximation {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (mix : PMF β) (test : β → α → Bool) (f : α → ℝ)
    {center width ε η : ℝ} (hw : 0 ≤ width)
    (htest : ∀ b, |mean p (fun x => if test b x then 1 else 0) -
      mean q (fun x => if test b x then 1 else 0)| ≤ ε)
    (happrox : ∀ x, |f x - (center + width * mean mix
      (fun b => if test b x then 1 else 0))| ≤ η) :
    |mean p f - mean q f| ≤ width * ε + 2 * η := by
  let g : α → ℝ := fun x => mean mix (fun b => if test b x then 1 else 0)
  have hcomm (d : PMF α) : mean d g = mean mix
      (fun b => mean d (fun x => if test b x then 1 else 0)) := by
    simp only [mean, g, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    exact mul_left_comm (d x).toReal (mix b).toReal _
  have hg : |mean p g - mean q g| ≤ ε := by
    rw [hcomm p, hcomm q, ← mean_sub]
    exact abs_mean_le _ _ htest
  let approx := fun x => center + width * g x
  have hscaled : |mean p approx - mean q approx| ≤ width * ε := by
    change |(∑ x, (p x).toReal * (center + width * g x)) -
      (∑ x, (q x).toReal * (center + width * g x))| ≤ _
    rw [sum_affine, sum_affine]
    change |center + width * mean p g - (center + width * mean q g)| ≤ _
    rw [show center + width * mean p g - (center + width * mean q g) =
      width * (mean p g - mean q g) by ring, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left hg hw
  have herr (d : PMF α) : |mean d f - mean d approx| ≤ η := by
    rw [← mean_sub]
    exact abs_mean_le _ _ happrox
  rw [abs_le] at hscaled ⊢
  have hp := abs_le.mp (herr p)
  have hq := abs_le.mp (herr q)
  constructor <;> linarith

end DerandomizationScratch
```

</details>
