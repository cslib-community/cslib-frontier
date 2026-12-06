/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalCircuit
public import CslibFrontier.Computability.Circuit.Boolean.ThresholdNC1
public import CslibFrontier.Computability.Circuit.FanIn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Amplifying lower bounds by means of self-reducibility

Allender and Koucký show that for problems admitting linear-size *strong downward self-reductions*—
bounded-depth circuits that compute the `n`-bit slice using oracle gates for slices of length at
most `n ^ ε`—membership in a constant-depth circuit class such as `TC⁰` or `ACC⁰` forces circuits
of size `O(n ^ (1 + ε'))` for *every* `ε' > 0` [AllenderKoucky2010]. By contraposition, a single
lower bound of `Ω(n ^ (1 + ε'))` with an exponent `ε' > 0` independent of the circuit depth
amplifies immediately to a superpolynomial lower bound and separates the circuit classes
[AllenderKoucky2010]. Because strong downward self-reducibility fails for random Boolean functions,
such a two-step separation strategy is not blocked by the Razborov–Rudich natural proofs barrier
[AllenderKoucky2010].

This module formalizes:

1. **Wire count and polynomial-wire constant-depth classes (`Circuit.totalFanIn`,
   `ConstDepthWires`, `TC0Wires`).** Following
   [AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5], `Circuit.totalFanIn` (in
   `CslibFrontier/Computability/Circuit/FanIn.lean`) sums the arities (multi-graph incoming wires)
   of all gates in `C`. In `AC⁰` and `AC⁰[q]`, reducing repeated wires keeps gate count and depth
   while bounding wires polynomially (`AC0_eq_constDepthWires`, `AC0Mod_eq_constDepthWires`). For
   threshold and majority circuits, `TC0Wires` agrees between the majority and unweighted-threshold
   bases (`TC0Wires_eq_constDepthWires_threshold`) and satisfies `AC0 ⊂ ACC0 ⊆ TC0Wires ⊆ NC 1`
   [AllenderKoucky2010].
2. **Pure and threshold downward self-reducibility and amplification (`PureDownwardSelfReducible`,
   `StronglyDownwardSelfReducible`, `Threshold.OracleOp`, `Threshold.DownwardSelfReducible`).**
   Iterating a single `O(n ^ (1 / 2))`-query pure self-reduction of adaptivity at most `2` yields
   `StronglyDownwardSelfReducible A id` with depth `O(1 / ε)`
   (`StronglyDownwardSelfReducible.of_sqrt_step`, after [AllenderKoucky2010]). Inlining a
   polynomial-size constant-depth family into the `n ^ ε` self-reduction proves Allender–Koucký's
   amplification theorem [AllenderKoucky2010] both for wire count and gate count
   (`StronglyDownwardSelfReducible.exists_constDepthWires_le`,
   `StronglyDownwardSelfReducible.exists_constDepth_size_le`), as well as for threshold-oracle
   self-reductions (`Threshold.exists_totalFanIn_le_of_downwardSelfReducible`,
   `Threshold.exists_size_le_of_downwardSelfReducible`), together with their contrapositive lower
   bound amplifications against `TC0`, `TC0Wires`, and `ACC0`.
3. **Unconditional explicit self-reducible families and `TC⁰ ≠ NC¹` / `ACC⁰ ≠ NC¹` bridges.**
   Every binary-encoded identity word problem `groupWordLanguage enc` over a finite group lies in
   `NC 1` and satisfies `StronglyDownwardSelfReducible (groupWordLanguage enc) id`
   (`groupWordLanguage_mem_NC_one`, `stronglyDownwardSelfReducible_groupWordLanguage`, after
   [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11], using the language itself
   as oracle in place of a multi-bit product oracle). Instantiating at `Multiplicative (ZMod 2)`
   proves strong downward self-reducibility of `parity` (`stronglyDownwardSelfReducible_parity`,
   [AllenderKoucky2010]) and compresses `parity`'s threshold-circuit wire count unconditionally from
   `O(n ^ 2)` to `O(n ^ (1 + ε))` for every `ε > 0` (`Threshold.exists_parity_totalFanIn_rpow_le`).
   Instantiating at `Equiv.Perm (Fin 5)` gives the `S₅` word language `s5WordLanguage`
   [AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7], complete for `NC 1` via
   Barrington's theorem [Barrington1989], yielding Allender–Koucký's separation implications
   [AllenderKoucky2010]: a depth-independent `Ω(n ^ (1 + ε))` lower bound on `s5WordLanguage`
   implies `TC0 ≠ NC 1` (gate-count form), `TC0Wires ⊂ NC 1`, and `ACC0 ⊂ NC 1`.

**Model note.** All circuit classes (`AC0`, `ACC0`, `TC0`, `TC0Wires`, `NC 1`) and self-reductions
here are nonuniform, matching the nonuniform case of
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]. Note that `TC0` in
`CslibFrontier/Computability/Circuit/Boolean/TC0.lean` bounds only gate count (`ConstDepth`) and
permits unbounded gate fan-in and wire multiplicity (`LT⁰`), whereas `TC0Wires` enforces polynomial
wire count (`Circuit.totalFanIn`), matching Allender–Koucký's wire-count measure for `TC⁰`. In
`groupWordLanguage enc`, invalid `k`-bit blocks are decoded to `1 : G`, trailing `|w| % k` bits are
ignored, and inputs with `|w| < k` have empty block product `1` (hence are accepted).

## Main definitions

* `Cslib.Circuits.Boolean.ConstDepthWires`, `Cslib.Circuits.Boolean.TC0Wires`: constant-depth
  circuits with polynomially bounded gate and wire counts.
* `Cslib.Circuits.Boolean.PureDownwardSelfReducible`,
  `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible`: pure and strong downward self-reducibility
  [AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5].
* `Cslib.Circuits.Boolean.Threshold.OracleOp`,
  `Cslib.Circuits.Boolean.Threshold.oracleSignature`,
  `Cslib.Circuits.Boolean.Threshold.oracleInterpretation`,
  `Cslib.Circuits.Boolean.Threshold.DownwardSelfReducible`: threshold-circuit downward
  self-reducibility [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.groupWordLanguage`, `Cslib.Circuits.Boolean.encPermFive`,
  `Cslib.Circuits.Boolean.s5WordLanguage`: binary-encoded finite-group word languages and the `S₅`
  word language.

## Main results

* `Cslib.Circuits.Boolean.AC0_eq_constDepthWires`,
  `Cslib.Circuits.Boolean.AC0Mod_eq_constDepthWires`,
  `Cslib.Circuits.Boolean.TC0Wires_eq_constDepthWires_threshold`,
  `Cslib.Circuits.Boolean.ACC0_subset_TC0Wires`,
  `Cslib.Circuits.Boolean.TC0Wires_subset_NC_one`: wire-bounded class characterizations and
  inclusions [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.of_sqrt_step`: iterating an `O(√n)`-query
  pure self-reduction of adaptivity at most `2` gives strong downward self-reducibility of depth
  `O(1 / ε)` and linear gate/wire count.
* `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepthWires_le`,
  `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepth_size_le`:
  Allender–Koucký upper-bound compression to `O(s n · n ^ ε)` wires and gates [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.Threshold.exists_totalFanIn_le_of_downwardSelfReducible`,
  `Cslib.Circuits.Boolean.Threshold.exists_size_le_of_downwardSelfReducible`: amplification for
  bounded-depth threshold downward self-reductions.
* `Cslib.Circuits.Boolean.notMem_TC0_of_size_lower_bound`,
  `Cslib.Circuits.Boolean.notMem_TC0Wires_of_totalFanIn_lower_bound`,
  `Cslib.Circuits.Boolean.notMem_ACC0_of_totalFanIn_lower_bound`: contrapositive lower-bound
  amplification from `Ω(n ^ (1 + ε))` to class non-membership.
* `Cslib.Circuits.Boolean.groupWordLanguage_mem_NC_one`,
  `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_groupWordLanguage`: finite-group word
  problems lie in `NC 1` and are strongly downward self-reducible (after
  [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]).
* `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_parity`,
  `Cslib.Circuits.Boolean.parity_mem_TC0Wires`,
  `Cslib.Circuits.Boolean.Threshold.exists_parity_totalFanIn_rpow_le`: unconditional strong downward
  self-reducibility and `O(n ^ (1 + ε))` threshold wire bound for `parity` [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.s5WordLanguage_mem_NC_one`,
  `Cslib.Circuits.Boolean.s5WordLanguage_notMem_AC0`,
  `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_s5WordLanguage`,
  `Cslib.Circuits.Boolean.TC0_ne_NC_one_of_s5WordLanguage_size_lower_bound`,
  `Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound`,
  `Cslib.Circuits.Boolean.ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound`:
  Allender–Koucký separation bridges [AllenderKoucky2010] separating `TC⁰` (gate- and wire-bounded)
  and `ACC⁰` from `NC¹` from a single depth-independent `Ω(n ^ (1 + ε))` lower bound on
  `s5WordLanguage`.

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [D. A. M. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset Cslib.BranchingPrograms

/-! ### Wire-bounded constant-depth circuit classes -/

/-- **Wire-bounded constant-depth class**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: languages decided at every
input length by circuits over `I` of constant depth and polynomially bounded gate and wire counts.
-/
@[expose] def ConstDepthWires {σ : Signature} (I : Interpretation σ Bool) : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n}

/-- Every language in `ConstDepthWires I` belongs to `ConstDepth I`. -/
theorem ConstDepthWires.subset_constDepth {σ : Signature} {I : Interpretation σ Bool} :
    ConstDepthWires I ⊆ ConstDepth I :=
  fun _ ⟨d, s, hs, hC⟩ => ConstDepth.mem_iff.2
    ⟨d, s, hs, fun n => let ⟨C, hc, hd, hsz, _⟩ := hC n; ⟨C, hc, hd, hsz⟩⟩

/-- A meaning-preserving map of signatures embeds wire-bounded constant-depth classes. -/
theorem ConstDepthWires.mono {σ τ : Signature} (φ : σ.Hom τ)
    {I : Interpretation σ Bool} {J : Interpretation τ Bool} [φ.Preserves I J] :
    ConstDepthWires I ⊆ ConstDepthWires J := by
  rintro L ⟨d, s, hs, hC⟩
  refine ⟨d, s, hs, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz, hw⟩ := hC n
  exact ⟨C.mapOp φ, hc.mapOp, C.depth_mapOp.trans_le hd,
    C.size_mapOp.trans_le hsz, (C.totalFanIn_mapOp φ).trans_le hw⟩

/-- **Nonuniform `TC⁰` with polynomial wire count**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: constant-depth majority
circuits of polynomially bounded gate and wire count. -/
@[expose] def TC0Wires : Set (Language Bool) :=
  ConstDepthWires (Unbounded.extInterpretation majority)

/-- `TC0Wires ⊆ TC0`. -/
theorem TC0Wires_subset_TC0 : TC0Wires ⊆ TC0 :=
  ConstDepthWires.subset_constDepth

/-- `AC⁰` equals wire-bounded `AC⁰`: deduplicating each gate's inputs keeps depth and gate count
while bounding wire count by `C.size * (n + C.size)`. -/
theorem AC0_eq_constDepthWires : AC0 = ConstDepthWires Unbounded.interpretation := by
  refine Set.Subset.antisymm (fun L hL => ?_) ConstDepthWires.subset_constDepth
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨d, fun n => s n + s n * (n + s n), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz⟩ := hC n
  refine ⟨Unbounded.dedup C, fun x => (congrFun (Unbounded.eval_dedup C) x).trans (hc x),
    (Unbounded.depth_dedup_le C).trans hd, ?_, ?_⟩
  · rw [Unbounded.size_dedup]; beta_reduce; omega
  · have hw : (Unbounded.dedup C).totalFanIn ≤ C.size * (n + C.size) := by
      rw [Circuit.totalFanIn, Program.cost_eq_sum]
      calc ∑ k : Fin (Unbounded.dedup C).size,
            Unbounded.signature.Arity (((Unbounded.dedup C).program.lines k).op)
          ≤ ∑ _k : Fin (Unbounded.dedup C).size, (n + C.size) :=
            sum_le_sum fun k _ => Unbounded.arity_lines_dedup_le C k
        _ = C.size * (n + C.size) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Unbounded.size_dedup]
    have hmul : C.size * (n + C.size) ≤ s n * (n + s n) :=
      Nat.mul_le_mul hsz (Nat.add_le_add_left hsz n)
    beta_reduce
    omega

/-- Replacing a `MultOp` gate by one `MOD_q` gate with wire multiplicities reduced mod `q`. -/
private def modReduceOp (q : ℕ) : (op : Unbounded.MultOp) →
    Circuit Unbounded.extSignature (Unbounded.multSignature.Arity op) 1
  | .ac op => Circuit.oneGate (σ := Unbounded.extSignature) (.ac op) id
  | .gate _ mult => Circuit.oneGate (σ := Unbounded.extSignature) (.gate _)
      (Unbounded.expandIndex fun i => Unbounded.modMult q (mult i))

/-- `AC⁰[q]` equals wire-bounded `AC⁰[q]`: reducing each wire's multiplicity modulo `q` preserves
gate count and depth while bounding wire count by `C.size * max q 1 * (n + C.size)`. -/
theorem AC0Mod_eq_constDepthWires (q : ℕ) :
    AC0Mod q = ConstDepthWires (Unbounded.extInterpretation (modGate q)) := by
  refine Set.Subset.antisymm (fun L hL => ?_) ConstDepthWires.subset_constDepth
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨d, fun n => s n + s n * (max q 1 * (n + s n)), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz⟩ := hC n
  let D := (Unbounded.multCircuit C).simulate (modReduceOp q)
  have hcomp_op : ∀ op, (modReduceOp q op).Computes
      (Unbounded.extInterpretation (modGate q))
      (single (Unbounded.multInterpretation (Unbounded.modCount q) op)) := fun op x => by
    funext o
    rw [Subsingleton.elim o 0]
    cases op with
    | ac op => rfl
    | gate N mult =>
      simp only [modReduceOp, single_apply, Unbounded.multInterpretation_gate, Unbounded.modCount]
      change decide (BitString.weight (x ∘ Unbounded.expandIndex _) % q ≠ 0) = _
      rw [Unbounded.weight_comp_expandIndex, decide_eq_decide]
      exact Unbounded.multWeight_modMult_mod_ne_zero_iff q mult x
  have hDc : D.Computes (Unbounded.extInterpretation (modGate q)) (single (L.slice n)) :=
    fun x => by
    have he := Circuit.eval_simulate (Unbounded.multCircuit C) (modReduceOp q) hcomp_op
    have hm := Unbounded.eval_multCircuit (G := Unbounded.modCount q)
      (Unbounded.modGate_eq_modCount q) C
    exact (congrFun he x).trans ((congrFun hm x).trans (hc x))
  have hDd : D.depth ≤ d := by
    refine (Circuit.depth_simulate_le _ _).trans ?_
    refine ((Unbounded.multCircuit C).depthWith_le_mul_depth fun k => ?_).trans
      (by rw [one_mul]; exact (Unbounded.depth_multCircuit_le C).trans hd)
    cases ((Unbounded.multCircuit C).program.lines k).op <;>
      exact (Circuit.depth_oneGate _ _).le
  have hDsz : D.size = C.size := by
    rw [Circuit.size_simulate, Program.cost_eq_sum]
    have h1 : ∀ k, (modReduceOp q ((Unbounded.multCircuit C).program.lines k).op).size = 1 :=
      fun k => by cases ((Unbounded.multCircuit C).program.lines k).op <;> rfl
    rw [sum_congr rfl fun k _ => h1 k, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    exact Unbounded.size_multCircuit C
  have hDw : D.totalFanIn ≤ C.size * (max q 1 * (n + C.size)) := by
    rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum]
    refine (sum_le_sum (g := fun _ => max q 1 * (n + C.size)) fun k _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Unbounded.size_multCircuit])
    have har := Unbounded.arity_lines_multCircuit_le C k
    generalize ((Unbounded.multCircuit C).program.lines k).op = op at har
    cases op with
    | ac op =>
      have hw1 : (modReduceOp q (.ac op)).totalFanIn = op.arity :=
        Circuit.cost_program_oneGate (σ := Unbounded.extSignature) (.ac op) id _
      rw [hw1]
      exact har.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le zero_lt_one (le_max_right q 1)))
    | gate N mult =>
      have hw1 : (modReduceOp q (.gate N mult)).totalFanIn =
          ∑ i : Fin N, Unbounded.modMult q (mult i) :=
        Circuit.cost_program_oneGate (σ := Unbounded.extSignature) (.gate _) _ _
      rw [hw1]
      calc ∑ i : Fin N, Unbounded.modMult q (mult i)
          ≤ ∑ _i : Fin N, max q 1 := sum_le_sum fun i _ => Unbounded.modMult_le q _
        _ = max q 1 * N := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ max q 1 * (n + C.size) := Nat.mul_le_mul_left _ har
  refine ⟨D, hDc, hDd, ?_, ?_⟩
  · rw [hDsz]; beta_reduce; omega
  · have hmul : C.size * (max q 1 * (n + C.size)) ≤ s n * (max q 1 * (n + s n)) :=
      Nat.mul_le_mul hsz (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsz n))
    beta_reduce
    omega

/-- A constant circuit over any basis extending `Unbounded.signature` has zero wires. -/
theorem totalFanIn_constCircuit {τ : Signature} (φ : Unbounded.signature.Hom τ) {n : ℕ}
    (b : Bool) : (Unbounded.constCircuit (n := n) φ b).totalFanIn = 0 := by
  cases b
  · rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
      Circuit.cost_program_oneGate]
  · rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
      Circuit.cost_program_oneGate]

/-- `Threshold.majorityCircuit op` uses at most `2 * op.arity + 2` wires. -/
theorem totalFanIn_majorityCircuit_le (op : Threshold.Op) :
    (Threshold.majorityCircuit op).totalFanIn ≤ 2 * op.arity + 2 := by
  cases op with
  | not =>
    change (Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) id).program.cost
      Unbounded.extSignature.Arity ≤ 4
    rw [Circuit.cost_program_oneGate]
    decide
  | threshold m j =>
    dsimp only [Threshold.majorityCircuit, thresholdCircuitOfMajority, padCircuit,
      Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
      Circuit.cost_program_append, Circuit.cost_program_wiring, Circuit.cost_program_wiring,
      Circuit.cost_program_oneGate]
    have h0t : (Unbounded.constCircuit Unbounded.toExt true (n := m)).program.cost
        Unbounded.extSignature.Arity = 0 := totalFanIn_constCircuit Unbounded.toExt true
    have h0f : (Unbounded.constCircuit Unbounded.toExt false (n := m)).program.cost
        Unbounded.extSignature.Arity = 0 := totalFanIn_constCircuit Unbounded.toExt false
    rw [h0t, h0f]
    change 0 + (0 + 0 + 0) + (m + (m + 2)) ≤ 2 * m + 2
    omega

/-- **`TC0Wires` equals wire-bounded threshold circuits**: majority gates are threshold gates of
the same arity, and `Th^m_j` is simulated in depth `2`, `3` gates, and `2 m + 2` wires. -/
theorem TC0Wires_eq_constDepthWires_threshold :
    TC0Wires = ConstDepthWires Threshold.interpretation := by
  refine Set.Subset.antisymm (ConstDepthWires.mono Threshold.ofMajority) ?_
  rintro L ⟨d, s, hs, hC⟩
  refine ⟨2 * d, fun n => 3 * s n + 2 * s n, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz, hw⟩ := hC n
  let D := C.simulate Threshold.majorityCircuit
  refine ⟨D, fun x => (congrFun (C.eval_simulate _ Threshold.computes_majorityCircuit) x).trans
    (hc x), ?_, ?_, ?_⟩
  · exact (C.depth_simulate_le _).trans
      ((C.depthWith_le_mul_depth fun k => Threshold.depth_majorityCircuit_le _).trans
        (Nat.mul_le_mul_left 2 hd))
  · have h1 : D.size ≤ 3 * C.size :=
      (C.size_simulate _).trans_le (C.program.cost_le_mul Threshold.size_majorityCircuit_le)
    beta_reduce; omega
  · have h1 : D.totalFanIn ≤ 2 * C.totalFanIn + 2 * C.size := by
      rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum]
      calc ∑ k, (Threshold.majorityCircuit (C.program.lines k).op).totalFanIn
          ≤ ∑ k, (2 * (C.program.lines k).op.arity + 2) :=
            sum_le_sum fun k _ => totalFanIn_majorityCircuit_le _
        _ = 2 * C.totalFanIn + 2 * C.size := by
            rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
              Circuit.totalFanIn, Program.cost_eq_sum, mul_comm C.size 2]
    beta_reduce; omega

/-- **`ACC⁰ ⊆ TC0Wires`** [AllenderKoucky2010]: simulating each multiplicity-reduced `MOD_q` gate
on `K` wires by threshold gates keeps both gate count and wire count polynomial. -/
theorem ACC0_subset_TC0Wires : ACC0 ⊆ TC0Wires := by
  rw [TC0Wires_eq_constDepthWires_threshold]
  refine Set.iUnion₂_subset fun q hq L hL => ?_
  rw [AC0Mod_eq_constDepthWires q] at hL
  obtain ⟨d, s, hs, hC⟩ := hL
  -- Replace each `MOD_q` gate of arity `m` by disjunction over `r ≤ m` (`r % q ≠ 0`) of
  -- `Th^m_r ∧ ¬ Th^m_{r + 1}` in `Threshold.signature`: depth ≤ 4, gates ≤ 4 m + 2,
  -- wires ≤ 2 m ^ 2 + 4 m.
  let exactCircuit (m r : ℕ) : Circuit Threshold.signature m 1 :=
    Unbounded.binCircuit Threshold.ofUnbounded (.and 2) rfl
      (Circuit.oneGate (σ := Threshold.signature) (.threshold m r) id)
      (Unbounded.notCircuit Threshold.ofUnbounded
        (Circuit.oneGate (σ := Threshold.signature) (.threshold m (r + 1)) id))
  let modImpl : (op : Unbounded.ExtOp) → Circuit Threshold.signature op.arity 1
    | .ac op =>
      (Circuit.oneGate (σ := Unbounded.signature) op id).mapOp Threshold.ofUnbounded
    | .gate m =>
      (Circuit.oneGate (σ := Threshold.signature) (.threshold (m + 1) 1) id).comp
        (Circuit.pi fun r : Fin (m + 1) =>
          if r.val % q ≠ 0 then exactCircuit m r.val
          else Unbounded.constCircuit Threshold.ofUnbounded false)
  have hcomp_op : ∀ op, (modImpl op).Computes Threshold.interpretation
      (single (Unbounded.extInterpretation (modGate q) op)) := fun op x => by
    funext o
    rw [Subsingleton.elim o 0]
    cases op with
    | ac op =>
      dsimp only [modImpl]
      rw [Circuit.eval_mapOp (I := Unbounded.interpretation)]
      rfl
    | gate m =>
      simp only [modImpl, exactCircuit, circuit_simps, Threshold.interpretation_threshold,
        threshold_one_right, id_eq, single_apply, Unbounded.extInterpretation_gate,
        Unbounded.modGate_eq_modCount, Unbounded.modCount]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨r, hr⟩
        split_ifs at hr with hmod
        · have hr' : r.val ≤ BitString.weight x ∧ BitString.weight x < r.val + 1 := by
            simpa only [exactCircuit, Unbounded.eval_binCircuit_and, Unbounded.eval_notCircuit,
              Circuit.eval_oneGate, Threshold.interpretation_threshold, id_eq, Bool.and_eq_true,
              Bool.not_eq_true', threshold_apply, decide_eq_true_eq, decide_eq_false_iff_not,
              not_le] using hr
          have hw : BitString.weight x = r.val := le_antisymm (Nat.le_of_lt_succ hr'.2) hr'.1
          rwa [hw]
        · simp only [Unbounded.eval_constCircuit, Bool.false_eq_true] at hr
      · intro hmod
        have hw := BitString.weight_le_length x
        refine ⟨⟨BitString.weight x, Nat.lt_succ_of_le hw⟩, ?_⟩
        rw [ite_eq_left hmod]
        simp only [Unbounded.eval_binCircuit_and, Unbounded.eval_notCircuit,
          Circuit.eval_oneGate, Threshold.interpretation_threshold, id_eq, Bool.and_eq_true,
          Bool.not_eq_true', threshold_apply, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
        exact ⟨le_rfl, Nat.lt_succ_self _⟩
  have hdepth_op : ∀ op, (modImpl op).depth ≤ 4 := fun op => by
    cases op with
    | ac op => simp only [modImpl, Circuit.depth_mapOp, Circuit.depth_oneGate]; decide
    | gate m =>
      dsimp only [modImpl]
      refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_oneGate]
      have hpi : (Circuit.pi fun r : Fin (m + 1) =>
          if r.val % q ≠ 0 then exactCircuit m r.val
          else Unbounded.constCircuit Threshold.ofUnbounded false).depth ≤ 3 :=
        Circuit.depth_pi_le _ fun r => by
          split_ifs
          · dsimp only [exactCircuit]; circuit_bound
          · exact (Unbounded.depth_constCircuit_le false).trans (by decide)
      omega
  have hsize_op : ∀ op, (modImpl op).size ≤ 4 * op.arity + 5 := fun op => by
    cases op with
    | ac op => simp only [modImpl, Circuit.size_mapOp, Circuit.size_oneGate]; omega
    | gate m =>
      dsimp only [modImpl]
      rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
      have hsum : (∑ r : Fin (m + 1), (if r.val % q ≠ 0 then exactCircuit m r.val
          else Unbounded.constCircuit Threshold.ofUnbounded false).size) ≤ 4 * (m + 1) := by
        refine (sum_le_sum (g := fun _ => 4) fun r _ => ?_).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
        split_ifs
        · simp only [exactCircuit, Unbounded.size_binCircuit, Unbounded.size_notCircuit,
            Circuit.size_oneGate, le_rfl]
        · rw [Unbounded.size_constCircuit]; decide
      exact (Nat.add_le_add_right hsum 1).trans (by change 4 * (m + 1) + 1 ≤ 4 * m + 5; omega)
  have hwire_op : ∀ op, (modImpl op).totalFanIn ≤ 2 * op.arity ^ 2 + 6 * op.arity + 4 :=
    fun op => by
    cases op with
    | ac op =>
      have hw : (modImpl (.ac op)).totalFanIn = op.arity := by
        dsimp only [modImpl]
        rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn, Circuit.cost_program_oneGate]
      rw [hw]
      change op.arity ≤ 2 * op.arity ^ 2 + 6 * op.arity + 4
      nlinarith
    | gate m =>
      dsimp only [modImpl, Circuit.totalFanIn]
      rw [Circuit.cost_program_comp, Circuit.cost_program_pi, Circuit.cost_program_oneGate]
      have hex_w : ∀ r : ℕ, (exactCircuit m r).totalFanIn = 2 * m + 3 := fun r => by
        dsimp only [exactCircuit, Unbounded.binCircuit, Unbounded.notCircuit, Circuit.totalFanIn]
        rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
          Circuit.cost_program_oneGate, Circuit.cost_program_oneGate]
        have hnot : ((Circuit.oneGate (σ := Unbounded.signature) .not fun _ => (0 : Fin 1)).mapOp
            Threshold.ofUnbounded).program.cost Threshold.signature.Arity = 1 := by
          change ((Circuit.oneGate (σ := Unbounded.signature) .not
            fun _ => (0 : Fin 1)).mapOp Threshold.ofUnbounded).totalFanIn = 1
          rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
            Circuit.cost_program_oneGate (σ := Unbounded.signature)]
        have hand : ((Circuit.oneGate (σ := Unbounded.signature) (.and 2)
            fun a => Fin.cast rfl a).mapOp Threshold.ofUnbounded).program.cost
            Threshold.signature.Arity = 2 := by
          change ((Circuit.oneGate (σ := Unbounded.signature) (.and 2)
            fun a => Fin.cast rfl a).mapOp Threshold.ofUnbounded).totalFanIn = 2
          rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
            Circuit.cost_program_oneGate (σ := Unbounded.signature)]
        rw [hnot, hand]
        change m + (m + 1) + 2 = 2 * m + 3
        omega
      have hsum : (∑ r : Fin (m + 1), (if r.val % q ≠ 0 then exactCircuit m r.val
          else Unbounded.constCircuit Threshold.ofUnbounded false).program.cost
            Threshold.signature.Arity) ≤ (m + 1) * (2 * m + 3) := by
        refine (sum_le_sum (g := fun _ => 2 * m + 3) fun r _ => ?_).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
        change (if r.val % q ≠ 0 then exactCircuit m r.val
          else Unbounded.constCircuit Threshold.ofUnbounded false).totalFanIn ≤ 2 * m + 3
        split_ifs
        · exact (hex_w r.val).le
        · exact (totalFanIn_constCircuit Threshold.ofUnbounded (n := m) false).le.trans
            (Nat.zero_le _)
      exact (Nat.add_le_add_right hsum (m + 1)).trans
        (by change (m + 1) * (2 * m + 3) + (m + 1) ≤ 2 * m ^ 2 + 6 * m + 4; nlinarith)
  refine ⟨4 * d, fun n => s n * (2 * s n ^ 2 + 6 * s n + 5), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz, hw⟩ := hC n
  have hfan := Program.fanInAtMost_iff.1 C.fanInAtMost_totalFanIn
  let D := C.simulate modImpl
  refine ⟨D, fun x => (congrFun (C.eval_simulate _ hcomp_op) x).trans (hc x), ?_, ?_, ?_⟩
  · exact (C.depth_simulate_le _).trans
      ((C.depthWith_le_mul_depth fun k => hdepth_op _).trans (Nat.mul_le_mul_left 4 hd))
  · rw [Circuit.size_simulate, Program.cost_eq_sum]
    refine (sum_le_sum (g := fun _ => 2 * s n ^ 2 + 6 * s n + 5) fun k _ => ?_).trans
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hsz)
    have hk : ((C.program.lines k).op).arity ≤ s n := (hfan k).trans hw
    exact (hsize_op _).trans (by nlinarith)
  · rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum]
    refine (sum_le_sum (g := fun _ => 2 * s n ^ 2 + 6 * s n + 5) fun k _ => ?_).trans
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hsz)
    have hk : ((C.program.lines k).op).arity ≤ s n := (hfan k).trans hw
    exact (hwire_op _).trans (by nlinarith)

/-- **`TC0Wires ⊆ NC¹`** [AllenderKoucky2010]: bounding the total wire count bounds every gate's
fan-in, so carry-save threshold simulation places `TC0Wires` in `NC 1`. -/
theorem TC0Wires_subset_NC_one : TC0Wires ⊆ NC 1 := by
  rintro L ⟨d, s, hs, hC⟩
  refine mem_NC_succ_of_majority_fanInAtMost (i := 0) (c := d) hs hs fun n => ?_
  obtain ⟨C, hc, hd, hsz, hw⟩ := hC n
  exact ⟨C, hc, by simpa only [pow_zero, mul_one] using hd, hsz, C.fanInAtMost_totalFanIn.mono hw⟩

/-! ### Pure and strong downward self-reducibility -/

/-- **Pure downward self-reducibility**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: eventually at every input
length `n`, `m n < n` and `A.slice n` is computed by a De Morgan oracle circuit
`C : Circuit oracleSignature n 1` querying `A` on inputs of length at most `m n`, with depth at
most `d`, at most `s n` gates, and at most `s n` wires. -/
@[expose] def PureDownwardSelfReducible (A : Language Bool) (m s : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ᶠ n in atTop, m n < n ∧ ∃ C : Circuit oracleSignature n 1,
    C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
    C.depth ≤ d ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n ∧ C.QueryArityAtMost (m n)

/-- **Strong downward self-reducibility** with size envelope `s` [AllenderKoucky2010]: there exist
`ε₀ > 0` and `a : ℕ` such that for every `ε` with `0 < ε ≤ ε₀`, some constant `c : ℕ` yields a pure
downward self-reduction of `A` to query length `⌊(n : ℝ) ^ ε⌋₊` of depth at most `⌈(a : ℝ) / ε⌉₊`
and gate and wire counts at most `c * s n`. -/
@[expose] def StronglyDownwardSelfReducible (A : Language Bool) (s : ℕ → ℕ) : Prop :=
  ∃ (ε₀ : ℝ) (a : ℕ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ c : ℕ, PureDownwardSelfReducible A (fun n => ⌊(n : ℝ) ^ ε⌋₊) (fun n => c * s n) ⌈(a : ℝ) / ε⌉₊

/-- Subadditivity of weighted wire depths in the operation cost. -/
private theorem wireDepthsWith_add_le {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (c₁ c₂ : σ.Op → ℕ) (w : Wire n g) :
    p.wireDepthsWith (fun op => c₁ op + c₂ op) w ≤
      p.wireDepthsWith c₁ w + p.wireDepthsWith c₂ w := by
  induction p with
  | empty => cases w with
    | input _ => exact le_rfl
    | gate j => exact j.elim0
  | gate q line ih =>
    refine Wire.lastCases ?_ (fun w => ?_) w
    · simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
        Line.depthWith_eq_sup]
      have hsup : (univ.sup fun a => q.wireDepthsWith (fun op => c₁ op + c₂ op) (line.wires a)) ≤
          (univ.sup fun a => q.wireDepthsWith c₁ (line.wires a)) +
            (univ.sup fun a => q.wireDepthsWith c₂ (line.wires a)) :=
        Finset.sup_le fun a ha => (ih (line.wires a)).trans
          (Nat.add_le_add
            (Finset.le_sup (f := fun b => q.wireDepthsWith c₁ (line.wires b)) ha)
            (Finset.le_sup (f := fun b => q.wireDepthsWith c₂ (line.wires b)) ha))
      omega
    · simp only [Program.wireDepthsWith_gate_castSucc]
      exact ih w

/-- Subadditivity of `Circuit.depthWith` in the operation cost. -/
theorem depthWith_add_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (c₁ c₂ : σ.Op → ℕ) :
    c.depthWith (fun op => c₁ op + c₂ op) ≤ c.depthWith c₁ + c.depthWith c₂ :=
  (c.depthWith_le_iff _).2 fun j =>
    (wireDepthsWith_add_le c.program c₁ c₂ (c.outputs j)).trans
      (Nat.add_le_add (c.wireDepthsWith_outputs_le_depthWith c₁ j)
        (c.wireDepthsWith_outputs_le_depthWith c₂ j))

/-- Scaling `Circuit.depthWith` by a constant factor. -/
theorem depthWith_const_mul_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (k : ℕ) (cost : σ.Op → ℕ) :
    c.depthWith (fun op => k * cost op) ≤ k * c.depthWith cost := by
  have hw : ∀ {g : ℕ} (p : Program σ n g) (w : Wire n g),
      p.wireDepthsWith (fun op => k * cost op) w ≤ k * p.wireDepthsWith cost w := by
    intro g p
    induction p with
    | empty => intro w; cases w with
      | input _ => simp only [Program.wireDepthsWith_input, mul_zero, le_rfl]
      | gate j => exact j.elim0
    | gate q line ih =>
      intro w
      refine Wire.lastCases ?_ (fun w => ?_) w
      · simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
          Line.depthWith_eq_sup, mul_add]
        refine Nat.add_le_add ?_ le_rfl
        refine Finset.sup_le fun a ha => (ih (line.wires a)).trans (Nat.mul_le_mul_left k ?_)
        exact Finset.le_sup (f := fun b => q.wireDepthsWith cost (line.wires b)) ha
      · simp only [Program.wireDepthsWith_gate_castSucc]; exact ih w
  exact (c.depthWith_le_iff _).2 fun j => (hw c.program (c.outputs j)).trans
    (Nat.mul_le_mul_left k (c.wireDepthsWith_outputs_le_depthWith cost j))

/-- Query-arity bound preserved when replacing each oracle gate by an oracle circuit. -/
private theorem queryArityAtMost_simulate {n m ℓ : ℕ} (c : Circuit oracleSignature n m)
    (impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1)
    (h : ∀ k : Fin c.size, (impl (c.program.lines k).op).QueryArityAtMost ℓ) :
    (c.simulate impl).QueryArityAtMost ℓ := by
  have hprog : ∀ {g : ℕ} (p : Program oracleSignature n g)
      (hp : ∀ k : Fin g, (impl (p.lines k).op).QueryArityAtMost ℓ),
      (p.simulateProgram impl).QueryArityAtMost ℓ := by
    intro g p
    induction p with
    | empty => intro _; trivial
    | @gate g q line ih =>
      intro hp
      refine (ih fun k => ?_).append ?_
      · have hk := hp k.castSucc
        rw [Program.lines_gate_castSucc, Line.mapWires_op] at hk
        exact hk
      · have hl := hp (Fin.last g)
        rw [Program.lines_gate_last, Line.mapWires_op] at hl
        exact hl
  exact hprog c.program h

/-- **Iterating a square-root pure self-reduction** (after [AllenderKoucky2010]): if a single pure
downward self-reduction of depth at most `d₀`, oracle adaptivity at most `2`, linear gate and wire
count `c₀ n`, and query length at most `a₀ √n` holds at all large lengths, composing it `r` times
gives `StronglyDownwardSelfReducible A id` with depth `O(1 / ε)` and linear gate and wire count for
every `0 < ε ≤ 1 / 2`. -/
theorem StronglyDownwardSelfReducible.of_sqrt_step {A : Language Bool} {a₀ c₀ d₀ : ℕ}
    (hstep : ∀ᶠ n in atTop, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ d₀ ∧ C.depthWith OracleOp.queryWeight ≤ 2 ∧
      C.size ≤ c₀ * n ∧ C.totalFanIn ≤ c₀ * n ∧ C.QueryArityAtMost (a₀ * Nat.sqrt n)) :
    StronglyDownwardSelfReducible A id := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hstep
  -- Set uniform positive constants and build a family valid at ALL `n : ℕ` by using minimal
  -- De Morgan circuits below `max N₀ 1`.
  let a₁ := max a₀ 1
  let d₁ := max d₀ 1
  let N₁ := max N₀ 1
  choose baseD hbaseD_comp hbaseD_sz using fun q =>
    exists_computes_size_eq_complexity (I := interpretation) (f := single (A.slice q))
  let baseOracle (q : ℕ) : Circuit oracleSignature q 1 := (baseD q).mapOp toOracle
  let Bsz : ℕ := (Finset.range N₁).sup fun q => 2 * (baseOracle q).size + 1
  let Bdp : ℕ := (Finset.range N₁).sup fun q => (baseOracle q).depth
  let D₀ := max d₁ Bdp
  let C₀ := max c₀ Bsz + 1
  have hD₀_pos : 1 ≤ D₀ := (le_max_right d₀ 1).trans (le_max_left d₁ Bdp)
  have ha₁_pos : 1 ≤ a₁ := le_max_right a₀ 1
  have hsmall : ∀ {n K c' : ℕ}, ¬ N₁ ≤ n → 1 ≤ K → C₀ ≤ c' * max n 1 →
      ∃ C : Circuit oracleSignature n 1,
        C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
        C.depth ≤ K * D₀ ∧ C.size ≤ c' * max n 1 ∧ C.totalFanIn ≤ c' * max n 1 ∧
        ∀ ℓ : ℕ, C.QueryArityAtMost ℓ := by
    intro n K c' hn hK hc'
    have hmem : n ∈ Finset.range N₁ := mem_range.2 (not_le.1 hn)
    have hBsz : 2 * (baseOracle n).size + 1 ≤ C₀ :=
      (le_sup (f := fun q => 2 * (baseOracle q).size + 1) hmem).trans
        ((le_max_right c₀ Bsz).trans (Nat.le_succ _))
    have hBdp : (baseOracle n).depth ≤ D₀ :=
      (le_sup (f := fun q => (baseOracle q).depth) hmem).trans (le_max_right d₁ Bdp)
    have hw_le : (baseOracle n).totalFanIn ≤ 2 * (baseOracle n).size := by
      rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn]
      exact (baseD n).program.cost_le_mul Boolean.arity_le_two
    exact ⟨baseOracle n, (hbaseD_comp n).mapOp,
      hBdp.trans (Nat.le_mul_of_pos_left D₀ hK),
      by omega, by omega, fun _ => Circuit.queryArityAtMost_mapOp_toOracle (baseD n)⟩
  -- Construct `r`-fold iterated family `iter r n` for every `r : ℕ` and every `n ≥ 1`.
  have hiter : ∀ r : ℕ, ∃ c_r : ℕ, ∀ n : ℕ, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ (2 ^ (r + 1) - 1) * D₀ ∧
      C.size ≤ c_r * max n 1 ∧
      C.totalFanIn ≤ c_r * max n 1 ∧
      (∀ ℓ : ℕ, (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) *
        (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤ ℓ → C.QueryArityAtMost ℓ) := by
    intro r
    induction r with
    | zero =>
      refine ⟨C₀, fun n => ?_⟩
      by_cases hn : N₁ ≤ n
      · obtain ⟨C, hc, hd, -, hsz, hw, hq⟩ := hN₀ n ((le_max_left N₀ 1).trans hn)
        have hn1 : max n 1 = n := max_eq_left ((le_max_right N₀ 1).trans hn)
        have hc₀ : c₀ ≤ C₀ := (le_max_left c₀ Bsz).trans (Nat.le_succ _)
        refine ⟨C, hc, ?_, ?_, ?_, fun ℓ hℓ => hq.mono ?_⟩
        · simpa only [zero_add, pow_one, show 2 - 1 = 1 by decide, one_mul] using
            hd.trans ((le_max_left d₀ 1).trans (le_max_left d₁ Bdp))
        · rw [hn1]; exact hsz.trans (Nat.mul_le_mul_right n hc₀)
        · rw [hn1]; exact hw.trans (Nat.mul_le_mul_right n hc₀)
        · have hsq : (a₀ * Nat.sqrt n : ℝ) ≤
              (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ 0) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ 1) := by
            rw [pow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, pow_one,
              ← Real.sqrt_eq_rpow]
            have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
              Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
            exact mul_le_mul (Nat.cast_le.2 (le_max_left a₀ 1)) h1
              (Nat.cast_nonneg _) (by positivity)
          exact_mod_cast hsq.trans hℓ
      · obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hsmall hn le_rfl
          (Nat.le_mul_of_pos_right C₀ (lt_of_lt_of_le zero_lt_one (le_max_right n 1)))
        exact ⟨C, hc, hd, hsz, hw, fun ℓ _ => hq ℓ⟩
    | succ r ih =>
      obtain ⟨c_r, hcr⟩ := ih
      choose subC hsub_c hsub_d hsub_sz hsub_w hsub_q using hcr
      let impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1
        | .base op => Circuit.oneGate (σ := oracleSignature) (.base op) id
        | .query q => subC q
      refine ⟨C₀ * (2 * c_r + 2), fun n => ?_⟩
      by_cases hn : N₁ ≤ n
      · obtain ⟨C, hc, hd, hadapt, hsz, hw, hq⟩ := hN₀ n ((le_max_left N₀ 1).trans hn)
        have hn1 : max n 1 = n := max_eq_left ((le_max_right N₀ 1).trans hn)
        have hc₀ : c₀ ≤ C₀ := (le_max_left c₀ Bsz).trans (Nat.le_succ _)
        let D := C.simulate impl
        have hDc : D.Computes (oracleInterpretation A) (single (A.slice n)) := fun x => by
          have he := C.eval_simulate (I := oracleInterpretation A) (J := oracleInterpretation A)
            impl fun op => by
              cases op with
              | base op => intro y; funext o; rw [Subsingleton.elim o 0]; rfl
              | query q => exact hsub_c q
          exact (congrFun he x).trans (hc x)
        have hDd : D.depth ≤ (2 ^ (r + 2) - 1) * D₀ := by
          let K := (2 ^ (r + 1) - 1) * D₀
          have hop : ∀ op : OracleOp, (impl op).depth ≤
              (1 : OracleOp → ℕ) op + K * op.queryWeight := fun op => by
            cases op with
            | base op =>
              simp only [impl, Circuit.depth_oneGate, Pi.one_apply, OracleOp.queryWeight_base,
                mul_zero, add_zero, le_rfl]
            | query q =>
              simp only [impl, Pi.one_apply, OracleOp.queryWeight_query, mul_one]
              exact (hsub_d q).trans (Nat.le_add_left _ 1)
          have hmono : C.depthWith (fun op : OracleOp => (impl op).depth) ≤
              C.depthWith (fun op : OracleOp => (1 : OracleOp → ℕ) op + K * op.queryWeight) :=
            (C.depthWith_le_iff _).2 fun o =>
              (Program.wireDepthsWith_mono hop C.program (C.outputs o)).trans
                (C.wireDepthsWith_outputs_le_depthWith _ o)
          have h1 : D.depth ≤ C.depth + K * C.depthWith OracleOp.queryWeight :=
            calc D.depth
                ≤ C.depthWith (fun op : OracleOp => (impl op).depth) := C.depth_simulate_le impl
              _ ≤ C.depthWith (fun op : OracleOp => (1 : OracleOp → ℕ) op + K * op.queryWeight) :=
                  hmono
              _ ≤ C.depthWith 1 + C.depthWith (fun op : OracleOp => K * op.queryWeight) :=
                  depthWith_add_le C 1 _
              _ ≤ C.depth + K * C.depthWith OracleOp.queryWeight :=
                  Nat.add_le_add (Circuit.depthWith_one C).le (depthWith_const_mul_le C K _)
          have hd' : C.depth ≤ D₀ := hd.trans ((le_max_left d₀ 1).trans (le_max_left d₁ Bdp))
          have h2pow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
          calc D.depth ≤ D₀ + K * 2 := h1.trans (Nat.add_le_add hd' (Nat.mul_le_mul_left K hadapt))
            _ = (1 + 2 * (2 ^ (r + 1) - 1)) * D₀ := by dsimp only [K]; ring
            _ = (2 ^ (r + 2) - 1) * D₀ := by
                congr 1
                rw [pow_succ 2 (r + 1)]
                omega
        have hDsz : D.size ≤ C₀ * (2 * c_r + 2) * max n 1 := by
          rw [hn1, Circuit.size_simulate, Program.cost_eq_sum]
          have hline : ∀ k, (impl (C.program.lines k).op).size ≤
              (c_r + 1) + c_r * (C.program.lines k).op.arity := fun k => by
            cases (C.program.lines k).op with
            | base op => simp only [impl, Circuit.size_oneGate]; omega
            | query q =>
              rcases q.eq_zero_or_pos with rfl | hqpos
              · exact (hsub_sz 0).trans (by simp only [max_eq_right zero_le_one, mul_one]; omega)
              · exact (hsub_sz q).trans
                  (by rw [max_eq_left hqpos]; exact Nat.le_add_left (c_r * q) (c_r + 1))
          calc ∑ k, (impl (C.program.lines k).op).size
              ≤ ∑ k, ((c_r + 1) + c_r * (C.program.lines k).op.arity) :=
                sum_le_sum fun k _ => hline k
            _ = (c_r + 1) * C.size + c_r * C.totalFanIn := by
                rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
                  mul_comm C.size, ← mul_sum, Circuit.totalFanIn, Program.cost_eq_sum]
            _ ≤ (c_r + 1) * (C₀ * n) + c_r * (C₀ * n) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (hsz.trans (Nat.mul_le_mul_right n hc₀)))
                  (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_right n hc₀)))
            _ ≤ C₀ * (2 * c_r + 2) * n := by ring_nf; omega
        have hDw : D.totalFanIn ≤ C₀ * (2 * c_r + 2) * max n 1 := by
          rw [hn1, Circuit.totalFanIn_simulate, Program.cost_eq_sum]
          have hline : ∀ k, (impl (C.program.lines k).op).totalFanIn ≤
              c_r + (c_r + 1) * (C.program.lines k).op.arity := fun k => by
            cases (C.program.lines k).op with
            | base op =>
              have hw1 : (impl (.base op)).totalFanIn = signature.Arity op :=
                Circuit.cost_program_oneGate (σ := oracleSignature) (.base op) id _
              rw [hw1]
              change signature.Arity op ≤ c_r + (c_r + 1) * signature.Arity op
              nlinarith
            | query q =>
              rcases q.eq_zero_or_pos with rfl | hqpos
              · exact (hsub_w 0).trans (by simp only [max_eq_right zero_le_one, mul_one]; omega)
              · have := hsub_w q
                rw [max_eq_left hqpos] at this
                change (subC q).totalFanIn ≤ c_r + (c_r + 1) * q
                nlinarith
          calc ∑ k, (impl (C.program.lines k).op).totalFanIn
              ≤ ∑ k, (c_r + (c_r + 1) * (C.program.lines k).op.arity) :=
                sum_le_sum fun k _ => hline k
            _ = c_r * C.size + (c_r + 1) * C.totalFanIn := by
                rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
                  mul_comm C.size, ← mul_sum, Circuit.totalFanIn, Program.cost_eq_sum]
            _ ≤ c_r * (C₀ * n) + (c_r + 1) * (C₀ * n) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (hsz.trans (Nat.mul_le_mul_right n hc₀)))
                  (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_right n hc₀)))
            _ ≤ C₀ * (2 * c_r + 2) * n := by ring_nf; omega
        have hDq : ∀ ℓ : ℕ, (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ (r + 1)) *
            (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 2)) ≤ ℓ → D.QueryArityAtMost ℓ := by
          intro ℓ hℓ
          refine queryArityAtMost_simulate C impl fun k => ?_
          have hqk := Program.queryArityAtMost_iff.1 hq k
          generalize (C.program.lines k).op = op at hqk
          cases op with
          | base op =>
            simp only [impl, Circuit.queryArityAtMost_oneGate, OracleOp.queryArity_base,
              Nat.zero_le]
          | query q =>
            simp only [OracleOp.queryArity_query] at hqk
            refine hsub_q q ℓ (le_trans ?_ hℓ)
            have hq_le : (q : ℝ) ≤ (a₁ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow]
              have h1 : (q : ℝ) ≤ (a₀ : ℝ) * (Nat.sqrt n : ℝ) := by exact_mod_cast hqk
              have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
                Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
              exact h1.trans (mul_le_mul (Nat.cast_le.2 (le_max_left a₀ 1)) h2
                (Nat.cast_nonneg _) (by positivity))
            have hexp_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
            have hexp_eq : 2 - (1 / 2 : ℝ) ^ r + (1 / 2 : ℝ) ^ (r + 1) =
                2 - (1 / 2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
            calc (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) * (q : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1))
                ≤ (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) *
                    ((a₁ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) ^ (r + 1)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le hexp_pos) (by positivity)
              _ = (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ (r + 1)) *
                    (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 2)) := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    ← Real.rpow_mul (Nat.cast_nonneg n), ← pow_succ' (1 / 2 : ℝ) (r + 1),
                    ← mul_assoc, ← Real.rpow_add (Nat.cast_pos.2 ha₁_pos), hexp_eq]
        exact ⟨D, hDc, hDd, hDsz, hDw, hDq⟩
      · have h1pow : 1 ≤ 2 ^ (r + 2) - 1 := by
          have : 4 ≤ 2 ^ (r + 2) := by
            rw [pow_add]; exact Nat.le_mul_of_pos_left 4 (Nat.two_pow_pos r)
          omega
        have hC₀_le : C₀ ≤ C₀ * (2 * c_r + 2) * max n 1 :=
          (Nat.le_mul_of_pos_right C₀ (by omega)).trans
            (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le zero_lt_one (le_max_right n 1)))
        obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hsmall hn h1pow hC₀_le
        exact ⟨C, hc, hd, hsz, hw, fun ℓ _ => hq ℓ⟩
  -- Instantiate `hiter` at `r` chosen so `(1 / 2) ^ (r + 1) < ε` and `2 ^ (r + 1) ≤ 4 / ε`.
  refine ⟨1 / 2, 4 * D₀, by norm_num, fun ε hε hε_half => ?_⟩
  -- Choose `r := Nat.log 2 ⌈1 / ε⌉₊`, so `2 ^ r ≤ ⌈1 / ε⌉₊ < 2 ^ (r + 1)`.
  let M := ⌈1 / ε⌉₊
  have hM_ge : 2 ≤ M := by
    have : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  let r := Nat.log 2 M
  have hr_lo : (1 / 2 : ℝ) ^ (r + 1) < ε := by
    have hlt : M < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two M
    have hinv : 1 / ε < (2 : ℝ) ^ (r + 1) :=
      (Nat.le_ceil (1 / ε)).trans_lt (by exact_mod_cast hlt)
    rw [one_div_pow, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 hinv
    linarith
  have hr_hi : ((2 ^ (r + 1) - 1) * D₀ : ℕ) ≤ ⌈((4 * D₀ : ℕ) : ℝ) / ε⌉₊ := by
    have hle : 2 ^ r ≤ M := Nat.pow_log_le_self 2 (by omega)
    have hM_le : (M : ℝ) ≤ 1 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h2r : (2 : ℝ) ^ (r + 1) ≤ 4 / ε := by
      have hcast : (2 : ℝ) ^ r ≤ M := by exact_mod_cast hle
      calc (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ']
        _ ≤ 2 * (1 / ε + 1) := by linarith
        _ ≤ 4 * (1 / ε) := by linarith
        _ = 4 / ε := by ring
    have hprod : (((2 ^ (r + 1) - 1) * D₀ : ℕ) : ℝ) ≤ ((4 * D₀ : ℕ) : ℝ) / ε := by
      have hsub : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
        exact_mod_cast Nat.sub_le (2 ^ (r + 1)) 1
      calc (((2 ^ (r + 1) - 1) * D₀ : ℕ) : ℝ)
          = ((2 ^ (r + 1) - 1 : ℕ) : ℝ) * D₀ := Nat.cast_mul _ _
        _ ≤ (4 / ε) * D₀ := mul_le_mul_of_nonneg_right (hsub.trans h2r) (Nat.cast_nonneg D₀)
        _ = ((4 * D₀ : ℕ) : ℝ) / ε := by push_cast; ring
    exact_mod_cast hprod.trans (Nat.le_ceil _)
  obtain ⟨c_r, hcr⟩ := hiter r
  refine ⟨c_r, ?_⟩
  have hδ : 0 < ε - (1 / 2 : ℝ) ^ (r + 1) := sub_pos.2 hr_lo
  have htend1 := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have htend2 := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, htend1.eventually_ge_atTop (2 * (a₁ : ℝ) ^ 2),
    htend2.eventually_ge_atTop 2] with n hn2 hgrow hge2
  refine ⟨?_, ?_⟩
  · -- `⌊(n : ℝ) ^ ε⌋₊ < n` for `n ≥ 2` and `ε ≤ 1 / 2 < 1`.
    have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlt : (n : ℝ) ^ ε < (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith)
    rw [Real.rpow_one] at hlt
    exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hlt
  · obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hcr n
    have hn1 : max n 1 = n := max_eq_left (by omega)
    have hsz' : C.size ≤ c_r * n := by rwa [hn1] at hsz
    have hw' : C.totalFanIn ≤ c_r * n := by rwa [hn1] at hw
    refine ⟨C, hc, hd.trans hr_hi, hsz', hw', hq (⌊(n : ℝ) ^ ε⌋₊) ?_⟩
    have ha_le : (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) ≤ (a₁ : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (a₁ : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha₁_pos)
        (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity])
    have hsplit : (n : ℝ) ^ ε =
        (n : ℝ) ^ (ε - (1 / 2 : ℝ) ^ (r + 1)) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      ring_nf
    have hhalf : (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤
        (n : ℝ) ^ ε / 2 := by
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) := by positivity
      have h1 : (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤
          (a₁ : ℝ) ^ 2 * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_right ha_le hpos
      rw [hsplit, le_div_iff₀ (by norm_num)]
      change 2 * (a₁ : ℝ) ^ 2 ≤ (n : ℝ) ^ (ε - (1 / 2 : ℝ) ^ (r + 1)) at hgrow
      nlinarith
    have hfloor : (n : ℝ) ^ ε - 1 ≤ (⌊(n : ℝ) ^ ε⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    change (2 : ℝ) ≤ (n : ℝ) ^ ε at hge2
    linarith

/-! ### Amplifying constant-depth upper and lower bounds -/

private theorem polyBound_rpow_le {pA : ℕ → ℕ} {aA kA q n : ℕ} {δ γ : ℝ}
    (hkA : ∀ m, pA m ≤ aA * (m + 1) ^ kA) (hn1 : 1 ≤ n) (hδ_pos : 0 < δ)
    (hδk : δ * (max kA 1 : ℕ) ≤ γ) (hq : q ≤ ⌊(n : ℝ) ^ δ⌋₊) :
    (pA q : ℝ) ≤ (max 1 (aA * 2 ^ max kA 1) : ℕ) * (n : ℝ) ^ γ := by
  let k := max kA 1
  let B := max 1 (aA * 2 ^ k)
  have h1 : pA q ≤ aA * (q + 1) ^ k :=
    (hkA q).trans (Nat.mul_le_mul_left aA (Nat.pow_le_pow_right (Nat.succ_pos q)
      (le_max_left kA 1)))
  have hq_r : (q : ℝ) ≤ (n : ℝ) ^ δ :=
    (Nat.cast_le.2 hq).trans (Nat.floor_le (by positivity))
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast hn1) hδ_pos.le
  calc (pA q : ℝ)
      ≤ (aA : ℝ) * ((q : ℝ) + 1) ^ k := by exact_mod_cast h1
    _ ≤ (aA : ℝ) * (2 * (n : ℝ) ^ δ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
          (Nat.cast_nonneg aA)
    _ = ((aA * 2 ^ k : ℕ) : ℝ) * ((n : ℝ) ^ δ) ^ (k : ℝ) := by
        rw [mul_pow, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    _ ≤ (B : ℝ) * (n : ℝ) ^ (δ * k) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_right 1 _)) (by positivity)
    _ ≤ (B : ℝ) * (n : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hδk) (Nat.cast_nonneg B)

private theorem StronglyDownwardSelfReducible.exists_constDepth_of_bounds {τ : Signature}
    {I : Interpretation τ Bool} (φ : Unbounded.signature.Hom τ)
    [φ.Preserves Unbounded.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (dA : ℕ) (pA : ℕ → ℕ) (hpA : PolynomiallyBounded pA)
    (CA : ∀ n, Circuit τ n 1)
    (hCA_c : ∀ n, (CA n).Computes I (single (A.slice n)))
    (hCA_d : ∀ n, (CA n).depth ≤ dA)
    (hCA_sz : ∀ n, (CA n).size ≤ pA n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε ∧
      ((∀ q, (CA q).totalFanIn ≤ pA q) → (D.totalFanIn : ℝ) ≤ c * s n * (n : ℝ) ^ ε) := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := hsr
  obtain ⟨aA, kA, hkA⟩ := polynomiallyBounded_iff_le.1 hpA
  let k := max kA 1
  let δ := min ε₀ (ε / k)
  have hδ_pos : 0 < δ := lt_min hε₀ (div_pos hε (by positivity))
  obtain ⟨cR, hR⟩ := hred δ hδ_pos (min_le_left _ _)
  let baseHom : Boolean.signature.Hom τ := φ.comp Unbounded.deMorganToUnbounded
  have hpres : baseHom.Preserves Boolean.interpretation I :=
    Signature.Hom.Preserves.comp (J := Unbounded.interpretation) inferInstance inferInstance
  let impl : ∀ op : OracleOp, Circuit τ op.arity 1
    | .base op => (Circuit.oneGate (σ := Boolean.signature) op id).mapOp baseHom
    | .query q => CA q
  let B := max 1 (aA * 2 ^ k)
  refine ⟨max dA 1 * ⌈(a : ℝ) / δ⌉₊, 2 * cR * B, ?_⟩
  filter_upwards [hR, eventually_ge_atTop 1] with n ⟨_, C, hCc, hCd, hCsz, _, hCq⟩ hn1
  let D := C.simulate impl
  have hDc : D.Computes I (single (A.slice n)) := fun x => by
    have he := C.eval_simulate (I := oracleInterpretation A) impl fun op => by
      cases op with
      | base op =>
        intro y; funext o; rw [Subsingleton.elim o 0]
        dsimp only [impl]
        rw [@Circuit.eval_mapOp _ _ _ _ _ baseHom Boolean.interpretation I hpres]
        simp only [Circuit.eval_oneGate, oracleInterpretation_base, id_eq, single_apply]
      | query q => exact hCA_c q
    exact (congrFun he x).trans (hCc x)
  have hDd : D.depth ≤ max dA 1 * ⌈(a : ℝ) / δ⌉₊ := by
    refine (C.depth_simulate_le impl).trans ?_
    refine (C.depthWith_le_mul_depth fun i => ?_).trans (Nat.mul_le_mul_left _ hCd)
    cases (C.program.lines i).op with
    | base op =>
      simp only [impl, Circuit.depth_mapOp, Circuit.depth_oneGate]; exact le_max_right dA 1
    | query q => exact (hCA_d q).trans (le_max_left dA 1)
  have hδk : δ * (k : ℕ) ≤ ε :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < k)).1 (min_le_right _ _)
  have h1_bound : (1 : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ ε := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast le_max_left 1 (aA * 2 ^ k)
    have hn_r : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn1) hε.le
    nlinarith
  have hq_lines := Program.queryArityAtMost_iff.1 hCq
  have hsum_bound : ∀ (cost : ∀ {m}, Circuit τ m 1 → ℕ)
      (hbase : ∀ op : Boolean.Op, (cost (impl (.base op)) : ℝ) ≤ 2 * ((B : ℝ) * (n : ℝ) ^ ε))
      (hquery : ∀ q ≤ ⌊(n : ℝ) ^ δ⌋₊, (cost (CA q) : ℝ) ≤ 2 * ((B : ℝ) * (n : ℝ) ^ ε)),
      (∑ i : Fin C.size, (cost (impl (C.program.lines i).op) : ℝ)) ≤
        (2 * cR * B : ℕ) * (s n : ℝ) * (n : ℝ) ^ ε := by
    intro cost hbase hquery
    calc (∑ i : Fin C.size, (cost (impl (C.program.lines i).op) : ℝ))
        ≤ ∑ _i : Fin C.size, 2 * ((B : ℝ) * (n : ℝ) ^ ε) := sum_le_sum fun i _ => by
          have hi := hq_lines i
          generalize (C.program.lines i).op = op at hi
          cases op with
          | base op => exact hbase op
          | query q => exact hquery q hi
      _ = (C.size : ℝ) * (2 * ((B : ℝ) * (n : ℝ) ^ ε)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((cR * s n : ℕ) : ℝ) * (2 * ((B : ℝ) * (n : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCsz) (by positivity)
      _ = (2 * cR * B : ℕ) * (s n : ℝ) * (n : ℝ) ^ ε := by push_cast; ring
  have hDsz : (D.size : ℝ) ≤ (2 * cR * B : ℕ) * (s n : ℝ) * (n : ℝ) ^ ε := by
    rw [Circuit.size_simulate, Program.cost_eq_sum, Nat.cast_sum]
    refine hsum_bound (fun c => c.size) (fun op => ?_) (fun q hq => ?_)
    · simp only [impl, Circuit.size_mapOp, Circuit.size_oneGate, Nat.cast_one]
      linarith
    · exact ((Nat.cast_le.2 (hCA_sz q)).trans
        (polyBound_rpow_le hkA hn1 hδ_pos hδk hq)).trans (by linarith)
  refine ⟨D, hDc, hDd, hDsz, fun hCA_w => ?_⟩
  rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum, Nat.cast_sum]
  refine hsum_bound (fun c => c.totalFanIn) (fun op => ?_) (fun q hq => ?_)
  · have hw1 : (impl (.base op)).totalFanIn = Boolean.signature.Arity op := by
      dsimp only [impl]
      rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn, Circuit.cost_program_oneGate]
    rw [hw1]
    have har : (Boolean.signature.Arity op : ℝ) ≤ 2 := by
      exact_mod_cast Boolean.arity_le_two op
    linarith
  · exact ((Nat.cast_le.2 (hCA_w q)).trans
      (polyBound_rpow_le hkA hn1 hδ_pos hδk hq)).trans (by linarith)

/-- **Allender–Koucký upper-bound compression (wire and gate form)** [AllenderKoucky2010]: over any
Boolean basis `I` extending `Unbounded.interpretation`, if `A` is strongly downward self-reducible
with size envelope `s` and `A ∈ ConstDepthWires I`, then for every `ε > 0` there exist constants
`d` and `c` such that eventually `A.slice n` is computed by a depth-`d` circuit with at most
`c * s n * n ^ ε` gates and at most `c * s n * n ^ ε` wires. -/
theorem StronglyDownwardSelfReducible.exists_constDepthWires_le {τ : Signature}
    {I : Interpretation τ Bool} (φ : Unbounded.signature.Hom τ)
    [φ.Preserves Unbounded.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (hA : A ∈ ConstDepthWires I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε ∧
      (D.totalFanIn : ℝ) ≤ c * s n * (n : ℝ) ^ ε := by
  obtain ⟨dA, pA, hpA, hCA⟩ := hA
  choose CA hCA_c hCA_d hCA_sz hCA_w using hCA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_of_bounds φ dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, hw⟩ => ⟨D, hc, hd, hsz, hw hCA_w⟩⟩

/-- **Allender–Koucký upper-bound compression (gate-size form)** [AllenderKoucky2010]: over any
Boolean basis `I` extending `Unbounded.interpretation` (including canonical `TC0` and
`ConstDepth Threshold.interpretation`), if `A` is strongly downward self-reducible with size
envelope `s` and `A ∈ ConstDepth I`, then for every `ε > 0` there exist `d` and `c` such that
eventually `A.slice n` has depth-`d` circuits with at most `c * s n * n ^ ε` gates. -/
theorem StronglyDownwardSelfReducible.exists_constDepth_size_le {τ : Signature}
    {I : Interpretation τ Bool} (φ : Unbounded.signature.Hom τ)
    [φ.Preserves Unbounded.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (hA : A ∈ ConstDepth I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε := by
  obtain ⟨dA, pA, hpA, hCA⟩ := ConstDepth.mem_iff.1 hA
  choose CA hCA_c hCA_d hCA_sz using hCA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_of_bounds φ dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, _⟩ => ⟨D, hc, hd, hsz⟩⟩

private theorem contradiction_of_rpow_upper_lower {A : Language Bool} {τ : Signature}
    {I : Interpretation τ Bool} {ε : ℝ} (cost : ∀ {n}, Circuit τ n 1 → ℕ)
    {d c : ℕ} (hev : ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (cost D : ℝ) ≤ c * (id n : ℝ) * (n : ℝ) ^ ε)
    (hlb : ∃ᶠ n in atTop, ∀ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < cost D) : False := by
  obtain ⟨n, ⟨hn1, D, hDc, hDd, hDcst⟩, hgt⟩ :=
    (((eventually_ge_atTop 1).and hev).and_frequently hlb).exists
  have hlt := hgt D hDc hDd
  have hrpow : (c : ℝ) * (n : ℝ) * (n : ℝ) ^ ε = (c : ℝ) * (n : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add (Nat.cast_pos.2 hn1), Real.rpow_one, mul_assoc]
  dsimp only [id] at hDcst
  linarith

/-- **Contrapositive lower-bound amplification against `TC⁰` (gate form)** [AllenderKoucky2010]:
if `A` is strongly downward self-reducible with linear size and requires more than `c * n ^ (1 + ε)`
gates in depth-`d` threshold circuits infinitely often for a single `ε > 0` independent of `d` and
`c`, then `A ∉ TC0`. Note that `TC0` (`ConstDepth`) bounds gate count while allowing unbounded
fan-in and wire multiplicity (`LT⁰`); see `notMem_TC0Wires_of_totalFanIn_lower_bound` for
polynomial wires. -/
theorem notMem_TC0_of_size_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.size) :
    A ∉ TC0 := by
  intro hA
  rw [TC0_eq_constDepth_threshold] at hA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_size_le Threshold.ofUnbounded hA hε
  exact contradiction_of_rpow_upper_lower (fun D => D.size) hev (hlb d c)

/-- **Contrapositive lower-bound amplification against `TC0Wires` (wire form)**
[AllenderKoucky2010]: if `A` is strongly downward self-reducible with linear size and requires more
than `c * n ^ (1 + ε)` wires in depth-`d` threshold circuits infinitely often for a single `ε > 0`
independent of `d` and `c`, then `A ∉ TC0Wires`. -/
theorem notMem_TC0Wires_of_totalFanIn_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    A ∉ TC0Wires := by
  intro hA
  rw [TC0Wires_eq_constDepthWires_threshold] at hA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepthWires_le Threshold.ofUnbounded hA hε
  exact contradiction_of_rpow_upper_lower (fun D => D.totalFanIn)
    (hev.mono fun _ ⟨D, hc, hd, _, hw⟩ => ⟨D, hc, hd, hw⟩) (hlb d c)

/-- **Contrapositive lower-bound amplification against `ACC⁰` (wire form)** [AllenderKoucky2010]:
if `A` is strongly downward self-reducible with linear size and requires more than `c * n ^ (1 + ε)`
wires in depth-`d` `AC⁰[q]` circuits infinitely often for a single `ε > 0` across all `q ≥ 2`, `d`,
and `c`, then `A ∉ ACC0`. -/
theorem notMem_ACC0_of_totalFanIn_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ q ≥ 2, ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Unbounded.extSignature n 1,
      D.Computes (Unbounded.extInterpretation (modGate q)) (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    A ∉ ACC0 := by
  intro hA
  obtain ⟨q, hq, hAq⟩ := mem_ACC0_iff.1 hA
  rw [AC0Mod_eq_constDepthWires q] at hAq
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepthWires_le Unbounded.toExt hAq hε
  exact contradiction_of_rpow_upper_lower (fun D => D.totalFanIn)
    (hev.mono fun _ ⟨D, hc, hd, _, hw⟩ => ⟨D, hc, hd, hw⟩) (hlb q hq d c)

/-! ### Threshold-oracle downward self-reducibility -/

namespace Threshold

/-- Operations of a threshold oracle circuit [AllenderKoucky2010]: unweighted threshold and negation
gates (`Threshold.Op`) together with oracle gates of every arity. -/
inductive OracleOp where
  /-- A threshold or negation gate. -/
  | base (op : Threshold.Op)
  /-- An oracle gate of arity `q`. -/
  | query (q : ℕ)

/-- Arity of a threshold-oracle operation. -/
abbrev OracleOp.arity : OracleOp → ℕ
  | .base op => op.arity
  | .query q => q

/-- Arity of an oracle gate, and `0` on base threshold gates. -/
@[expose] def OracleOp.queryArity : OracleOp → ℕ
  | .base _ => 0
  | .query q => q

/-- The threshold basis augmented with oracle gates of every arity. -/
abbrev oracleSignature : Signature :=
  ⟨OracleOp, OracleOp.arity⟩

/-- Interpretation of threshold-oracle circuits with oracle language `A`. -/
@[expose] noncomputable def oracleInterpretation (A : Language Bool) :
    Interpretation oracleSignature Bool
  | .base op, x => Threshold.interpretation op x
  | .query q, x => A.slice q x

/-- **Threshold strong downward self-reducibility** [AllenderKoucky2010]: there is `ε₀ > 0` such
that for every `0 < ε ≤ ε₀`, some depth `d` and constant `c` give, eventually at every length `n`,
a depth-`d` threshold-oracle circuit for `A.slice n` with at most `c * n ^ (1 + ε)` gates and wires,
each oracle gate having arity at most `⌊(n : ℝ) ^ ε⌋₊` (allowing `O(n ^ (1 + ε))`-wire reductions
such as `MAJ` in [AllenderKoucky2010]). Every language satisfying
`StronglyDownwardSelfReducible A id` satisfies `Threshold.DownwardSelfReducible A`
(`of_stronglyDownwardSelfReducible`). -/
@[expose] def DownwardSelfReducible (A : Language Bool) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ d ∧
      (C.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (C.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      ∀ i : Fin C.size, (C.program.lines i).op.queryArity ≤ ⌊(n : ℝ) ^ ε⌋₊

/-- Embedding pure De Morgan oracle circuits into threshold oracle circuits. -/
@[expose] def ofPureOracle : Boolean.oracleSignature.Hom oracleSignature where
  toFun
    | .base op => .base (Threshold.ofUnbounded (Unbounded.deMorganToUnbounded op))
    | .query q => .query q
  arity_eq op := by rcases op with ((_ | _) | _ | _ | _) | q <;> rfl

/-- Pure strong downward self-reducibility with linear size implies threshold downward
self-reducibility. -/
theorem DownwardSelfReducible.of_stronglyDownwardSelfReducible {A : Language Bool}
    (h : StronglyDownwardSelfReducible A id) : DownwardSelfReducible A := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε hε_le => ?_⟩
  obtain ⟨c, hc⟩ := hred ε hε hε_le
  have hbase_pres : (Threshold.ofUnbounded.comp Unbounded.deMorganToUnbounded).Preserves
      Boolean.interpretation Threshold.interpretation :=
    Signature.Hom.Preserves.comp (J := Unbounded.interpretation) inferInstance inferInstance
  have : ofPureOracle.Preserves (Boolean.oracleInterpretation A) (oracleInterpretation A) :=
    ⟨fun op x => by
      cases op with
      | base op => exact hbase_pres.interpret_eq op x
      | query q => rfl⟩
  refine ⟨⌈(a : ℝ) / ε⌉₊, c, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with n ⟨_, C, hCc, hCd, hCsz, hCw, hCq⟩ hn1
  let D := C.mapOp ofPureOracle
  have hrpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hmap_lines : ∀ {g : ℕ} (p : Program Boolean.oracleSignature n g) (i : Fin g),
      ((p.mapOp ofPureOracle).lines i).op.queryArity = (p.lines i).op.queryArity := by
    intro g p
    induction p with
    | empty => intro i; exact i.elim0
    | gate q line ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Program.mapOp_gate, Program.lines_gate_last, Program.lines_gate_last,
          Line.mapWires_op, Line.mapWires_op, Line.mapOp_op]
        cases line.op <;> rfl
      · rw [Program.mapOp_gate, Program.lines_gate_castSucc, Program.lines_gate_castSucc,
          Line.mapWires_op, Line.mapWires_op]
        exact ih j
  refine ⟨D, hCc.mapOp, C.depth_mapOp.trans_le hCd, ?_, ?_, fun i => ?_⟩
  · calc (D.size : ℝ) = C.size := by rw [C.size_mapOp]
      _ ≤ (c : ℝ) * n := by exact_mod_cast hCsz
      _ ≤ (c : ℝ) * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg c)
  · calc (D.totalFanIn : ℝ) = C.totalFanIn := by rw [C.totalFanIn_mapOp]
      _ ≤ (c : ℝ) * n := by exact_mod_cast hCw
      _ ≤ (c : ℝ) * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg c)
  · have hi_lt : i.val < C.size := i.isLt
    exact (hmap_lines C.program ⟨i.val, hi_lt⟩).trans_le
      (Program.queryArityAtMost_iff.1 hCq ⟨i.val, hi_lt⟩)

private theorem exists_of_downwardSelfReducible_bounds {A : Language Bool}
    (hsr : DownwardSelfReducible A) (dA : ℕ) (pA : ℕ → ℕ) (hpA : PolynomiallyBounded pA)
    (CA : ∀ n, Circuit Threshold.signature n 1)
    (hCA_c : ∀ n, (CA n).Computes Threshold.interpretation (single (A.slice n)))
    (hCA_d : ∀ n, (CA n).depth ≤ dA)
    (hCA_sz : ∀ n, (CA n).size ≤ pA n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      ((∀ q, (CA q).totalFanIn ≤ pA q) → (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε)) := by
  obtain ⟨ε₀, hε₀, hred⟩ := hsr
  obtain ⟨aA, kA, hkA⟩ := polynomiallyBounded_iff_le.1 hpA
  let k := max kA 1
  let δ := min ε₀ (ε / (k + 1))
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min hε₀ (div_pos hε hk1_pos)
  obtain ⟨dR, cR, hR⟩ := hred δ hδ_pos (min_le_left _ _)
  let impl : ∀ op : OracleOp, Circuit Threshold.signature op.arity 1
    | .base op => Circuit.oneGate (σ := Threshold.signature) op id
    | .query q => CA q
  let B := max 1 (aA * 2 ^ k)
  refine ⟨max dA 1 * dR, 2 * cR * B, ?_⟩
  filter_upwards [hR, eventually_ge_atTop 1] with n ⟨C, hCc, hCd, hCsz, hCw, hCq⟩ hn1
  let D := C.simulate impl
  have hDc : D.Computes Threshold.interpretation (single (A.slice n)) := fun x => by
    have he := C.eval_simulate (I := oracleInterpretation A) (J := Threshold.interpretation)
      impl fun op => by
        cases op with
        | base _ => intro y; funext o; rw [Subsingleton.elim o 0]; rfl
        | query q => exact hCA_c q
    exact (congrFun he x).trans (hCc x)
  have hDd : D.depth ≤ max dA 1 * dR := by
    refine (C.depth_simulate_le impl).trans ?_
    refine (C.depthWith_le_mul_depth fun i => ?_).trans (Nat.mul_le_mul_left _ hCd)
    cases (C.program.lines i).op with
    | base _ => simp only [impl, Circuit.depth_oneGate]; exact le_max_right dA 1
    | query q => exact (hCA_d q).trans (le_max_left dA 1)
  have hδ_le_mul : δ * ((k : ℝ) + 1) ≤ ε := (le_div_iff₀ hk1_pos).1 (min_le_right _ _)
  have hprod : (n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k) ≤ (n : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add (Nat.cast_pos.2 hn1)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hBn_ge : (1 : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ (δ * k) := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast le_max_left 1 (aA * 2 ^ k)
    have hn_r : (1 : ℝ) ≤ (n : ℝ) ^ (δ * k) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    nlinarith
  have hDsz : (D.size : ℝ) ≤ (2 * cR * B : ℕ) * (n : ℝ) ^ (1 + ε) := by
    rw [Circuit.size_simulate, Program.cost_eq_sum, Nat.cast_sum]
    calc (∑ i : Fin C.size, ((impl (C.program.lines i).op).size : ℝ))
        ≤ ∑ _i : Fin C.size, (B : ℝ) * (n : ℝ) ^ (δ * k) := sum_le_sum fun i _ => by
          have hi := hCq i
          generalize (C.program.lines i).op = op at hi
          cases op with
          | base _ =>
            simp only [impl, Circuit.size_oneGate, Nat.cast_one]
            exact hBn_ge
          | query q =>
            exact (Nat.cast_le.2 (hCA_sz q)).trans
              (polyBound_rpow_le hkA hn1 hδ_pos le_rfl hi)
      _ = (C.size : ℝ) * ((B : ℝ) * (n : ℝ) ^ (δ * k)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((cR : ℝ) * (n : ℝ) ^ (1 + δ)) * ((B : ℝ) * (n : ℝ) ^ (δ * k)) :=
          mul_le_mul_of_nonneg_right hCsz (by positivity)
      _ = (cR * B : ℝ) * ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k)) := by ring
      _ ≤ (cR * B : ℝ) * (n : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (2 * cR * B : ℕ) * (n : ℝ) ^ (1 + ε) := by
          push_cast
          have : (0 : ℝ) ≤ (cR : ℝ) * (B : ℝ) * (n : ℝ) ^ (1 + ε) := by positivity
          linarith
  refine ⟨D, hDc, hDd, hDsz, fun hCA_w => ?_⟩
  rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum, Nat.cast_sum]
  calc (∑ i : Fin C.size, ((impl (C.program.lines i).op).totalFanIn : ℝ))
      ≤ ∑ i : Fin C.size,
          (((C.program.lines i).op.arity : ℝ) + 1) * ((B : ℝ) * (n : ℝ) ^ (δ * k)) :=
        sum_le_sum fun i _ => by
          have hi := hCq i
          generalize (C.program.lines i).op = op at hi
          cases op with
          | base op =>
            have hw1 : (impl (.base op)).totalFanIn = op.arity :=
              Circuit.cost_program_oneGate (σ := Threshold.signature) op id _
            rw [hw1]
            have h1 : (op.arity : ℝ) ≤ (op.arity : ℝ) + 1 := by linarith
            exact h1.trans (le_mul_of_one_le_right (by positivity) hBn_ge)
          | query q =>
            have hqw := (Nat.cast_le.2 (hCA_w q)).trans
              (polyBound_rpow_le hkA hn1 hδ_pos le_rfl hi)
            exact hqw.trans (le_mul_of_one_le_left (by positivity)
              (by simp only [OracleOp.arity]; linarith))
    _ = ((C.totalFanIn : ℝ) + (C.size : ℝ)) * ((B : ℝ) * (n : ℝ) ^ (δ * k)) := by
        rw [← sum_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Circuit.totalFanIn, Program.cost_eq_sum, Nat.cast_sum]
    _ ≤ ((cR : ℝ) * (n : ℝ) ^ (1 + δ) + (cR : ℝ) * (n : ℝ) ^ (1 + δ)) *
          ((B : ℝ) * (n : ℝ) ^ (δ * k)) :=
        mul_le_mul_of_nonneg_right (add_le_add hCw hCsz) (by positivity)
    _ = (2 * cR * B : ℕ) * ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k)) := by
        push_cast; ring
    _ ≤ (2 * cR * B : ℕ) * (n : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **Threshold self-reducibility amplification (wire and gate form)** [AllenderKoucky2010]: if
`A` admits a threshold downward self-reduction and `A ∈ TC0Wires`, then for every `ε > 0` there
exist constants `d` and `c` such that eventually `A.slice n` is computed by a depth-`d` threshold
circuit with at most `c * n ^ (1 + ε)` gates and at most `c * n ^ (1 + ε)` wires. -/
theorem exists_totalFanIn_le_of_downwardSelfReducible {A : Language Bool}
    (hsr : DownwardSelfReducible A) (hA : A ∈ TC0Wires) {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  rw [TC0Wires_eq_constDepthWires_threshold] at hA
  obtain ⟨dA, pA, hpA, hCA⟩ := hA
  choose CA hCA_c hCA_d hCA_sz hCA_w using hCA
  obtain ⟨d, c, hev⟩ :=
    exists_of_downwardSelfReducible_bounds hsr dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, hw⟩ => ⟨D, hc, hd, hsz, hw hCA_w⟩⟩

/-- **Threshold self-reducibility amplification (gate form for `TC0`)** [AllenderKoucky2010]: if
`A` admits a threshold downward self-reduction and `A ∈ TC0`, then for every `ε > 0` there exist
constants `d` and `c` such that eventually `A.slice n` is computed by a depth-`d` threshold circuit
with at most `c * n ^ (1 + ε)` gates. Note that `TC0` bounds gate count with unbounded fan-in and
wire multiplicity (`LT⁰`); see `exists_totalFanIn_le_of_downwardSelfReducible` for polynomial
wires (`TC0Wires`). -/
theorem exists_size_le_of_downwardSelfReducible {A : Language Bool}
    (hsr : DownwardSelfReducible A) (hA : A ∈ TC0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  rw [TC0_eq_constDepth_threshold] at hA
  obtain ⟨dA, pA, hpA, hCA⟩ := ConstDepth.mem_iff.1 hA
  choose CA hCA_c hCA_d hCA_sz using hCA
  obtain ⟨d, c, hev⟩ :=
    exists_of_downwardSelfReducible_bounds hsr dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, _⟩ => ⟨D, hc, hd, hsz⟩⟩

end Threshold

/-! ### Finite-group word languages -/

/-- Decode a `k`-bit block along `enc : G ↪ BitString k`, mapping words outside `Set.range enc` to
the identity `1 : G`. -/
@[expose] noncomputable def decodeGroupBlock {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) (b : BitString k) : G :=
  open scoped Classical in if h : ∃ g : G, enc g = b then h.choose else 1

/-- Decoding `enc g` recovers `g`. -/
@[simp] theorem decodeGroupBlock_enc {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) (g : G) : decodeGroupBlock enc (enc g) = g := by
  classical
  have hex : ∃ g' : G, enc g' = enc g := ⟨g, rfl⟩
  simp only [decodeGroupBlock, dite_eq_left hex]
  exact enc.injective hex.choose_spec

/-- Product of the `n / k` full `k`-bit blocks of an `n`-bit string `x` in `G`. -/
private noncomputable def groupWordProd {G : Type*} [Group G] {k n : ℕ}
    (enc : G ↪ BitString k) (x : BitString n) : G :=
  (List.ofFn fun i : Fin (n / k) => decodeGroupBlock enc fun j : Fin k =>
    x ⟨i.val * k + j.val, by
      have hi : (i.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k i.isLt
      have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
      have hj := j.isLt
      nlinarith⟩).prod

/-- **Binary-encoded identity word language** over a group `G` (after
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7; Proposition 7, p. 11]): a word
`w` belongs to `groupWordLanguage enc` when the product of its `|w| / k` consecutive `k`-bit blocks
equals `1 : G`. Boundary behavior: invalid `k`-bit blocks outside `Set.range enc` are mapped to `1`
via `decodeGroupBlock`, trailing `|w| % k` bits are ignored, and any word with `|w| < k` has empty
block product `1` (so is a member). Over a group, checking `g₁ ⋯ gₘ = t` reduces to prepending
`enc t⁻¹`. -/
noncomputable def groupWordLanguage {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) : Language Bool :=
  Language.ofSlices fun _ x =>
    open scoped Classical in decide (groupWordProd enc x = 1)

/-- Membership of an `n`-bit slice input in `groupWordLanguage enc`. -/
theorem slice_groupWordLanguage_eq_true_iff {G : Type*} [Group G] {k n : ℕ}
    (enc : G ↪ BitString k) (x : BitString n) :
    (groupWordLanguage enc).slice n x = true ↔
      (List.ofFn fun i : Fin (n / k) => decodeGroupBlock enc fun j : Fin k =>
        x ⟨i.val * k + j.val, by
          have hi : (i.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k i.isLt
          have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
          nlinarith [j.isLt]⟩).prod = 1 := by
  rw [groupWordLanguage, Language.slice_ofSlices]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Balanced binary tree circuit multiplying `2 ^ h` `k`-bit blocks via `mulStep`. -/
private def blockTreeCircuit {k : ℕ} (mulStep : Circuit signature (k + k) k)
    (pad : BitString k) : (h : ℕ) → Circuit signature (2 ^ h * k) k
  | 0 =>
    let oneConst : Circuit signature (2 ^ 0 * k) k :=
      Circuit.pi fun t : Fin k => Circuit.oneGate (Op.const (pad t)) Fin.elim0
    mulStep.comp
      ((Circuit.wiring signature fun j : Fin k => ⟨j.val, by rw [pow_zero, one_mul]; exact j.isLt⟩)
        |>.append oneConst)
  | h + 1 =>
    let left := (blockTreeCircuit mulStep pad h).comp
      (Circuit.wiring signature fun i : Fin (2 ^ h * k) =>
        ⟨i.val, by have := i.isLt; rw [pow_succ]; nlinarith⟩)
    let right := (blockTreeCircuit mulStep pad h).comp
      (Circuit.wiring signature fun i : Fin (2 ^ h * k) =>
        ⟨2 ^ h * k + i.val, by have := i.isLt; rw [pow_succ]; nlinarith⟩)
    mulStep.comp (left.append right)

private theorem eval_blockTreeCircuit {G : Type*} [Group G] {k : ℕ} (enc : G ↪ BitString k)
    (mulStep : Circuit signature (k + k) k)
    (hmul : ∀ y₁ y₂ : BitString k, mulStep.eval interpretation (Fin.append y₁ y₂) =
      enc (decodeGroupBlock enc y₁ * decodeGroupBlock enc y₂))
    (h : ℕ) (z : BitString (2 ^ h * k)) :
    (blockTreeCircuit mulStep (enc 1) h).eval interpretation z =
      enc ((List.ofFn fun i : Fin (2 ^ h) => decodeGroupBlock enc fun j : Fin k =>
        z ⟨i.val * k + j.val, by
          have : (i.val + 1) * k ≤ 2 ^ h * k := Nat.mul_le_mul_right k i.isLt
          nlinarith [j.isLt]⟩).prod) := by
  induction h with
  | zero =>
    dsimp only [blockTreeCircuit]
    rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
    have hone : (Circuit.pi fun t : Fin k =>
        Circuit.oneGate (σ := signature) (n := 2 ^ 0 * k) (Op.const (enc 1 t)) Fin.elim0).eval
        interpretation z = enc 1 := funext fun t => by
      simp only [Circuit.eval_pi]; rfl
    rw [hone, hmul, decodeGroupBlock_enc, mul_one]
    congr 1
    have hlist : (List.ofFn fun i : Fin (2 ^ 0) => decodeGroupBlock enc fun j : Fin k =>
        z ⟨i.val * k + j.val, by
          have : (i.val + 1) * k ≤ 2 ^ 0 * k := Nat.mul_le_mul_right k i.isLt
          nlinarith [j.isLt]⟩) =
        [decodeGroupBlock enc fun j : Fin k =>
          z ⟨j.val, by rw [pow_zero, one_mul]; exact j.isLt⟩] := by
      change List.ofFn (fun i : Fin 1 => _) = [_]
      rw [List.ofFn_succ, List.ofFn_zero]
      simp only [Fin.val_zero, zero_mul, zero_add]
    rw [hlist, List.prod_singleton]
    rfl
  | succ h ih =>
    have h2len : ∀ i < 2 ^ h * k, i < 2 ^ (h + 1) * k ∧ 2 ^ h * k + i < 2 ^ (h + 1) * k :=
      fun i hi => by
        have h2 : 2 ^ (h + 1) * k = 2 ^ h * k + 2 ^ h * k := by rw [pow_succ]; ring
        exact ⟨by omega, by omega⟩
    let zL : BitString (2 ^ h * k) := fun i => z ⟨i.val, (h2len i.val i.isLt).1⟩
    let zR : BitString (2 ^ h * k) := fun i => z ⟨2 ^ h * k + i.val, (h2len i.val i.isLt).2⟩
    have hev : (blockTreeCircuit mulStep (enc 1) (h + 1)).eval interpretation z =
        mulStep.eval interpretation (Fin.append
          ((blockTreeCircuit mulStep (enc 1) h).eval interpretation zL)
          ((blockTreeCircuit mulStep (enc 1) h).eval interpretation zR)) := by
      dsimp only [blockTreeCircuit]
      rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_comp,
        Circuit.eval_wiring, Circuit.eval_wiring]
      rfl
    rw [hev, ih zL, ih zR, hmul, decodeGroupBlock_enc, decodeGroupBlock_enc, ← List.prod_append]
    let listOf {m : ℕ} (w : BitString (m * k)) : List G :=
      List.ofFn fun i : Fin m => decodeGroupBlock enc fun j : Fin k =>
        w ⟨i.val * k + j.val, by
          have := Nat.mul_le_mul_right k i.isLt; nlinarith [j.isLt]⟩
    change enc (listOf zL ++ listOf zR).prod = enc (listOf z).prod
    congr 2
    refine List.ext_getElem
      (by simp only [listOf, List.length_append, List.length_ofFn, pow_succ]; ring)
      fun i h₁ h₂ => by
        have hlenL : (listOf zL).length = 2 ^ h := List.length_ofFn
        have hlenR : (listOf zR).length = 2 ^ h := List.length_ofFn
        by_cases hi : i < 2 ^ h
        · rw [List.getElem_append_left (hlenL.symm ▸ hi)]
          simp only [listOf, List.getElem_ofFn]
          rfl
        · have hge : 2 ^ h ≤ i := not_lt.1 hi
          rw [List.getElem_append_right (hlenL.symm ▸ hge)]
          simp only [listOf, List.getElem_ofFn, hlenL]
          congr 1; funext j
          have hmul_sub : 2 ^ h * k + (i - 2 ^ h) * k = i * k := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hge]
          exact congrArg z (Fin.ext (by dsimp only; omega))

private theorem depth_blockTreeCircuit_le {k : ℕ} (mulStep : Circuit signature (k + k) k)
    (pad : BitString k) (h : ℕ) :
    (blockTreeCircuit mulStep pad h).depth ≤ (h + 2) * max mulStep.depth 1 := by
  induction h with
  | zero =>
    dsimp only [blockTreeCircuit]
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hone : (Circuit.pi fun t : Fin k =>
        Circuit.oneGate (σ := signature) (n := 2 ^ 0 * k) (Op.const (pad t)) Fin.elim0).depth ≤ 1 :=
      Circuit.depth_pi_le _ fun _ =>
        (Circuit.depth_oneGate (σ := signature) (Op.const _) Fin.elim0).le
    have happ := (Circuit.depth_append_le
      (Circuit.wiring signature fun j : Fin k => ⟨j.val, by rw [pow_zero, one_mul]; exact j.isLt⟩)
      _).trans (max_le (by simp only [Circuit.depth_wiring, zero_le_one]) hone)
    have h1 : 1 ≤ max mulStep.depth 1 := le_max_right _ 1
    have h2 : mulStep.depth ≤ max mulStep.depth 1 := le_max_left _ 1
    omega
  | succ h ih =>
    dsimp only [blockTreeCircuit]
    have hsub : ∀ sel : Fin (2 ^ h * k) → Fin (2 ^ (h + 1) * k),
        ((blockTreeCircuit mulStep pad h).comp (Circuit.wiring signature sel)).depth ≤
          (h + 2) * max mulStep.depth 1 := fun sel =>
      (Circuit.depth_comp_le _ _).trans (by simp only [Circuit.depth_wiring, add_zero]; exact ih)
    refine (Circuit.depth_comp_le _ _).trans ?_
    refine (Nat.add_le_add (le_max_left _ 1)
      ((Circuit.depth_append_le _ _).trans (max_le (hsub _) (hsub _)))).trans_eq ?_
    ring

private theorem size_blockTreeCircuit_le {k : ℕ} (mulStep : Circuit signature (k + k) k)
    (pad : BitString k) (h : ℕ) :
    (blockTreeCircuit mulStep pad h).size ≤ (2 ^ (h + 1) - 1) * (mulStep.size + k) := by
  induction h with
  | zero =>
    simp only [blockTreeCircuit, circuit_simps, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, zero_add, show 2 ^ 1 - 1 = 1 by decide, one_mul]
    omega
  | succ h ih =>
    simp only [blockTreeCircuit, circuit_simps, zero_add]
    have hpow : 2 * (2 ^ (h + 1) - 1) + 1 = 2 ^ (h + 2) - 1 := by
      have h1 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
      rw [pow_succ' 2 (h + 1)]
      omega
    calc (blockTreeCircuit mulStep pad h).size +
          (blockTreeCircuit mulStep pad h).size + mulStep.size
        ≤ 2 * ((2 ^ (h + 1) - 1) * (mulStep.size + k)) + (mulStep.size + k) := by omega
      _ = (2 * (2 ^ (h + 1) - 1) + 1) * (mulStep.size + k) := by ring
      _ = (2 ^ (h + 2) - 1) * (mulStep.size + k) := by rw [hpow]

/-- Every binary-encoded identity word language over a group (automatically finite since `G` embeds
into `BitString k`) lies in `NC 1`, via a balanced binary tree of constant-size `k`-bit group
multiplication circuits of logarithmic depth and linear size. -/
theorem groupWordLanguage_mem_NC_one {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    (enc : G ↪ BitString k) : groupWordLanguage enc ∈ NC 1 := by
  classical
  let mulBit (t : Fin k) : BooleanFunction (k + k) := fun z =>
    enc (decodeGroupBlock enc (fun j => z (Fin.castAdd k j)) *
      decodeGroupBlock enc (fun j => z (Fin.natAdd k j))) t
  choose mulC hmulC_comp _ using fun t : Fin k =>
    exists_computes_size_eq_complexity (I := interpretation) (f := single (mulBit t))
  let mulStep : Circuit signature (k + k) k := Circuit.pi mulC
  have hmul : ∀ y₁ y₂ : BitString k,
      mulStep.eval interpretation (Fin.append y₁ y₂) =
        enc (decodeGroupBlock enc y₁ * decodeGroupBlock enc y₂) := fun y₁ y₂ => funext fun t => by
    simp only [mulStep, Circuit.eval_pi]
    rw [congrFun (hmulC_comp t (Fin.append y₁ y₂)) 0, single_apply]
    simp only [mulBit, Fin.append_left, Fin.append_right]
  let dMul := max mulStep.depth 1
  let sMul := mulStep.size
  choose eq1C heq1C_comp _ using
    exists_computes_size_eq_complexity (I := interpretation)
      (f := single fun y : BitString k => decide (y = enc 1))
  refine ⟨3 * dMul + eq1C.depth + 2, fun n =>
      6 * (n + 1) * (sMul + k + 1) + eq1C.size + 1, by fun_prop, fun n => ?_⟩
  let m := n / k
  have hmk_le : m * k ≤ n := Nat.mul_comm k m ▸ Nat.mul_div_le n k
  rcases m.eq_zero_or_pos with hm0 | hm_pos
  · refine ⟨Circuit.oneGate (Op.const true) Fin.elim0, fun x => funext fun o => ?_,
      (Circuit.depth_oneGate _ _).le.trans (by
        change 1 ≤ (3 * dMul + eq1C.depth + 2) * (Nat.log 2 n + 1) ^ 1
        rw [pow_one]
        nlinarith [Nat.zero_le (Nat.log 2 n)]),
      by simp only [Circuit.size_oneGate]; omega⟩
    rw [Subsingleton.elim o 0, Circuit.eval_oneGate, interpretation, single_apply]
    symm
    rw [slice_groupWordLanguage_eq_true_iff]
    simp only [show n / k = 0 from hm0, List.ofFn_zero, List.prod_nil]
  · let h := Nat.clog 2 m
    have hm_le : m ≤ 2 ^ h := Nat.le_pow_clog one_lt_two m
    let padFn (idx : Fin (2 ^ h * k)) : Circuit signature n 1 :=
      if hlt : idx.val / k < m then
        Circuit.wiring signature fun _ => ⟨(idx.val / k) * k + idx.val % k, by
          have h1 : (idx.val / k + 1) * k ≤ m * k := Nat.mul_le_mul_right k hlt
          have h2 := Nat.mod_lt idx.val hk
          nlinarith⟩
      else
        Circuit.oneGate (Op.const (enc 1 ⟨idx.val % k, Nat.mod_lt idx.val hk⟩)) Fin.elim0
    let padIn : Circuit signature n (2 ^ h * k) := Circuit.pi padFn
    let fullC : Circuit signature n 1 :=
      eq1C.comp ((blockTreeCircuit mulStep (enc 1) h).comp padIn)
    refine ⟨fullC, fun x => funext fun o => ?_, ?_, ?_⟩
    · rw [Subsingleton.elim o 0]
      dsimp only [fullC]
      rw [Circuit.eval_comp, Circuit.eval_comp, eval_blockTreeCircuit enc mulStep hmul,
        congrFun (heq1C_comp _) 0, single_apply, single_apply,
        Bool.eq_iff_iff, decide_eq_true_iff, enc.apply_eq_iff_eq,
        slice_groupWordLanguage_eq_true_iff]
      have hpad_block : ∀ i : Fin (2 ^ h),
          (decodeGroupBlock enc fun j : Fin k =>
            padIn.eval interpretation x ⟨i.val * k + j.val, by
              have : (i.val + 1) * k ≤ 2 ^ h * k := Nat.mul_le_mul_right k i.isLt
              nlinarith [j.isLt]⟩) =
          if hi : i.val < m then
            decodeGroupBlock enc fun j : Fin k => x ⟨i.val * k + j.val, by
              have : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k hi
              nlinarith [j.isLt]⟩
          else 1 := by
        intro i
        have hdiv : ∀ j : Fin k, (i.val * k + j.val) / k = i.val := fun j => by
          rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod : ∀ j : Fin k, (i.val * k + j.val) % k = j.val := fun j => by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        split_ifs with hi
        · congr 1; funext j
          simp only [padIn, Circuit.eval_pi, padFn, hdiv j, hmod j, dite_eq_left hi,
            Circuit.eval_wiring]
          exact congrArg x (Fin.ext rfl)
        · have henc : (fun j : Fin k => padIn.eval interpretation x
              ⟨i.val * k + j.val, by
                have : (i.val + 1) * k ≤ 2 ^ h * k := Nat.mul_le_mul_right k i.isLt
                nlinarith [j.isLt]⟩) = enc 1 := funext fun j => by
            simp only [padIn, Circuit.eval_pi, padFn, hdiv j, hmod j, dite_eq_right hi,
              Circuit.eval_oneGate, interpretation]
          rw [henc, decodeGroupBlock_enc]
      have hprod_eq : (List.ofFn fun i : Fin (2 ^ h) =>
          decodeGroupBlock enc fun j : Fin k =>
            padIn.eval interpretation x ⟨i.val * k + j.val, by
              have : (i.val + 1) * k ≤ 2 ^ h * k := Nat.mul_le_mul_right k i.isLt
              nlinarith [j.isLt]⟩) =
          (List.ofFn fun i : Fin m => decodeGroupBlock enc fun j : Fin k =>
            x ⟨i.val * k + j.val, by
              have : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k i.isLt
              nlinarith [j.isLt]⟩) ++ List.replicate (2 ^ h - m) 1 :=
        List.ext_getElem
          (by simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega)
          fun i h₁ h₂ => by
            rw [List.getElem_ofFn, hpad_block]
            by_cases hi : i < m
            · rw [dite_eq_left hi,
                List.getElem_append_left (by simpa only [List.length_ofFn] using hi),
                List.getElem_ofFn]
            · rw [dite_eq_right hi,
                List.getElem_append_right (by simpa only [List.length_ofFn] using not_lt.1 hi),
                List.getElem_replicate]
      rw [hprod_eq, List.prod_append, List.prod_replicate, one_pow, mul_one]
    · have hpad_d : padIn.depth ≤ 1 :=
        Circuit.depth_pi_le padFn fun idx => by
          dsimp only [padFn]
          split_ifs
          · simp only [Circuit.depth_wiring, zero_le_one]
          · exact (Circuit.depth_oneGate _ _).le
      have hh_le : h ≤ Nat.log 2 n + 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).2
          ((Nat.div_le_self n k).trans (Nat.lt_pow_succ_log_self one_lt_two n).le)
      have hd1 := Circuit.depth_comp_le eq1C ((blockTreeCircuit mulStep (enc 1) h).comp padIn)
      have hd2 := Circuit.depth_comp_le (blockTreeCircuit mulStep (enc 1) h) padIn
      have hd3 : (blockTreeCircuit mulStep (enc 1) h).depth ≤ (h + 2) * dMul :=
        depth_blockTreeCircuit_le mulStep (enc 1) h
      change fullC.depth ≤ (3 * dMul + eq1C.depth + 2) * (Nat.log 2 n + 1) ^ 1
      rw [pow_one]
      have hmul_d : (h + 2) * dMul ≤ 3 * dMul * (Nat.log 2 n + 1) := by nlinarith
      have heq_d : eq1C.depth ≤ eq1C.depth * (Nat.log 2 n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      dsimp only [fullC]
      linarith
    · have h2h : 2 ^ h ≤ 2 * n := by
        rcases eq_or_ne h 0 with hh0 | hh_ne
        · rw [hh0, pow_zero]
          have : 1 ≤ n := lt_of_lt_of_le hm_pos (Nat.div_le_self n k)
          omega
        · have hlt : 2 ^ (h - 1) < m := (Nat.lt_clog_iff_pow_lt one_lt_two).1 (by omega)
          have hmn : m ≤ n := Nat.div_le_self n k
          have : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          omega
      have hpad_sz : padIn.size ≤ 2 ^ h * k := by
        rw [Circuit.size_pi]
        refine (sum_le_sum (g := fun _ => 1) fun idx _ => ?_).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
        dsimp only [padFn]
        split_ifs
        · rw [Circuit.size_wiring]; exact zero_le_one
        · exact (Circuit.size_oneGate _ _).le
      have ht_sz : (blockTreeCircuit mulStep (enc 1) h).size ≤ 4 * n * (sMul + k) :=
        calc (blockTreeCircuit mulStep (enc 1) h).size
            ≤ 2 ^ (h + 1) * (sMul + k) :=
              (size_blockTreeCircuit_le _ _ h).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
          _ = 2 * 2 ^ h * (sMul + k) := by rw [pow_succ' 2 h]
          _ ≤ 4 * n * (sMul + k) := Nat.mul_le_mul_right _ (by omega)
      have hp_sz : padIn.size ≤ 2 * n * k := hpad_sz.trans (Nat.mul_le_mul_right k h2h)
      have hp_sz' : 2 * n * k ≤ 2 * (n + 1) * (sMul + k + 1) :=
        calc 2 * n * k ≤ 2 * (n + 1) * k :=
              Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 (Nat.le_succ n))
          _ ≤ 2 * (n + 1) * (sMul + k + 1) := Nat.mul_le_mul_left _ (by omega)
      have ht_sz' : 4 * n * (sMul + k) ≤ 4 * (n + 1) * (sMul + k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ n))
      have hcomb : 2 * n * k + 4 * n * (sMul + k) ≤ 6 * (n + 1) * (sMul + k + 1) := by
        calc 2 * n * k + 4 * n * (sMul + k)
            ≤ 2 * (n + 1) * (sMul + k + 1) + 4 * (n + 1) * (sMul + k + 1) :=
              Nat.add_le_add hp_sz'
                (ht_sz'.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
          _ = 6 * (n + 1) * (sMul + k + 1) := by ring
      dsimp only [fullC]
      rw [Circuit.size_comp, Circuit.size_comp]
      linarith

/-- Balanced disjunction circuit over `oracleSignature` on `r` inputs: depth `≤ r + 1`,
size `≤ r + 1`, wire count `≤ 2 * r`, and zero oracle gates. -/
private def orAllOracle : (r : ℕ) → Circuit oracleSignature r 1
  | 0 => Circuit.oneGate (σ := oracleSignature) (.base (.const false)) Fin.elim0
  | r + 1 =>
    let tail := (orAllOracle r).comp
      (Circuit.wiring oracleSignature fun i : Fin r => i.succ)
    (Circuit.oneGate (σ := oracleSignature) (.base .or) id).comp
      ((Circuit.wiring oracleSignature fun _ : Fin 1 => 0).append tail)

private theorem eval_orAllOracle {A : Language Bool} (r : ℕ) (y : BitString r) :
    (orAllOracle r).eval (oracleInterpretation A) y 0 = decide (∃ i : Fin r, y i = true) := by
  induction r with
  | zero =>
    simp only [orAllOracle, Circuit.eval_oneGate, oracleInterpretation_base, interpretation]
    exact (decide_eq_false fun ⟨i, _⟩ => i.elim0).symm
  | succ r ih =>
    simp only [orAllOracle, circuit_simps, oracleInterpretation_base, interpretation]
    change (y 0 || (orAllOracle r).eval (oracleInterpretation A) (fun i => y i.succ) 0) = _
    rw [ih, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      Fin.exists_fin_succ]

private theorem size_orAllOracle (r : ℕ) : (orAllOracle r).size = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [orAllOracle, circuit_simps, ih]; omega

private theorem totalFanIn_orAllOracle (r : ℕ) : (orAllOracle r).totalFanIn = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [orAllOracle, Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Circuit.cost_program_wiring, Circuit.cost_program_oneGate]
    change 0 + (0 + (orAllOracle r).totalFanIn) + 2 = 2 * (r + 1)
    omega

private theorem depth_orAllOracle_le (r : ℕ) : (orAllOracle r).depth ≤ r + 1 := by
  induction r with
  | zero => simp only [orAllOracle, Circuit.depth_oneGate, le_rfl]
  | succ r ih =>
    dsimp only [orAllOracle]
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_oneGate]
    have htail : ((orAllOracle r).comp
        (Circuit.wiring oracleSignature fun i : Fin r => i.succ)).depth ≤ r + 1 :=
      (Circuit.depth_comp_le _ _).trans (by simp only [Circuit.depth_wiring, add_zero]; exact ih)
    have happ := (Circuit.depth_append_le
      (Circuit.wiring oracleSignature fun _ : Fin 1 => (0 : Fin (r + 1))) _).trans
      (max_le (by simp only [Circuit.depth_wiring]; omega) htail)
    omega

/-- Product of `R` row products of width `B` equals the flat `R * B` product. -/
theorem prod_ofFn_prod_ofFn {G : Type*} [Monoid G] {R B : ℕ}
    (g : ℕ → G) :
    (List.ofFn fun r : Fin R => (List.ofFn fun c : Fin B => g (r.val * B + c.val)).prod).prod =
      (List.ofFn fun i : Fin (R * B) => g i.val).prod := by
  induction R generalizing g with
  | zero => simp only [zero_mul, List.ofFn_zero, List.prod_nil]
  | succ R ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.val_zero, zero_mul]
    simp only [zero_add, Fin.val_succ]
    have hshift : (fun r : Fin R => (List.ofFn fun c : Fin B => g ((r.val + 1) * B + c.val)).prod) =
        fun r : Fin R => (List.ofFn fun c : Fin B => g (B + (r.val * B + c.val))).prod :=
      funext fun r => congrArg List.prod (congrArg List.ofFn (funext fun c =>
        congrArg g (by ring)))
    rw [hshift, ih (fun t => g (B + t)), ← List.prod_append]
    congr 1
    refine List.ext_getElem
      (by simp only [List.length_append, List.length_ofFn]; rw [Nat.add_one_mul]; omega)
      fun idx h₁ h₂ => by
        by_cases hlt : idx < B
        · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hlt),
            List.getElem_ofFn, List.getElem_ofFn]
        · have hge : B ≤ idx := not_lt.1 hlt
          rw [List.getElem_append_right (by simpa only [List.length_ofFn] using hge),
            List.getElem_ofFn, List.getElem_ofFn]
          simp only [List.length_ofFn, Nat.add_sub_cancel' hge]

/-- **Strong downward self-reducibility of finite-group word languages** (after
[AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]): for every group `G` and
injective `k`-bit block encoding `enc : G ↪ BitString k` (`k ≥ 1`), `groupWordLanguage enc` is
strongly downward self-reducible (using `groupWordLanguage enc` itself as oracle) with linear gate
and wire count and depth `O(1 / ε)`. -/
theorem stronglyDownwardSelfReducible_groupWordLanguage {G : Type*} [Group G] {k : ℕ}
    (hk : 1 ≤ k) (enc : G ↪ BitString k) :
    StronglyDownwardSelfReducible (groupWordLanguage enc) id := by
  have : DecidableEq G := fun a b => decidable_of_iff (enc a = enc b) (enc.apply_eq_iff_eq ..)
  have : Fintype G := Fintype.ofInjective enc enc.injective
  let eG : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let cG := Fintype.card G
  let A := groupWordLanguage enc
  refine StronglyDownwardSelfReducible.of_sqrt_step
    (a₀ := 3 * k) (c₀ := (6 * cG + 4) * k) (d₀ := cG + 5) ?_
  filter_upwards [eventually_ge_atTop (4 * k)] with n hn
  let m := n / k
  have hmk_le_n : m * k ≤ n := Nat.mul_comm k m ▸ Nat.mul_div_le n k
  have hm_ge4 : 4 ≤ m := (Nat.le_div_iff_mul_le hk).2 (by linarith)
  let B := Nat.sqrt (m - 1) + 1
  have hB_ge2 : 2 ≤ B := by
    have : 1 ≤ Nat.sqrt (m - 1) := Nat.sqrt_pos.2 (by omega)
    omega
  have hm_le_sq : m ≤ B * B := by
    have hlt := Nat.lt_succ_sqrt (m - 1)
    change m - 1 < B * B at hlt
    omega
  have hBB_le : B * (B + 1) ≤ 4 * m := by
    let s := Nat.sqrt (m - 1)
    have hsq : s * s ≤ m - 1 := Nat.sqrt_le (m - 1)
    have hs1 : 1 ≤ s := Nat.sqrt_pos.2 (by omega)
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    change (s + 1) * (s + 2) ≤ 4 * m
    nlinarith
  let constPair : Circuit oracleSignature n (1 + 1) :=
    (Circuit.oneGate (σ := oracleSignature) (.base (.const false)) Fin.elim0).append
      (Circuit.oneGate (σ := oracleSignature) (.base (.const true)) Fin.elim0)
  let withConsts : Circuit oracleSignature n (n + (1 + 1)) :=
    (Circuit.wiring oracleSignature id).append constPair
  let constWire (b : Bool) : Fin (n + (1 + 1)) :=
    if b then Fin.natAdd n (Fin.natAdd 1 0) else Fin.natAdd n (Fin.castAdd 1 0)
  let blockQueryArgs (r : Fin B) (idx : Fin cG) (p : Fin ((B + 1) * k)) : Fin (n + (1 + 1)) :=
    if p.val / k = 0 then
      constWire (enc (eG idx)⁻¹ ⟨p.val % k, Nat.mod_lt p.val hk⟩)
    else
      let pos := r.val * B + (p.val / k - 1)
      if hpos : pos < m then
        Fin.castAdd (1 + 1) ⟨pos * k + p.val % k, by
          have h1 : (pos + 1) * k ≤ m * k := Nat.mul_le_mul_right k hpos
          have h2 := Nat.mod_lt p.val hk
          nlinarith⟩
      else
        constWire (enc 1 ⟨p.val % k, Nat.mod_lt p.val hk⟩)
  let decodeBit (t : Fin k) : Circuit oracleSignature cG 1 :=
    let L : List (Fin cG) := (List.finRange cG).filter fun idx => enc (eG idx) t
    (orAllOracle L.length).comp
      (Circuit.wiring oracleSignature fun i : Fin L.length => L[i.val]'i.isLt)
  let indGate (p : Fin (B * cG)) : Circuit oracleSignature (n + (1 + 1)) 1 :=
    let rc := finProdFinEquiv.symm p
    Circuit.oneGate (σ := oracleSignature) (.query ((B + 1) * k)) (blockQueryArgs rc.1 rc.2)
  let allInd : Circuit oracleSignature (n + (1 + 1)) (B * cG) := Circuit.pi indGate
  let codeGate (p : Fin (B * k)) : Circuit oracleSignature (B * cG) 1 :=
    let r : Fin B := ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt, mul_comm B k])⟩
    let t : Fin k := ⟨p.val % k, Nat.mod_lt p.val hk⟩
    (decodeBit t).comp
      (Circuit.wiring oracleSignature fun idx : Fin cG => finProdFinEquiv (r, idx))
  let allCodes : Circuit oracleSignature (B * cG) (B * k) := Circuit.pi codeGate
  let topQ : Circuit oracleSignature (B * k) 1 :=
    Circuit.oneGate (σ := oracleSignature) (.query (B * k)) id
  let C : Circuit oracleSignature n 1 :=
    ((topQ.comp allCodes).comp allInd).comp withConsts
  let elemAt (x : BitString n) (pos : ℕ) : G :=
    if hpos : pos < m then
      decodeGroupBlock enc fun j : Fin k => x ⟨pos * k + j.val, by
        have h1 : (pos + 1) * k ≤ m * k := Nat.mul_le_mul_right k hpos
        nlinarith [j.isLt]⟩
    else 1
  let blockProd (x : BitString n) (r : Fin B) : G :=
    (List.ofFn fun col : Fin B => elemAt x (r.val * B + col.val)).prod
  have hwithConsts_in : ∀ (x : BitString n) (i : Fin n),
      withConsts.eval (oracleInterpretation A) x (Fin.castAdd (1 + 1) i) = x i := fun x i => by
    dsimp only [withConsts]
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
    rfl
  have hwithConsts_c : ∀ (x : BitString n) (b : Bool),
      withConsts.eval (oracleInterpretation A) x (constWire b) = b := fun x b => by
    dsimp only [withConsts, constPair, constWire]
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_append, Fin.append_right,
        Fin.append_left, Circuit.eval_oneGate, oracleInterpretation_base, interpretation]
  have hdiv_k : ∀ (i : ℕ) (j : Fin k), (i * k + j.val) / k = i := fun i j => by
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod_k : ∀ (i : ℕ) (j : Fin k), (i * k + j.val) % k = j.val := fun i j => by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have harg_zero : ∀ (r : Fin B) (idx : Fin cG) (j : Fin k) (hj : 0 * k + j.val < (B + 1) * k),
      blockQueryArgs r idx ⟨0 * k + j.val, hj⟩ = constWire (enc (eG idx)⁻¹ j) := by
    intro r idx j hj
    dsimp only [blockQueryArgs]
    rw [ite_eq_left (hdiv_k 0 j)]
    exact congrArg constWire (congrArg (enc (eG idx)⁻¹) (Fin.ext (hmod_k 0 j)))
  have harg_succ : ∀ (x : BitString n) (r : Fin B) (idx : Fin cG) (col : ℕ) (j : Fin k)
      (hj : (col + 1) * k + j.val < (B + 1) * k),
      withConsts.eval (oracleInterpretation A) x
        (blockQueryArgs r idx ⟨(col + 1) * k + j.val, hj⟩) =
        if hpos : r.val * B + col < m then
          x ⟨(r.val * B + col) * k + j.val, by
            have := Nat.mul_le_mul_right k hpos; nlinarith [j.isLt]⟩
        else enc 1 j := by
    intro x r idx col j hj
    dsimp only [blockQueryArgs]
    have hne : ((col + 1) * k + j.val) / k ≠ 0 := by rw [hdiv_k]; omega
    rw [ite_eq_right hne]
    have hcol : ((col + 1) * k + j.val) / k - 1 = col := by rw [hdiv_k]; omega
    have hrem : ((col + 1) * k + j.val) % k = j.val := hmod_k (col + 1) j
    by_cases hpos : r.val * B + col < m
    · have hpos' : r.val * B + (((col + 1) * k + j.val) / k - 1) < m := by rwa [hcol]
      rw [dite_eq_left hpos', dite_eq_left hpos, hwithConsts_in]
      exact congrArg x (Fin.ext (by simp only [hcol, hrem]))
    · have hpos' : ¬ r.val * B + (((col + 1) * k + j.val) / k - 1) < m := by rwa [hcol]
      rw [dite_eq_right hpos', dite_eq_right hpos, hwithConsts_c]
      exact congrArg (enc 1) (Fin.ext hrem)
  have hallInd_eval : ∀ (x : BitString n) (r : Fin B) (idx : Fin cG),
      allInd.eval (oracleInterpretation A) (withConsts.eval (oracleInterpretation A) x)
        (finProdFinEquiv (r, idx)) = decide (blockProd x r = eG idx) := by
    intro x r idx
    have hev : allInd.eval (oracleInterpretation A) (withConsts.eval (oracleInterpretation A) x)
        (finProdFinEquiv (r, idx)) = (groupWordLanguage enc).slice ((B + 1) * k)
          (fun p => withConsts.eval (oracleInterpretation A) x (blockQueryArgs r idx p)) := by
      rw [Circuit.eval_pi]; dsimp only [indGate]
      rw [Equiv.symm_apply_apply]; rfl
    rw [hev, Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff, decide_eq_true_iff]
    have hdiv_len : ((B + 1) * k) / k = B + 1 := Nat.mul_div_cancel _ hk
    let lhsFn (i : Fin (((B + 1) * k) / k)) : G :=
      decodeGroupBlock enc fun j : Fin k =>
        withConsts.eval (oracleInterpretation A) x
          (blockQueryArgs r idx ⟨i.val * k + j.val, by
            have h1 : (i.val + 1) * k ≤ (((B + 1) * k) / k) * k := Nat.mul_le_mul_right k i.isLt
            have h2 : (((B + 1) * k) / k) * k ≤ (B + 1) * k :=
              Nat.mul_comm k _ ▸ Nat.mul_div_le _ _
            nlinarith [j.isLt]⟩)
    have hblocks : List.ofFn lhsFn =
        (eG idx)⁻¹ :: List.ofFn fun col : Fin B => elemAt x (r.val * B + col.val) :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_cons, List.length_ofFn, hdiv_len])
        fun i h₁ h₂ => by
          rw [List.getElem_ofFn]
          dsimp only [lhsFn]
          rcases i with _ | col
          · rw [List.getElem_cons_zero]
            have h0 : ∀ j : Fin k, 0 * k + j.val < (B + 1) * k :=
              fun j => lt_of_lt_of_le (by simpa only [zero_mul, zero_add] using j.isLt)
                (Nat.le_mul_of_pos_left k (Nat.succ_pos B))
            have henc : (fun j : Fin k => withConsts.eval (oracleInterpretation A) x
                (blockQueryArgs r idx ⟨0 * k + j.val, h0 j⟩)) = enc (eG idx)⁻¹ :=
              funext fun j => by rw [harg_zero r idx j (h0 j), hwithConsts_c]
            rw [henc, decodeGroupBlock_enc]
          · rw [List.getElem_cons_succ, List.getElem_ofFn]
            have hc_lt : col < B := by
              rw [List.length_cons, List.length_ofFn] at h₂; omega
            have hc : ∀ j : Fin k, (col + 1) * k + j.val < (B + 1) * k := fun j => by
              have : (col + 2) * k ≤ (B + 1) * k := Nat.mul_le_mul_right k (by omega)
              nlinarith [j.isLt]
            dsimp only [elemAt]
            by_cases hpos : r.val * B + col < m
            · rw [dite_eq_left hpos]
              congr 1; funext j
              rw [harg_succ x r idx col j (hc j), dite_eq_left hpos]
            · rw [dite_eq_right hpos]
              have henc : (fun j : Fin k => withConsts.eval (oracleInterpretation A) x
                  (blockQueryArgs r idx ⟨(col + 1) * k + j.val, hc j⟩)) = enc 1 :=
                funext fun j => by rw [harg_succ x r idx col j (hc j), dite_eq_right hpos]
              rw [henc, decodeGroupBlock_enc]
    change (List.ofFn lhsFn).prod = 1 ↔ _
    rw [hblocks, List.prod_cons, inv_mul_eq_one, eq_comm]
  have hallCodes_eval : ∀ (x : BitString n) (r : Fin B) (j : Fin k),
      allCodes.eval (oracleInterpretation A)
        (allInd.eval (oracleInterpretation A) (withConsts.eval (oracleInterpretation A) x))
        ⟨r.val * k + j.val, by
          have : (r.val + 1) * k ≤ B * k := Nat.mul_le_mul_right k r.isLt
          nlinarith [j.isLt]⟩ = enc (blockProd x r) j := by
    intro x r j
    have hr_eq : (⟨(r.val * k + j.val) / k, Nat.div_lt_of_lt_mul (by
        have := r.isLt; nlinarith [j.isLt])⟩ : Fin B) = r := Fin.ext (hdiv_k r.val j)
    have hj_eq : (⟨(r.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j :=
      Fin.ext (hmod_k r.val j)
    rw [Circuit.eval_pi]
    dsimp only [codeGate]
    rw [hr_eq, hj_eq, Circuit.eval_comp, Circuit.eval_wiring]
    dsimp only [decodeBit]
    rw [Circuit.eval_comp, Circuit.eval_wiring, eval_orAllOracle, Bool.eq_iff_iff,
      decide_eq_true_iff]
    let L : List (Fin cG) := (List.finRange cG).filter fun idx => enc (eG idx) j
    constructor
    · rintro ⟨i, hi⟩
      have hcell := hallInd_eval x r (L[i.val]'i.isLt)
      have hi' : blockProd x r = eG (L[i.val]'i.isLt) :=
        decide_eq_true_iff.1 (hcell.symm.trans hi)
      exact hi' ▸ (List.mem_filter.1 (List.getElem_mem i.isLt)).2
    · intro hbit
      let idx₀ := eG.symm (blockProd x r)
      have hmem : idx₀ ∈ L := List.mem_filter.2 ⟨List.mem_finRange idx₀, by
        simpa only [idx₀, Equiv.apply_symm_apply] using hbit⟩
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hmem
      refine ⟨⟨i, hi_lt⟩, ?_⟩
      refine (hallInd_eval x r (L[i]'hi_lt)).trans ?_
      rw [hi_eq, decide_eq_true_iff]
      simp only [idx₀, Equiv.apply_symm_apply]
  have hprod_blocks : ∀ x : BitString n,
      (List.ofFn fun r : Fin B => blockProd x r).prod = groupWordProd enc x := fun x => by
    rw [prod_ofFn_prod_ofFn (elemAt x)]
    have hpad : (List.ofFn fun i : Fin (B * B) => elemAt x i.val) =
        (List.ofFn fun i : Fin m => decodeGroupBlock enc fun j : Fin k => x ⟨i.val * k + j.val, by
          have : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k i.isLt
          nlinarith [j.isLt]⟩) ++ List.replicate (B * B - m) 1 :=
      List.ext_getElem
        (by simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega)
        fun i h₁ h₂ => by
          rw [List.getElem_ofFn]; dsimp only [elemAt]
          by_cases hi : i < m
          · rw [dite_eq_left hi,
              List.getElem_append_left (by simpa only [List.length_ofFn] using hi),
              List.getElem_ofFn]
          · rw [dite_eq_right hi,
              List.getElem_append_right (by simpa only [List.length_ofFn] using not_lt.1 hi),
              List.getElem_replicate]
    rw [hpad, List.prod_append, List.prod_replicate, one_pow, mul_one]
    rfl
  refine ⟨C, fun x => funext fun o => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0]
    let y : BitString (B * k) :=
      allCodes.eval (oracleInterpretation A)
        (allInd.eval (oracleInterpretation A) (withConsts.eval (oracleInterpretation A) x))
    have hev : C.eval (oracleInterpretation A) x 0 = (groupWordLanguage enc).slice (B * k) y := by
      dsimp only [C, topQ, y]
      rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp]
      rfl
    rw [hev, single_apply, Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff,
      slice_groupWordLanguage_eq_true_iff]
    have hdiv : (B * k) / k = B := Nat.mul_div_cancel _ hk
    have htop_list : (List.ofFn fun i : Fin ((B * k) / k) => decodeGroupBlock enc fun j : Fin k =>
        y ⟨i.val * k + j.val, by
          have h1 : (i.val + 1) * k ≤ ((B * k) / k) * k := Nat.mul_le_mul_right k i.isLt
          have h2 : ((B * k) / k) * k ≤ B * k := Nat.mul_comm k _ ▸ Nat.mul_div_le _ _
          nlinarith [j.isLt]⟩) =
        List.ofFn fun r : Fin B => blockProd x r :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hdiv]) fun r h₁ h₂ => by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        have hr_lt : r < B := by simpa only [List.length_ofFn] using h₂
        have henc : (fun j : Fin k => y ⟨r * k + j.val, by
            have : (r + 1) * k ≤ B * k := Nat.mul_le_mul_right k hr_lt
            nlinarith [j.isLt]⟩) = enc (blockProd x ⟨r, hr_lt⟩) :=
          funext fun j => hallCodes_eval x ⟨r, hr_lt⟩ j
        rw [henc, decodeGroupBlock_enc]
    rw [htop_list, hprod_blocks]
    rfl
  · have hw_d : withConsts.depth ≤ 1 :=
      (Circuit.depth_append_le _ _).trans
        (max_le (by simp only [Circuit.depth_wiring, zero_le_one])
          ((Circuit.depth_append_le _ _).trans
            (max_le (Circuit.depth_oneGate _ _).le (Circuit.depth_oneGate _ _).le)))
    have hind_d : allInd.depth ≤ 1 :=
      Circuit.depth_pi_le indGate fun _ => (Circuit.depth_oneGate _ _).le
    have hcodes_d : allCodes.depth ≤ cG + 1 :=
      Circuit.depth_pi_le codeGate fun p => by
        dsimp only [codeGate, decodeBit]
        refine (Circuit.depth_comp_le _ _).trans ?_
        simp only [Circuit.depth_wiring, add_zero]
        refine (Circuit.depth_comp_le _ _).trans ?_
        simp only [Circuit.depth_wiring, add_zero]
        exact (depth_orAllOracle_le _).trans (Nat.add_le_add_right
          ((List.length_filter_le _ _).trans_eq List.length_finRange) 1)
    have htop_d : topQ.depth ≤ 1 := (Circuit.depth_oneGate _ _).le
    have h1 := Circuit.depth_comp_le ((topQ.comp allCodes).comp allInd) withConsts
    have h2 := Circuit.depth_comp_le (topQ.comp allCodes) allInd
    have h3 := Circuit.depth_comp_le topQ allCodes
    dsimp only [C]; omega
  · have hor_q : ∀ r : ℕ, (orAllOracle r).depthWith OracleOp.queryWeight = 0 := fun r => by
      induction r with
      | zero => exact Circuit.depthWith_oneGate _ _ _
      | succ r ih =>
        dsimp only [orAllOracle]
        refine Nat.eq_zero_of_le_zero ((Circuit.depthWith_comp_le _ _ _).trans ?_)
        rw [Circuit.depthWith_oneGate, OracleOp.queryWeight_base, zero_add]
        refine (Circuit.depthWith_append_le _ _ _).trans (max_le
          (by simp only [Circuit.depthWith_wiring, le_rfl]) ?_)
        exact (Circuit.depthWith_comp_le _ _ _).trans
          (by simp only [Circuit.depthWith_wiring, add_zero, ih, le_rfl])
    have hw_q : withConsts.depthWith OracleOp.queryWeight ≤ 0 := by
      dsimp only [withConsts, constPair]
      exact (Circuit.depthWith_append_le _ _ _).trans (max_le
        (by simp only [Circuit.depthWith_wiring, le_rfl])
        ((Circuit.depthWith_append_le _ _ _).trans (max_le
          (by simp only [Circuit.depthWith_oneGate, OracleOp.queryWeight_base, le_rfl])
          (by simp only [Circuit.depthWith_oneGate, OracleOp.queryWeight_base, le_rfl]))))
    have hind_q : allInd.depthWith OracleOp.queryWeight ≤ 1 :=
      Circuit.depthWith_pi_le OracleOp.queryWeight indGate
        fun _ => (Circuit.depthWith_oneGate _ _ _).le
    have hcodes_q : allCodes.depthWith OracleOp.queryWeight ≤ 0 :=
      Circuit.depthWith_pi_le OracleOp.queryWeight codeGate fun p => by
        dsimp only [codeGate, decodeBit]
        refine (Circuit.depthWith_comp_le _ _ _).trans ?_
        simp only [Circuit.depthWith_wiring, add_zero]
        exact (Circuit.depthWith_comp_le _ _ _).trans
          (by simp only [Circuit.depthWith_wiring, add_zero, hor_q, le_rfl])
    have htop_q : topQ.depthWith OracleOp.queryWeight = 1 :=
      Circuit.depthWith_oneGate _ _ _
    have h1 := Circuit.depthWith_comp_le OracleOp.queryWeight ((topQ.comp allCodes).comp allInd)
      withConsts
    have h2 := Circuit.depthWith_comp_le OracleOp.queryWeight (topQ.comp allCodes) allInd
    have h3 := Circuit.depthWith_comp_le OracleOp.queryWeight topQ allCodes
    dsimp only [C]; omega
  · have hB_le_m : B ≤ m := by nlinarith [Nat.mul_le_mul_left B hB_ge2]
    have hBkn : B * k ≤ n := (Nat.mul_le_mul_right k hB_le_m).trans hmk_le_n
    have hBn : B ≤ n := hB_le_m.trans (Nat.div_le_self n k)
    have hw_sz : withConsts.size = 2 := rfl
    have hind_sz : allInd.size = B * cG := by
      rw [Circuit.size_pi]; simp only [indGate, Circuit.size_oneGate, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hcodes_sz : allCodes.size ≤ B * k * (cG + 1) := by
      rw [Circuit.size_pi]
      refine (sum_le_sum (g := fun _ => cG + 1) fun p _ => ?_).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
      simp only [codeGate, decodeBit, Circuit.size_comp, Circuit.size_wiring, size_orAllOracle,
        zero_add]
      exact Nat.add_le_add_right ((List.length_filter_le _ _).trans_eq List.length_finRange) 1
    have htop_sz : topQ.size = 1 := rfl
    dsimp only [C]
    rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_comp, hw_sz, hind_sz, htop_sz]
    have h1 : B * cG ≤ cG * n := by rw [mul_comm]; exact Nat.mul_le_mul_left cG hBn
    have h2 : B * k * (cG + 1) ≤ (cG + 1) * n := by
      rw [mul_comm]; exact Nat.mul_le_mul_left (cG + 1) hBkn
    have hsum_sz : 2 + (B * cG + (allCodes.size + 1)) ≤ (2 * cG + 4) * n := by
      have hn4 : 4 ≤ n := by linarith
      calc 2 + (B * cG + (allCodes.size + 1))
          ≤ 3 + cG * n + (cG + 1) * n := by omega
        _ ≤ n + cG * n + (cG + 1) * n := by omega
        _ = (2 * cG + 2) * n := by ring
        _ ≤ (2 * cG + 4) * n := Nat.mul_le_mul_right n (by omega)
    exact hsum_sz.trans (calc (2 * cG + 4) * n
        ≤ (6 * cG + 4) * n := Nat.mul_le_mul_right n (by omega)
      _ ≤ (6 * cG + 4) * (k * n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left n hk)
      _ = (6 * cG + 4) * k * n := (mul_assoc _ _ _).symm)
  · have hB_le_m : B ≤ m := by nlinarith [Nat.mul_le_mul_left B hB_ge2]
    have hBkn : B * k ≤ n := (Nat.mul_le_mul_right k hB_le_m).trans hmk_le_n
    have hBBkn : B * (B + 1) * k ≤ 4 * n :=
      calc B * (B + 1) * k ≤ 4 * m * k := Nat.mul_le_mul_right k hBB_le
        _ = 4 * (m * k) := by ring
        _ ≤ 4 * n := Nat.mul_le_mul_left 4 hmk_le_n
    have hw_w : withConsts.totalFanIn = 0 := rfl
    have hind_w : allInd.totalFanIn = B * cG * ((B + 1) * k) := by
      dsimp only [allInd, Circuit.totalFanIn]
      rw [Circuit.cost_program_pi]
      have h1 : ∀ p : Fin (B * cG),
          (indGate p).program.cost oracleSignature.Arity = (B + 1) * k :=
        fun _ => Circuit.cost_program_oneGate (σ := oracleSignature) (.query ((B + 1) * k)) _ _
      rw [sum_congr rfl fun p _ => h1 p, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hcodes_w : allCodes.totalFanIn ≤ B * k * (2 * cG) := by
      dsimp only [allCodes, Circuit.totalFanIn]
      rw [Circuit.cost_program_pi]
      refine (sum_le_sum (g := fun _ => 2 * cG) fun p _ => ?_).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
      dsimp only [codeGate, decodeBit]
      rw [Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_wiring,
        Circuit.cost_program_wiring, zero_add, zero_add]
      change (orAllOracle _).totalFanIn ≤ 2 * cG
      rw [totalFanIn_orAllOracle]
      exact Nat.mul_le_mul_left 2 ((List.length_filter_le _ _).trans_eq List.length_finRange)
    have htop_w : topQ.totalFanIn = B * k :=
      Circuit.cost_program_oneGate (σ := oracleSignature) (.query (B * k)) id _
    dsimp only [C, Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_comp]
    change withConsts.totalFanIn + (allInd.totalFanIn + (allCodes.totalFanIn + topQ.totalFanIn)) ≤ _
    rw [hw_w, hind_w, htop_w]
    have hind_le : B * cG * ((B + 1) * k) ≤ 4 * cG * n :=
      calc B * cG * ((B + 1) * k) = cG * (B * (B + 1) * k) := by ring
        _ ≤ cG * (4 * n) := Nat.mul_le_mul_left cG hBBkn
        _ = 4 * cG * n := by ring
    have hcodes_le : B * k * (2 * cG) ≤ 2 * cG * n := by
      rw [mul_comm (B * k)]; exact Nat.mul_le_mul_left (2 * cG) hBkn
    have hsum_w : 0 + (B * cG * ((B + 1) * k) + (allCodes.totalFanIn + B * k)) ≤
        (6 * cG + 4) * n := by
      calc 0 + (B * cG * ((B + 1) * k) + (allCodes.totalFanIn + B * k))
          ≤ 4 * cG * n + 2 * cG * n + n := by omega
        _ = (6 * cG + 1) * n := by ring
        _ ≤ (6 * cG + 4) * n := Nat.mul_le_mul_right n (by omega)
    exact hsum_w.trans (calc (6 * cG + 4) * n
        ≤ (6 * cG + 4) * (k * n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left n hk)
      _ = (6 * cG + 4) * k * n := (mul_assoc _ _ _).symm)
  · have hsqrt_ge2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by linarith)
    have hsqrt_m : Nat.sqrt (m - 1) ≤ Nat.sqrt n :=
      Nat.sqrt_le_sqrt ((Nat.sub_le m 1).trans (Nat.div_le_self n k))
    have hB1_le : (B + 1) * k ≤ 3 * k * Nat.sqrt n :=
      calc (B + 1) * k ≤ (3 * Nat.sqrt n) * k := Nat.mul_le_mul_right k (by dsimp only [B]; omega)
        _ = 3 * k * Nat.sqrt n := by ring
    have hcomp_q : ∀ {a b c ℓ : ℕ} {d : Circuit oracleSignature b c}
        {e : Circuit oracleSignature a b},
        d.QueryArityAtMost ℓ → e.QueryArityAtMost ℓ → (d.comp e).QueryArityAtMost ℓ :=
      fun hd he => hd.comp he
    have happ_q : ∀ {a b c ℓ : ℕ} {d : Circuit oracleSignature a b}
        {e : Circuit oracleSignature a c},
        d.QueryArityAtMost ℓ → e.QueryArityAtMost ℓ → (d.append e).QueryArityAtMost ℓ :=
      fun hd he => hd.append he
    have hone_q : ∀ {a ℓ : ℕ} (op : OracleOp) (args : Fin op.arity → Fin a),
        op.queryArity ≤ ℓ → (Circuit.oneGate (σ := oracleSignature) op args).QueryArityAtMost ℓ :=
      fun _ _ h => (Circuit.queryArityAtMost_oneGate _ _ _).2 h
    have hpi_q : ∀ {a b ℓ : ℕ} (cs : Fin b → Circuit oracleSignature a 1),
        (∀ i, (cs i).QueryArityAtMost ℓ) → (Circuit.pi cs).QueryArityAtMost ℓ := by
      intro a b ℓ cs hcs
      induction b with
      | zero => trivial
      | succ b ih => exact happ_q (ih (fun i => cs i.castSucc) fun i => hcs i.castSucc) (hcs _)
    have hor_qa : ∀ (r ℓ : ℕ), (orAllOracle r).QueryArityAtMost ℓ := fun r ℓ => by
      induction r with
      | zero => exact hone_q _ _ (Nat.zero_le ℓ)
      | succ r ih =>
        exact hcomp_q (hone_q _ _ (Nat.zero_le ℓ)) (happ_q trivial (hcomp_q ih trivial))
    refine hcomp_q (hcomp_q (hcomp_q ?_ ?_) ?_) ?_
    · exact hone_q _ _ ((Nat.mul_le_mul_right k (Nat.le_succ B)).trans hB1_le)
    · exact hpi_q codeGate fun _ => hcomp_q (hcomp_q (hor_qa _ _) trivial) trivial
    · exact hpi_q indGate fun _ => hone_q _ _ hB1_le
    · exact happ_q trivial (happ_q (hone_q _ _ (Nat.zero_le _)) (hone_q _ _ (Nat.zero_le _)))

/-! ### Unconditional witness 1: `parity` and near-linear threshold wires -/

/-- Complement preserves `StronglyDownwardSelfReducible`: negate the single output wire at the top
and negate each oracle query's output wire. -/
private theorem StronglyDownwardSelfReducible.compl {A : Language Bool} {s : ℕ → ℕ}
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (h : StronglyDownwardSelfReducible A s) :
    StronglyDownwardSelfReducible Aᶜ s := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := h
  refine ⟨ε₀, 2 * a + 3, hε₀, fun ε hε hε_le => ?_⟩
  obtain ⟨c, hc⟩ := hred ε hε hε_le
  let impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1
    | .base op => Circuit.oneGate (σ := oracleSignature) (.base op) id
    | .query q =>
      (Circuit.oneGate (σ := oracleSignature) (.base .not) id).comp
        (Circuit.oneGate (σ := oracleSignature) (.query q) id)
  refine ⟨2 * c + 2, ?_⟩
  filter_upwards [hc, hs, eventually_ge_atTop 2] with n ⟨hmn, C, hCc, hCd, hCsz, hCw, hCq⟩ hsn hn2
  have hε_lt1 : ε < 1 := by
    by_contra hge1
    have : n ≤ ⌊(n : ℝ) ^ ε⌋₊ := by
      have hr : (n : ℝ) ≤ (n : ℝ) ^ ε :=
        by conv_lhs => rw [← Real.rpow_one (n : ℝ)]
           exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
             (not_lt.1 hge1)
      exact Nat.le_floor hr
    omega
  let D : Circuit oracleSignature n 1 :=
    (Circuit.oneGate (σ := oracleSignature) (.base .not) id).comp (C.simulate impl)
  have hDc : D.Computes (oracleInterpretation Aᶜ) (single (Aᶜ.slice n)) := fun x => by
    funext o; rw [Subsingleton.elim o 0]
    dsimp only [D]
    rw [Circuit.eval_comp, Circuit.eval_oneGate]
    have he := C.eval_simulate (I := oracleInterpretation A) (J := oracleInterpretation Aᶜ) impl
      fun op => by
        cases op with
        | base _ =>
          intro y; funext o'; rw [Subsingleton.elim o' 0]; rfl
        | query q =>
          intro y; funext o'; rw [Subsingleton.elim o' 0]
          simp only [impl, Circuit.eval_comp, Circuit.eval_oneGate, oracleInterpretation_base,
            oracleInterpretation_query, interpretation, id_eq, Language.slice_compl, Bool.not_not,
            single_apply]
    simp only [oracleInterpretation_base, interpretation, id_eq, congrFun he x, hCc x,
      single_apply, Language.slice_compl]
  have hDd : D.depth ≤ ⌈((2 * a + 3 : ℕ) : ℝ) / ε⌉₊ := by
    have h1 : D.depth ≤ 2 * C.depth + 1 := by
      dsimp only [D]
      have hsim_d : (C.simulate impl).depth ≤ 2 * C.depth :=
        (C.depth_simulate_le impl).trans (C.depthWith_le_mul_depth fun i => by
          cases (C.program.lines i).op with
          | base _ => simp only [impl, Circuit.depth_oneGate]; decide
          | query _ => dsimp only [impl]; circuit_bound)
      have hc_d := Circuit.depth_comp_le
        (Circuit.oneGate (σ := oracleSignature) (.base .not) id) (C.simulate impl)
      rw [Circuit.depth_oneGate] at hc_d
      omega
    have hceil : (2 * ⌈(a : ℝ) / ε⌉₊ + 1 : ℝ) ≤ ((2 * a + 3 : ℕ) : ℝ) / ε := by
      have hc1 : (⌈(a : ℝ) / ε⌉₊ : ℝ) ≤ (a : ℝ) / ε + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h1e : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
      push_cast
      calc (2 * ⌈(a : ℝ) / ε⌉₊ + 1 : ℝ) ≤ 2 * ((a : ℝ) / ε + 1) + 1 := by linarith
        _ = (2 * a : ℝ) / ε + 3 * 1 := by ring
        _ ≤ (2 * a : ℝ) / ε + 3 * (1 / ε) := by linarith
        _ = (2 * a + 3 : ℝ) / ε := by ring
    exact (h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hCd) 1)).trans
      (by exact_mod_cast hceil.trans (Nat.le_ceil _))
  have hDsz : D.size ≤ (2 * c + 2) * s n := by
    dsimp only [D]
    rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_simulate]
    have hle : C.program.cost (fun op => (impl op).size) ≤ 2 * C.size :=
      C.program.cost_le_mul fun op => by
        cases op <;> simp only [impl, circuit_simps] <;> decide
    nlinarith
  have hDw : D.totalFanIn ≤ (2 * c + 2) * s n := by
    dsimp only [D, Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_oneGate, Circuit.cost_program_simulate,
      Program.cost_eq_sum]
    have hsum : (∑ i : Fin C.size, (impl (C.program.lines i).op).program.cost
        oracleSignature.Arity) ≤ C.totalFanIn + C.size := by
      calc _ ≤ ∑ i : Fin C.size, ((C.program.lines i).op.arity + 1) := sum_le_sum fun i _ => by
            cases (C.program.lines i).op with
            | base op => rw [Circuit.cost_program_oneGate]; exact Nat.le_succ _
            | query q =>
              dsimp only [impl]
              rw [Circuit.cost_program_comp, Circuit.cost_program_oneGate,
                Circuit.cost_program_oneGate]
        _ = C.totalFanIn + C.size := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
              Circuit.totalFanIn, Program.cost_eq_sum]
    change _ + 1 ≤ (2 * c + 2) * s n
    nlinarith
  have hDq : D.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ := by
    have hsim : (C.simulate impl).QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ :=
      queryArityAtMost_simulate C impl fun i => by
        have hi := Program.queryArityAtMost_iff.1 hCq i
        generalize (C.program.lines i).op = op at hi
        cases op with
        | base _ => exact (Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _)
        | query q =>
          exact Program.QueryArityAtMost.append
            ((Circuit.queryArityAtMost_oneGate _ _ _).2 hi)
            ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _))
    exact Circuit.QueryArityAtMost.comp
      ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _)) hsim
  exact ⟨hmn, D, hDc, hDd, hDsz, hDw, hDq⟩

/-- Canonical `1`-bit encoding of `Multiplicative (ZMod 2)` mapping `0 ↦ false`, `1 ↦ true`. -/
@[expose] def encZModTwo : Multiplicative (ZMod 2) ↪ BitString 1 :=
  ⟨fun g _ => decide (Multiplicative.toAdd g = 1), fun g₁ g₂ h => by
    have h0 : decide (Multiplicative.toAdd g₁ = 1) = decide (Multiplicative.toAdd g₂ = 1) :=
      congrFun h 0
    apply Multiplicative.toAdd.injective
    generalize Multiplicative.toAdd g₁ = a at h0
    generalize Multiplicative.toAdd g₂ = b at h0
    revert a b
    decide⟩

/-- On `n`-bit inputs, `groupWordLanguage encZModTwo` is the negation of `parity n`. -/
theorem slice_groupWordLanguage_encZModTwo (n : ℕ) (x : BitString n) :
    (groupWordLanguage encZModTwo).slice n x = !parity n x := by
  have htoAdd_prod : ∀ L : List (Multiplicative (ZMod 2)),
      Multiplicative.toAdd L.prod = (L.map Multiplicative.toAdd).sum := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.prod_cons, List.map_cons, List.sum_cons, toAdd_mul, ih]
  rw [Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff, Bool.not_eq_true',
    parity_eq_decide_weight, decide_eq_false_iff_not]
  have hdec : ∀ b : Bool, Multiplicative.toAdd (decodeGroupBlock encZModTwo fun _ => b) =
      (b.toNat : ZMod 2) := fun b => by
    cases b
    · have h0 := congrArg Multiplicative.toAdd (decodeGroupBlock_enc encZModTwo (.ofAdd 0))
      have he0 : encZModTwo (.ofAdd 0) = fun _ => false :=
        funext fun _ => decide_eq_false (by decide)
      rw [he0, toAdd_ofAdd] at h0
      exact h0
    · have h1 := congrArg Multiplicative.toAdd (decodeGroupBlock_enc encZModTwo (.ofAdd 1))
      have he1 : encZModTwo (.ofAdd 1) = fun _ => true := funext fun _ => decide_eq_true rfl
      rw [he1, toAdd_ofAdd] at h1
      exact h1
  have hsum : Multiplicative.toAdd
      ((List.ofFn fun i : Fin (n / 1) => decodeGroupBlock encZModTwo fun j : Fin 1 =>
        x ⟨i.val * 1 + j.val, by omega⟩).prod) = (BitString.weight x : ZMod 2) := by
    rw [htoAdd_prod, List.map_ofFn, List.sum_ofFn, BitString.weight_eq_sum_toNat,
      Nat.cast_sum]
    have hd1 : n / 1 = n := Nat.div_one _
    refine Finset.sum_bij
      (fun (i : Fin (n / 1)) _ => (⟨i.val, i.isLt.trans_eq hd1⟩ : Fin n))
      (fun _ _ => mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun (j : Fin n) _ =>
        ⟨(⟨j.val, j.isLt.trans_eq hd1.symm⟩ : Fin (n / 1)), mem_univ _, Fin.ext rfl⟩)
      fun i _ => ?_
    dsimp only [Function.comp_apply]
    have hfn : (fun j : Fin 1 => x ⟨i.val * 1 + j.val, by omega⟩) =
        fun _ => x ⟨i.val, i.isLt.trans_eq hd1⟩ :=
      funext fun j => by rw [Subsingleton.elim j 0]; congr 1; ext; simp
    rw [hfn, hdec]
  rw [← Multiplicative.toAdd.apply_eq_iff_eq, toAdd_one, hsum, ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero]
  omega

/-- **Strong downward self-reducibility of `parity`** [AllenderKoucky2010]: instantiated from
`Multiplicative (ZMod 2)` with 1-bit block encoding, whose identity word language is the complement
of `Language.ofSlices parity`. -/
theorem stronglyDownwardSelfReducible_parity :
    StronglyDownwardSelfReducible (Language.ofSlices parity) id := by
  have hcompl : (groupWordLanguage encZModTwo)ᶜ = Language.ofSlices parity := by
    ext w
    let x : BitString w.length := fun i => w[i.val]'i.isLt
    have hox : List.ofFn x = w := List.ofFn_getElem
    have hlhs : (w ∈ (groupWordLanguage encZModTwo)ᶜ) ↔
        (groupWordLanguage encZModTwo).slice w.length x = false := by
      rw [← Bool.not_eq_true, Language.slice_eq_true_iff, hox]; rfl
    have hrhs : (w ∈ Language.ofSlices parity) ↔ parity w.length x = true := by
      have h1 := Language.slice_eq_true_iff (L := Language.ofSlices parity) (x := x)
      rw [Language.slice_ofSlices, hox] at h1
      exact h1.symm
    rw [hlhs, hrhs, slice_groupWordLanguage_encZModTwo]
    cases parity w.length x <;> decide
  rw [← hcompl]
  exact (stronglyDownwardSelfReducible_groupWordLanguage le_rfl encZModTwo).compl
    (eventually_ge_atTop 1)

/-- **Parity is in `TC0Wires`**: `Threshold.parityCircuit n` has depth `3`, `O(n)` gates, and
`O(n ^ 2)` wires. -/
theorem parity_mem_TC0Wires : Language.ofSlices parity ∈ TC0Wires :=
  ACC0_subset_TC0Wires parity_mem_ACC0

/-- **Unconditional wire compression for parity in `TC⁰`** (instantiating [AllenderKoucky2010]):
for every `ε > 0`, there exist constants `d` and `c` such that for every `n ≥ 1`, `parity n` is
computed by a depth-`d` threshold circuit with at most `c * n ^ (1 + ε)` gates and at most
`c * n ^ (1 + ε)` wires, compressing the `Θ(n ^ 2)` wire count of `Threshold.parityCircuit` to
`O(n ^ (1 + ε))`. -/
theorem Threshold.exists_parity_totalFanIn_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (parity n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  have hmem : Language.ofSlices parity ∈ ConstDepthWires Threshold.interpretation :=
    TC0Wires_eq_constDepthWires_threshold ▸ parity_mem_TC0Wires
  obtain ⟨d₀, c₀, hev⟩ := stronglyDownwardSelfReducible_parity.exists_constDepthWires_le
    Threshold.ofUnbounded hmem hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let B : ℕ := (Finset.range N).sup fun k =>
    max (Threshold.parityCircuit k).size (Threshold.parityCircuit k).totalFanIn
  refine ⟨max d₀ 3, max c₀ B, fun n hn1 => ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨D, hDc, hDd, hDsz, hDw⟩ := hN n hn
    rw [Language.slice_ofSlices] at hDc
    dsimp only [id] at hDsz hDw
    have hrpow : (c₀ : ℝ) * (n : ℝ) * (n : ℝ) ^ ε ≤ (max c₀ B : ℕ) * (n : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add (Nat.cast_pos.2 hn1), Real.rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_left c₀ B)) (Nat.cast_nonneg n))
        (by positivity)
    exact ⟨D, hDc, hDd.trans (le_max_left d₀ 3), hDsz.trans hrpow, hDw.trans hrpow⟩
  · have hmemN : n ∈ Finset.range N := mem_range.2 (not_le.1 hn)
    have hB : max (Threshold.parityCircuit n).size (Threshold.parityCircuit n).totalFanIn ≤
        max c₀ B :=
      (le_sup (f := fun k =>
        max (Threshold.parityCircuit k).size (Threshold.parityCircuit k).totalFanIn) hmemN).trans
        (le_max_right c₀ B)
    have h1r : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
    refine ⟨Threshold.parityCircuit n, Threshold.computes_parityCircuit,
      Threshold.depth_parityCircuit_le.trans (le_max_right d₀ 3), ?_, ?_⟩
    · calc ((Threshold.parityCircuit n).size : ℝ)
          ≤ ((max c₀ B : ℕ) : ℝ) * 1 := by
            rw [mul_one]; exact_mod_cast (le_max_left _ _).trans hB
        _ ≤ ((max c₀ B : ℕ) : ℝ) * (n : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left h1r (Nat.cast_nonneg _)
    · calc ((Threshold.parityCircuit n).totalFanIn : ℝ)
          ≤ ((max c₀ B : ℕ) : ℝ) * 1 := by
            rw [mul_one]; exact_mod_cast (le_max_right _ _).trans hB
        _ ≤ ((max c₀ B : ℕ) : ℝ) * (n : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left h1r (Nat.cast_nonneg _)

/-! ### Unconditional witness 2: `s5WordLanguage` and class-separation bridges -/

/-- Explicit fixed-width binary encoding of permutations `σ : Equiv.Perm (Fin 5)` into `15` bits:
five 3-bit blocks giving the binary digits `(σ i).val.testBit j` for `i : Fin 5`, `j : Fin 3`. -/
@[expose] def encPermFive : Equiv.Perm (Fin 5) ↪ BitString 15 where
  toFun σ idx := (σ ⟨idx.val / 3, by omega⟩).val.testBit (idx.val % 3)
  inj' σ₁ σ₂ h := by
    ext i
    have hbit : ∀ j < 3, (σ₁ i).val.testBit j = (σ₂ i).val.testBit j := fun j hj => by
      have hp := congrFun h ⟨i.val * 3 + j, by omega⟩
      have hd : (i.val * 3 + j) / 3 = i.val := by
        rw [mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hj, add_zero]
      have hm : (i.val * 3 + j) % 3 = j := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simpa only [hd, hm] using hp
    have hlt1 : (σ₁ i).val < 8 := by have := (σ₁ i).isLt; omega
    have hlt2 : (σ₂ i).val < 8 := by have := (σ₂ i).isLt; omega
    have hb0 := hbit 0 (by decide)
    have hb1 := hbit 1 (by decide)
    have hb2 := hbit 2 (by decide)
    revert hb0 hb1 hb2
    have h1 := (σ₁ i).isLt
    have h2 := (σ₂ i).isLt
    generalize (σ₁ i).val = a at h1 hlt1
    generalize (σ₂ i).val = b at h2 hlt2
    interval_cases a <;> interval_cases b <;> decide

/-- **The `S₅` identity word language** (after
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7; Proposition 7, p. 11]): `15`-bit
block-encoded sequences of permutations in `Equiv.Perm (Fin 5)` whose product is the identity
permutation. -/
@[expose] noncomputable def s5WordLanguage : Language Bool :=
  groupWordLanguage encPermFive

/-- Definitional unfolding of `s5WordLanguage` as `groupWordLanguage encPermFive`. -/
theorem s5WordLanguage_eq : s5WordLanguage = groupWordLanguage encPermFive := by
  rfl

/-- **`s5WordLanguage ∈ NC¹`**
[Barrington1989; AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7]. -/
theorem s5WordLanguage_mem_NC_one : s5WordLanguage ∈ NC 1 :=
  groupWordLanguage_mem_NC_one (by decide) encPermFive

/-- **`s5WordLanguage` is strongly downward self-reducible** with linear gate and wire count and
depth `O(1 / ε)` (after [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]). -/
theorem stronglyDownwardSelfReducible_s5WordLanguage :
    StronglyDownwardSelfReducible s5WordLanguage id :=
  stronglyDownwardSelfReducible_groupWordLanguage (by decide) encPermFive

/-- A single-variable Boolean function `h : Bool → Bool` applied to input wire `v : Fin n`,
realized over any basis extending `Unbounded.signature` in depth `≤ 1`, size `≤ 1`, and wires
`≤ 1`. -/
private def projBitCircuit {τ : Signature} (φ : Unbounded.signature.Hom τ) {n : ℕ}
    (v : Fin n) (t e : Bool) : Circuit τ n 1 :=
  match t, e with
  | false, false => Unbounded.constCircuit φ false
  | true, true => Unbounded.constCircuit φ true
  | true, false => Circuit.wiring τ fun _ => v
  | false, true => Unbounded.notCircuit φ (Circuit.wiring τ fun _ => v)

private theorem eval_projBitCircuit {τ : Signature} {I : Interpretation τ Bool}
    (φ : Unbounded.signature.Hom τ) [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    (v : Fin n) (t e : Bool) (x : BitString n) :
    (projBitCircuit φ v t e).eval I x 0 = if x v then t else e := by
  cases t <;> cases e <;> dsimp only [projBitCircuit]
  · simp only [Unbounded.eval_constCircuit, ite_self]
  · rw [Unbounded.eval_notCircuit, Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases x v <;> rfl
  · rw [Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases x v <;> rfl
  · simp only [Unbounded.eval_constCircuit, ite_self]

/-- Depth-`1`, linear-size projection reducing a width-`5` permutation program `P` that `σ`-computes
`f` (with `σ ≠ 1`) to a `(P.toList.length + 1) * 15`-bit slice of `s5WordLanguage`. -/
private theorem exists_barrington_projection {τ : Signature} {I : Interpretation τ Bool}
    (φ : Unbounded.signature.Hom τ) [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    {σ : Equiv.Perm (Fin 5)} (hσ : σ ≠ 1) {f : BooleanFunction n}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin 5))) (hP : P.Computes σ f) :
    ∃ red : Circuit τ n ((P.toList.length + 1) * 15),
      (∀ x, s5WordLanguage.slice ((P.toList.length + 1) * 15) (red.eval I x) = f x) ∧
      red.depth ≤ 1 ∧
      red.size ≤ (P.toList.length + 1) * 15 ∧
      red.totalFanIn ≤ (P.toList.length + 1) * 15 := by
  let ℓ := P.toList.length
  let M := (ℓ + 1) * 15
  let redBit (idx : Fin M) : Circuit τ n 1 :=
    let blk := idx.val / 15
    let bit : Fin 15 := ⟨idx.val % 15, Nat.mod_lt idx.val (by decide)⟩
    if h0 : blk = 0 then
      Unbounded.constCircuit φ (encPermFive σ⁻¹ bit)
    else
      let inst := P.toList[blk - 1]'(by
        have : blk < ℓ + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact idx.isLt)
        omega)
      projBitCircuit φ inst.var (encPermFive (inst.select true) bit)
        (encPermFive (inst.select false) bit)
  let red : Circuit τ n M := Circuit.pi redBit
  refine ⟨red, fun x => ?_, ?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff, s5WordLanguage, slice_groupWordLanguage_eq_true_iff]
    have hdiv : M / 15 = ℓ + 1 := Nat.mul_div_cancel _ (by decide)
    have hd : ∀ (i : ℕ) (t : Fin 15), (i * 15 + t.val) / 15 = i := fun i t => by
      rw [mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt t.isLt, add_zero]
    have hm : ∀ (i : ℕ) (t : Fin 15), (i * 15 + t.val) % 15 = t.val := fun i t => by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    have hlist : (List.ofFn fun i : Fin (M / 15) => decodeGroupBlock encPermFive fun t : Fin 15 =>
        red.eval I x ⟨i.val * 15 + t.val, by
          have h1 : (i.val + 1) * 15 ≤ (M / 15) * 15 := Nat.mul_le_mul_right 15 i.isLt
          have h2 : (M / 15) * 15 ≤ M := Nat.mul_comm 15 _ ▸ Nat.mul_div_le _ _
          nlinarith [t.isLt]⟩) =
        σ⁻¹ :: P.toList.map (·.eval x) :=
      List.ext_getElem
        (by simp only [List.length_ofFn, List.length_cons, List.length_map, hdiv]; rfl)
        fun i h₁ h₂ => by
          rw [List.getElem_ofFn]
          rcases i with _ | j
          · rw [List.getElem_cons_zero]
            have henc : (fun t : Fin 15 => red.eval I x
                ⟨0 * 15 + t.val, by dsimp only [M]; linarith [t.isLt]⟩) =
                encPermFive σ⁻¹ := funext fun t => by
              simp only [red, Circuit.eval_pi, redBit, hd 0 t, hm 0 t, ↓reduceDIte,
                Unbounded.eval_constCircuit]
            rw [henc, decodeGroupBlock_enc]
          · rw [List.getElem_cons_succ, List.getElem_map]
            have hj_lt : j < ℓ := by
              simp only [List.length_cons, List.length_map] at h₂; omega
            have henc : (fun t : Fin 15 => red.eval I x
                ⟨(j + 1) * 15 + t.val, by
                  have : (j + 2) * 15 ≤ (ℓ + 1) * 15 := Nat.mul_le_mul_right 15 (by omega)
                  dsimp only [M]; linarith [t.isLt]⟩) =
                encPermFive (P.toList[j].eval x) := funext fun t => by
              simp only [red, Circuit.eval_pi, redBit, hd (j + 1) t, hm (j + 1) t,
                Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, eval_projBitCircuit,
                Instruction.eval]
              cases x P.toList[j].var <;> rfl
            rw [henc, decodeGroupBlock_enc]
    rw [hlist, List.prod_cons, ← MonoidProgram.eval_eq_prod, hP x]
    have hσ_inv : σ⁻¹ ≠ 1 := inv_ne_one.2 hσ
    cases f x
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hσ_inv]
    · simp only [↓reduceIte, inv_mul_cancel]
  · refine Circuit.depth_pi_le redBit fun idx => ?_
    dsimp only [redBit]
    split_ifs
    · exact Unbounded.depth_constCircuit_le _
    · dsimp only [projBitCircuit]
      split
      · exact Unbounded.depth_constCircuit_le false
      · exact Unbounded.depth_constCircuit_le true
      · simp only [Circuit.depth_wiring, zero_le_one]
      · exact (Unbounded.depth_notCircuit_le _).trans (by simp only [Circuit.depth_wiring, le_rfl])
  · rw [Circuit.size_pi]
    refine (sum_le_sum (g := fun _ => 1) fun idx _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
    dsimp only [redBit]
    split_ifs
    · exact (Unbounded.size_constCircuit _).le
    · dsimp only [projBitCircuit]
      split <;> simp only [Unbounded.size_constCircuit, Circuit.size_wiring,
        Unbounded.size_notCircuit, le_rfl, zero_le_one]
  · have hproj_w : ∀ (v : Fin n) (t e : Bool), (projBitCircuit φ v t e).totalFanIn ≤ 1 := by
      intro v t e
      cases t <;> cases e <;> dsimp only [projBitCircuit]
      · exact (totalFanIn_constCircuit φ false).le.trans zero_le_one
      · dsimp only [Unbounded.notCircuit, Circuit.totalFanIn]
        rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, zero_add]
        have : ((Circuit.oneGate (σ := Unbounded.signature) .not
            fun _ => (0 : Fin 1)).mapOp φ).totalFanIn = 1 := by
          rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
            Circuit.cost_program_oneGate (σ := Unbounded.signature)]
        exact this.le
      · exact zero_le_one
      · exact (totalFanIn_constCircuit φ true).le.trans zero_le_one
    rw [Circuit.totalFanIn, Circuit.cost_program_pi]
    refine (sum_le_sum (g := fun _ => 1) fun idx _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
    change (redBit idx).totalFanIn ≤ 1
    dsimp only [redBit]
    split_ifs
    · exact (totalFanIn_constCircuit φ _).le.trans zero_le_one
    · exact hproj_w _ _ _

private theorem exists_constDepth_of_s5WordLanguage_circuits {τ : Signature}
    {I : Interpretation τ Bool} (φ : Unbounded.signature.Hom τ)
    [φ.Preserves Unbounded.interpretation I]
    {dS : ℕ} {pS : ℕ → ℕ} (hpS : PolynomiallyBounded pS)
    (CS : ∀ n, Circuit τ n 1) (hCS_c : ∀ n, (CS n).Computes I (single (s5WordLanguage.slice n)))
    (hCS_d : ∀ n, (CS n).depth ≤ dS) (hCS_sz : ∀ n, (CS n).size ≤ pS n)
    {L : Language Bool} (hL : L ∈ NC 1) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, ∃ D : Circuit τ n 1,
      D.Computes I (single (L.slice n)) ∧ D.depth ≤ dS + 1 ∧ D.size ≤ s n ∧
      ((∀ m, (CS m).totalFanIn ≤ pS m) → D.totalFanIn ≤ s n) := by
  let σ : Equiv.Perm (Fin 5) := ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm
  have hσ : Equiv.Perm.IsFiveCycle σ := Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  obtain ⟨sB, hsB, hB⟩ := exists_monoidProgram_computes_of_mem_NC_one hL
  obtain ⟨aP, kP, hkP⟩ := polynomiallyBounded_iff_le.1 hpS
  refine ⟨fun n => 15 * (sB n + 1) + aP * (15 * (sB n + 1) + 1) ^ kP + 1, by fun_prop, fun n => ?_⟩
  rcases n with _ | n
  · refine ⟨Unbounded.constCircuit φ (L.slice 0 Fin.elim0), fun x => funext fun o => ?_,
      (Unbounded.depth_constCircuit_le _).trans (by omega),
      (Unbounded.size_constCircuit _).le.trans (by beta_reduce; omega),
      fun _ => (totalFanIn_constCircuit φ _).le.trans (Nat.zero_le _)⟩
    rw [Subsingleton.elim o 0, Unbounded.eval_constCircuit, single_apply,
      Subsingleton.elim x Fin.elim0]
  · have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    obtain ⟨P, hPlen, hPcomp⟩ := hB (n + 1) σ hσ
    obtain ⟨red, hred_eval, hred_d, hred_sz, hred_w⟩ :=
      exists_barrington_projection (I := I) φ hσ.ne_one P hPcomp
    let M := (P.toList.length + 1) * 15
    have hM_le : M ≤ 15 * (sB (n + 1) + 1) := by dsimp only [M]; linarith
    have hpM : pS M ≤ aP * (15 * (sB (n + 1) + 1) + 1) ^ kP :=
      (hkP M).trans (Nat.mul_le_mul_left aP (Nat.pow_le_pow_left (by omega) kP))
    refine ⟨(CS M).comp red, fun x => funext fun o => ?_,
      (Circuit.depth_comp_le _ _).trans (by linarith [hCS_d M]), ?_, fun hCS_w => ?_⟩
    · rw [Subsingleton.elim o 0, Circuit.eval_comp, congrFun (hCS_c M _) 0, single_apply,
        single_apply, hred_eval]
    · rw [Circuit.size_comp]; have := (hCS_sz M).trans hpM; beta_reduce; linarith
    · rw [Circuit.totalFanIn, Circuit.cost_program_comp]
      have := (hCS_w M).trans hpM
      change red.totalFanIn + (CS M).totalFanIn ≤ _
      beta_reduce; linarith

/-- **Barrington `NC⁰`-projection hardness of `s5WordLanguage` (wire-bounded form)**
[Barrington1989; AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7]: if
`s5WordLanguage` belongs to `ConstDepthWires I` for any basis extending `Unbounded.interpretation`,
then `NC 1 ⊆ ConstDepthWires I`. -/
theorem NC_one_subset_constDepthWires_of_s5WordLanguage_mem {τ : Signature}
    {I : Interpretation τ Bool} (φ : Unbounded.signature.Hom τ)
    [φ.Preserves Unbounded.interpretation I] (hS5 : s5WordLanguage ∈ ConstDepthWires I) :
    NC 1 ⊆ ConstDepthWires I := by
  obtain ⟨dS, pS, hpS, hCS⟩ := hS5
  choose CS hCS_c hCS_d hCS_sz hCS_w using hCS
  intro L hL
  obtain ⟨s, hs, hC⟩ :=
    exists_constDepth_of_s5WordLanguage_circuits φ hpS CS hCS_c hCS_d hCS_sz hL
  exact ⟨dS + 1, s, hs, fun n =>
    let ⟨D, hc, hd, hsz, hw⟩ := hC n
    ⟨D, hc, hd, hsz, hw hCS_w⟩⟩

/-- **Barrington `NC⁰`-projection hardness of `s5WordLanguage` (gate form)**: if `s5WordLanguage`
belongs to `ConstDepth I` for any basis extending `Unbounded.interpretation`, then
`NC 1 ⊆ ConstDepth I`. -/
theorem NC_one_subset_constDepth_of_s5WordLanguage_mem {τ : Signature}
    {I : Interpretation τ Bool} (φ : Unbounded.signature.Hom τ)
    [φ.Preserves Unbounded.interpretation I] (hS5 : s5WordLanguage ∈ ConstDepth I) :
    NC 1 ⊆ ConstDepth I := by
  obtain ⟨dS, pS, hpS, hCS⟩ := ConstDepth.mem_iff.1 hS5
  choose CS hCS_c hCS_d hCS_sz using hCS
  intro L hL
  obtain ⟨s, hs, hC⟩ :=
    exists_constDepth_of_s5WordLanguage_circuits φ hpS CS hCS_c hCS_d hCS_sz hL
  exact ConstDepth.mem_iff.2 ⟨dS + 1, s, hs, fun n =>
    let ⟨D, hc, hd, hsz, _⟩ := hC n
    ⟨D, hc, hd, hsz⟩⟩

/-- **Unconditional non-membership `s5WordLanguage ∉ AC⁰`**: `parity ∈ NC 1 \ AC0` reduces to
`s5WordLanguage` via Barrington's theorem. -/
theorem s5WordLanguage_notMem_AC0 : s5WordLanguage ∉ AC0 :=
  fun h => parity_notMem_AC0
    (NC_one_subset_constDepth_of_s5WordLanguage_mem (Signature.Hom.id _) h
      (ACC0_subset_NC_one parity_mem_ACC0))

/-- **Allender–Koucký separation bridge for gate-bounded `TC⁰` vs. `NC¹`** [AllenderKoucky2010]:
if there is a single constant `ε > 0` (independent of `d`) such that for every depth `d` and
constant `c`, infinitely many input lengths `n` require more than `c * n ^ (1 + ε)` gates in
depth-`d` threshold circuits computing `s5WordLanguage`, then `TC0 ≠ NC 1`.

Note that `TC0` in `CslibFrontier/Computability/Circuit/Boolean/TC0.lean` bounds only gate count
(`ConstDepth`) and permits unbounded gate fan-in and wire multiplicity (`LT⁰`), whereas `TC0Wires`
enforces polynomial wire count (`Circuit.totalFanIn`, matching Allender–Koucký's wire-count measure
for `TC⁰`). Because `TC0 ⊆ NC 1` is not established for unbounded wire multiplicity, this gate-count
variant concludes `TC0 ≠ NC 1`; see
`TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound` for the strict wire-bounded
separation `TC0Wires ⊂ NC 1`. -/
theorem TC0_ne_NC_one_of_s5WordLanguage_size_lower_bound {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.size) :
    TC0 ≠ NC 1 := fun heq =>
  notMem_TC0_of_size_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hε hlb
    (heq ▸ s5WordLanguage_mem_NC_one)

/-- **Allender–Koucký separation bridge for wire-bounded `TC⁰` vs. `NC¹`** [AllenderKoucky2010]:
if there is a single constant `ε > 0` (independent of `d`) such that for every depth `d` and
constant `c`, infinitely many input lengths `n` require more than `c * n ^ (1 + ε)` wires in
depth-`d` threshold circuits computing `s5WordLanguage`, then `TC0Wires ⊂ NC 1`. -/
theorem TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    TC0Wires ⊂ NC 1 :=
  (Set.ssubset_iff_of_subset TC0Wires_subset_NC_one).2 ⟨s5WordLanguage, s5WordLanguage_mem_NC_one,
    notMem_TC0Wires_of_totalFanIn_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hε hlb⟩

/-- **Allender–Koucký separation bridge for `ACC⁰` vs. `NC¹`** [AllenderKoucky2010]: if there is a
single constant `ε > 0` (independent of `q` and `d`) such that for every modulus `q ≥ 2`, depth
`d`, and constant `c`, infinitely many input lengths `n` require more than `c * n ^ (1 + ε)` wires
in depth-`d` `AC⁰[q]` circuits computing `s5WordLanguage`, then `ACC0 ⊂ NC 1`. -/
theorem ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ q ≥ 2, ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Unbounded.extSignature n 1,
      D.Computes (Unbounded.extInterpretation (modGate q)) (single (s5WordLanguage.slice n)) →
        D.depth ≤ d → (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    ACC0 ⊂ NC 1 :=
  (Set.ssubset_iff_of_subset ACC0_subset_NC_one).2 ⟨s5WordLanguage, s5WordLanguage_mem_NC_one,
    notMem_ACC0_of_totalFanIn_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hε hlb⟩

end Cslib.Circuits.Boolean
