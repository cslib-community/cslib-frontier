/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.ApproxSum.Discriminators
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ForsterDepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.GoldmannHastadRazborov
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.HalfspaceDiscrepancy
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.MajorityInnerProduct
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Computability.Communication.RazborovSherstov
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Communication.Newman
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Depth-2 Threshold Weight Hierarchy and `PP^{cc} ⊂ UPP^{cc}`

This module establishes the complete unconditional depth-two threshold weight hierarchy and the
exponential separation between weakly-unbounded-error (`PP^{cc}`) and unbounded-error (`UPP^{cc}`)
two-party communication complexity, reusing the canonical `CslibFrontier` circuit and communication
models (`MajDepth 2`, `MajOfMajClass`, `MajOfThrClass`, `ThrOfPolyThrClass`, `ThrOfSymClass`,
`ConstDepthAt WeightedThreshold.interpretation 2`, `PatternMatrix`, `UPPCC`):

1. **Canonical depth-2 collapse and exact-threshold collapse:**
   * `MajDepth 2 = MajOfMajClass = MajOfThrClass` (bridging canonical `Circuit Threshold.signature`
     depth-2 circuits to `GoldmannHastadRazborov.majOfThrClass_eq_majOfMajClass`
     [GoldmannHastadRazborov1992], [Hofmeister1996]).
   * `OrOfEmajClass ⊆ MajOfMajClass` and `MajOfEthrClass = MajOfMajClass`: since every exact
     threshold gate `1[S(x) = θ]` decomposes as `1[S(x) ≥ θ] + 1[-S(x) ≥ -θ] - 1`, unweighted
     `OR ∘ EMAJ` and `MAJ ∘ ETHR_∞` collapse into `MAJ ∘ MAJ = MAJ ∘ THR_∞` [HansenPodolskii2010].
   * `MajOfThrClass ⊆ ThrOfPolyThrClass ⊆ ConstDepthAt WeightedThreshold.interpretation 2`.
2. **Beigel's PTF weight bound on `ODD-MAX-BIT` (`OMB_m`)** ([Beigel1994]):
   * Using an explicit discrete Lagrange jump lemma on quadratic nodes `t_k = 12 k² + 1` paired
     with multi-block Minsky–Papert symmetrization (`MinskyPapert.lean`), every degree-`d` real
     polynomial sign-representing `omb m` (even with additive noise `ε`) has dynamic range at least
     `2 ^ (m / (24 * d ^ 2 + 2))` (`beigel_omb_noisy_bound`, `beigel_omb_ptf_range_ge`,
     `beigel_omb_ptf_weight_ge`), and `omb m` cannot be `(1 - δ)`-approximated in degree `d` when
     `2 / δ < 2 ^ (m / (24 * d ^ 2 + 2))` (`not_isApproxByDegree_omb`).
3. **Pattern-matrix `MAJ ∘ THR_∞` lower bounds, `MajOfThrClass ⊂ ThrOfPolyThrClass`,
   `PP^{cc} ⊂ UPP^{cc}`, and `2^{Ω(n^{1/3})}` bounds on `tribes ∘ PM`:**
   * Combining `PatternMatrix.abs_sum_mul_patternMatrix_le` with `MajorityInnerProduct`'s
     dyadic-prefix Lindsey lemma (`abs_sum_mul_halfspace_le`) yields a universal generalized
     discrepancy lower bound for `MajOfGtGate` and `MajOfThrGate` computing any `patternFun n k f`.
   * Instantiating on `omb (26 * r ^ 3)` gives an explicit function in linear-size `THR_∞ ∘ MAJ_4`
     (`ThrOfPolyThrClass`) and `O(log n)` `UPP^{cc}` requiring `2^{Ω(n^{1/3})}` top `ℓ₁`-weight
     in `MAJ ∘ THR_∞` and `Ω(n^{1/3})` cost in `PP^{cc}` [BuhrmanVereshchaginDeWolf2007],
     [Sherstov2011PatternMatrix], [BabaiFranklSimon1986].
   * Instantiating on `BitString.tribes (4 * m ^ 2) m` gives Sherstov's `2^{Ω(n^{1/3})}`
     `MAJ ∘ THR_∞` and `Ω(n^{1/3})` `PP^{cc}` lower bounds on `tribes ∘ PM`
     [Sherstov2011PatternMatrix] (sharpening the original `2^{Ω(n^{1/5})}` bound
     [Sherstov2007]).
4. **Chattopadhyay–Mande `DL-EQ` exponential sign-rank and `THR_∞ ∘ MAJ ⊂ THR_∞ ∘ THR_∞`**
   ([ChattopadhyayMande2018]):
   * Exact primal–dual characterization of robust Forster sign-rank for XOR functions via
     Hahn–Banach separation, paired with Krause–Pudlák `NOR_k` block averaging, conjunction-basis
     approximation, deterministic-`OMB` pair restriction, and our noisy Beigel jump lemma, proves
     `2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t))` (`2^{Ω(n^{1/4})}`) for the explicit
     decision list of Equalities computable by `2 m + 1` gates in
     `ConstDepthAt WeightedThreshold.interpretation 2`, yielding
     `ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2` and
     `¬ ConstDepthAt WeightedThreshold.interpretation 2 ⊆ ThrOfSymClass`.

## References

* [L. Babai, P. Frankl, J. Simon, *Complexity classes in communication complexity
  theory*][BabaiFranklSimon1986]
* [R. Beigel, *Perceptrons, PP, and the polynomial hierarchy*][Beigel1994]
* [H. Buhrman, N. Vereshchagin, R. de Wolf, *On computation and communication with small
  bias*][BuhrmanVereshchaginDeWolf2007]
* [A. Chattopadhyay, N. S. Mande, *A short list of equalities induces large
  sign-rank*][ChattopadhyayMande2018]
* [M. Goldmann, J. Håstad, A. Razborov, *Majority gates vs. general weighted threshold
  gates*][GoldmannHastadRazborov1992]
* [K. A. Hansen, V. V. Podolskii, *Exact threshold circuits*][HansenPodolskii2010]
* [T. Hofmeister, *A note on the simulation of exponential threshold weights*][Hofmeister1996]
* [A. A. Sherstov, *Separating AC⁰ from depth-2 majority circuits*][Sherstov2007]
* [A. A. Sherstov, *The pattern matrix method*][Sherstov2011PatternMatrix]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Polynomial Cslib.Communication
open scoped BigOperators

/-! ### 1. Canonical Depth-2 Threshold Bridges and Exact-Threshold Collapse -/

/-- **`THR_∞ ∘ THR_{poly} ⊆ THR_∞ ∘ THR_∞` (`ConstDepthAt WeightedThreshold.interpretation 2`)**:
every `ThrOfPolyThrGate n` is realized gate-for-gate by `WeightedThreshold.depthTwo` of depth at
most `2` and size `C.gateCount + 1`. -/
theorem thrOfPolyThrClass_subset_realThrDepth_two :
    ThrOfPolyThrClass ⊆
      (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨fun n => s n + 1, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hg, -, heval⟩ := hL n
  let top : Op := ⟨C.gateCount, C.topWeight, C.topThreshold⟩
  let bot : Fin C.gateCount → Op := fun j =>
    ⟨n, fun a => (C.bottomWeight j a : ℝ), (C.bottomThreshold j : ℝ)⟩
  let D : Circuit WeightedThreshold.signature n 1 := depthTwo top bot (fun _ => id)
  refine ⟨D, fun x => funext fun o => ?_, depth_depthTwo_le _ _ _, ?_⟩
  · classical
    rw [Subsingleton.elim o 0, single_apply]
    change (depthTwo top bot (fun _ => id)).eval interpretation x 0 =
      decide (List.ofFn x ∈ L)
    rw [eval_depthTwo, interpretation_eq_ltfEval]
    simp only [id_eq]
    have hbot : (fun j : Fin C.gateCount => interpretation (bot j) (fun a => x a)) =
        fun j => intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x := by
      funext j
      rw [interpretation_eq_ltfEval, ltfEval_intCast]
    rw [hbot]
    change C.eval x = decide (List.ofFn x ∈ L)
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (heval x).symm
  · dsimp only [D]
    rw [size_depthTwo]
    exact Nat.add_le_add_right hg 1

/-! #### Bridge between canonical `MajDepth 2` (`Threshold.signature`) and `MajOfMajClass` -/

/-- Negation of an integer LTF is an integer LTF with negated weights and threshold `1 - θ`. -/
private theorem not_intLtfEval {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) (x : BitString m) :
    (!intLtfEval w θ x) = intLtfEval (fun i => -w i) (1 - θ) x := by
  rw [intLtfEval, intLtfEval, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_iff]
  have hneg : (∑ i : Fin m, -w i * ((x i).toNat : ℤ)) =
      -(∑ i : Fin m, w i * ((x i).toNat : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hneg]
  omega

/-- Every `MajOfMajGate n` evaluates identically to a `Circuit Threshold.signature n 1` of
threshold depth `≤ 2`, raw depth `≤ 3`, size `≤ topWeightL1 * (n + 1) + 1`, and total wire count
`≤ topWeightL1 + topWeightL1 * (n + maxBottomWeightL1)`. -/
private theorem exists_thresholdCircuit_of_majOfMajGate {n : ℕ} (C : MajOfMajGate n) :
    ∃ D : Circuit Threshold.signature n 1,
      (∀ x : BitString n, D.eval Threshold.interpretation x 0 = C.eval x) ∧
      D.depthWith Threshold.thresholdCost ≤ 2 ∧
      D.depth ≤ 3 ∧
      D.size ≤ C.topWeightL1 * (n + 1) + 1 ∧
      D.totalFanIn ≤ C.topWeightL1 + C.topWeightL1 * (n + C.maxBottomWeightL1) := by
  classical
  let supp : Finset (Fin C.gateCount) := univ.filter fun j => C.topWeight j ≠ 0
  have hsupp_card : supp.card ≤ C.topWeightL1 :=
    (by simp only [sum_const, smul_eq_mul, mul_one] : supp.card = ∑ _j ∈ supp, 1).trans_le
      ((sum_le_sum fun j hj => Int.natAbs_pos.mpr (mem_filter.mp hj).2).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
  let e : Fin supp.card ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  let topW (k : Fin supp.card) : ℕ := (C.topWeight (e k).val).natAbs
  have hsum_supp {M : Type} [AddCommMonoid M] (f : Fin C.gateCount → M)
      (h0 : ∀ j, C.topWeight j = 0 → f j = 0) :
      (∑ k : Fin supp.card, f (e k).val) = ∑ j : Fin C.gateCount, f j := by
    rw [e.sum_comp (fun p : supp => f p.val), Finset.sum_coe_sort supp f]
    exact Finset.sum_subset (subset_univ supp) fun j _ hj =>
      h0 j (by simpa only [supp, mem_filter, mem_univ, true_and, not_not] using hj)
  have htopW_sum : (∑ k : Fin supp.card, topW k) = C.topWeightL1 := by
    unfold MajOfMajGate.topWeightL1
    exact hsum_supp (fun j => (C.topWeight j).natAbs) fun _ h0 => by rw [h0, Int.natAbs_zero]
  let bw (k : Fin supp.card) (a : Fin n) : ℤ :=
    if C.topWeight (e k).val < 0 then -C.bottomWeight (e k).val a else C.bottomWeight (e k).val a
  let bθ (k : Fin supp.card) : ℤ :=
    if C.topWeight (e k).val < 0 then
      1 - C.bottomThreshold (e k).val else C.bottomThreshold (e k).val
  let shift : ℤ :=
    ∑ j : Fin C.gateCount, if C.topWeight j < 0 then ((C.topWeight j).natAbs : ℤ) else 0
  let bot := Circuit.pi fun k => signedIntLtfCircuit (bw k) (bθ k)
  let top := nonnegIntLtfGate topW (C.topThreshold + shift)
  have hbot_wire (k : Fin supp.card) :
      (signedIntLtfCircuit (bw k) (bθ k)).totalFanIn ≤ n + C.maxBottomWeightL1 := by
    refine (totalFanIn_signedIntLtfCircuit_le (bw k) (bθ k)).trans (Nat.add_le_add_left ?_ n)
    have heq : (∑ i : Fin n, (bw k i).natAbs) =
        ∑ i : Fin n, (C.bottomWeight (e k).val i).natAbs :=
      sum_congr rfl fun i _ => by dsimp only [bw]; split_ifs <;> [exact Int.natAbs_neg _; rfl]
    exact heq ▸ Finset.le_sup
      (f := fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs)
      (mem_univ (e k).val)
  refine ⟨top.comp bot, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [top, bot]
    rw [Circuit.eval_comp, eval_nonnegIntLtfGate, Circuit.eval_pi]
    let b (j : Fin C.gateCount) : Bool := intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x
    let b' (j : Fin C.gateCount) : Bool := if C.topWeight j < 0 then !b j else b j
    have hev (k : Fin supp.card) :
        (signedIntLtfCircuit (bw k) (bθ k)).eval Threshold.interpretation x 0 = b' (e k).val := by
      rw [eval_signedIntLtfCircuit]
      dsimp only [bw, bθ, b', b]
      split_ifs
      · exact (not_intLtfEval _ _ x).symm
      · rfl
    simp only [hev, MajOfMajGate.eval]
    change intLtfEval (fun k => (topW k : ℤ)) (C.topThreshold + shift) (fun k => b' (e k).val) =
      intLtfEval C.topWeight C.topThreshold b
    simp only [intLtfEval]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hsum_eq :
        (∑ k : Fin supp.card, (topW k : ℤ) * ((b' (e k).val).toNat : ℤ)) =
          (∑ j : Fin C.gateCount, C.topWeight j * ((b j).toNat : ℤ)) + shift := by
      have h1 := hsum_supp (fun j => ((C.topWeight j).natAbs : ℤ) * ((b' j).toNat : ℤ))
        fun _ h0 => by simp only [h0, Int.natAbs_zero, Nat.cast_zero, zero_mul]
      have h2 := sum_int_mul_toNat_add_negWeightShift C.topWeight b
      simp only [Nat.cast_sum, Nat.cast_mul] at h2
      exact h1.trans h2.symm
    omega
  · have h1 : top.depthWith Threshold.thresholdCost = 1 := depthWith_nonnegIntLtfGate _ _
    have h2 : bot.depthWith Threshold.thresholdCost ≤ 1 :=
      Circuit.depthWith_pi_le _ _ fun k => depthWith_signedIntLtfCircuit_le (bw k) (bθ k)
    exact (Circuit.depthWith_comp_le _ _ _).trans (by omega)
  · have h1 : top.depth = 1 := depth_nonnegIntLtfGate _ _
    have h2 : bot.depth ≤ 2 :=
      Circuit.depth_pi_le _ fun k => depth_signedIntLtfCircuit_le (bw k) (bθ k)
    exact (Circuit.depth_comp_le _ _).trans (by omega)
  · dsimp only [top, bot]
    rw [Circuit.size_comp, Circuit.size_pi, size_nonnegIntLtfGate]
    have hsum : (∑ k : Fin supp.card, (signedIntLtfCircuit (bw k) (bθ k)).size) ≤
        supp.card * (n + 1) :=
      (sum_le_sum fun k _ => size_signedIntLtfCircuit_le (bw k) (bθ k)).trans_eq (by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    have hmul : supp.card * (n + 1) ≤ C.topWeightL1 * (n + 1) := Nat.mul_le_mul_right _ hsupp_card
    omega
  · dsimp only [top, bot]
    unfold Circuit.totalFanIn
    rw [Circuit.cost_program_comp, Circuit.cost_program_pi]
    have htop_w := (totalFanIn_nonnegIntLtfGate topW (C.topThreshold + shift)).trans htopW_sum
    unfold Circuit.totalFanIn at htop_w
    have hbot_w :
        (∑ k : Fin supp.card, (signedIntLtfCircuit (bw k) (bθ k)).program.cost
            Threshold.signature.Arity) ≤
          C.topWeightL1 * (n + C.maxBottomWeightL1) :=
      (sum_le_sum fun k _ => hbot_wire k).trans <|
        (by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] :
          (∑ _k : Fin supp.card, (n + C.maxBottomWeightL1)) =
            supp.card * (n + C.maxBottomWeightL1)).trans_le (Nat.mul_le_mul_right _ hsupp_card)
    omega

private theorem interpret_line_not {n g : ℕ} (l : Line Threshold.signature n g)
    (hop : l.op = .not) (val : Wire n g → Bool) :
    Threshold.interpretation l.op (fun a => val (l.wires a)) =
      !val (l.wires (Fin.cast (by rw [hop]) 0)) := by
  rcases l with ⟨op, wires⟩
  dsimp only at hop ⊢
  subst hop
  rfl

private theorem trace_gate_not {n g : ℕ} (p : Program Threshold.signature n g) (k : Fin g)
    (hop : (p.lines k).op = .not) (x : BitString n) :
    p.trace Threshold.interpretation x (.gate k) =
      !p.trace Threshold.interpretation x ((p.lines k).wires (Fin.cast (by rw [hop]) 0)) := by
  rw [p.trace_gate]
  exact interpret_line_not (p.lines k) hop (p.trace Threshold.interpretation x)

private theorem trace_gate_threshold {n g m j : ℕ} (p : Program Threshold.signature n g) (k : Fin g)
    (hop : (p.lines k).op = .threshold m j) (x : BitString n) :
    p.trace Threshold.interpretation x (.gate k) =
      decide ((j : ℤ) ≤ ∑ a : Fin ((p.lines k).op).arity,
        ((p.trace Threshold.interpretation x ((p.lines k).wires a)).toNat : ℤ)) := by
  rw [p.trace_gate]
  rcases hline : p.lines k with ⟨op, wires⟩
  simp only [hline] at hop
  subst hop
  simp only [Threshold.interpretation_threshold, threshold_apply, weight_eq_sum_toNat]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact_mod_cast Iff.rfl

private theorem wireDepth_not_arg_le {n g d : ℕ} (p : Program Threshold.signature n g)
    (k : Fin g) (hop : (p.lines k).op = .not)
    (hle : p.wireDepthsWith Threshold.thresholdCost (.gate k) ≤ d) :
    p.wireDepthsWith Threshold.thresholdCost
      ((p.lines k).wires (Fin.cast (by rw [hop]) 0)) ≤ d := by
  have h1 := p.wireDepthsWith_lines_add_le Threshold.thresholdCost k (Fin.cast (by rw [hop]) 0)
  change p.depthsWith Threshold.thresholdCost k ≤ d at hle
  omega

private theorem wireDepth_threshold_arg_le {n g m j d : ℕ} (p : Program Threshold.signature n g)
    (k : Fin g) (hop : (p.lines k).op = .threshold m j)
    (hle : p.wireDepthsWith Threshold.thresholdCost (.gate k) ≤ d + 1)
    (a : Fin ((p.lines k).op).arity) :
    p.wireDepthsWith Threshold.thresholdCost ((p.lines k).wires a) ≤ d := by
  have h1 := p.wireDepthsWith_lines_add_le Threshold.thresholdCost k a
  have hc : Threshold.thresholdCost (p.lines k).op = 1 := by rw [hop]; rfl
  change p.depthsWith Threshold.thresholdCost k ≤ d + 1 at hle
  omega

private theorem arity_le_cost_arity {n g : ℕ} (p : Program Threshold.signature n g) (k : Fin g) :
    ((p.lines k).op).arity ≤ p.cost Threshold.signature.Arity := by
  rw [Program.cost_eq_sum]
  exact Finset.single_le_sum (f := fun r : Fin g => Threshold.signature.Arity (p.lines r).op)
    (fun _ _ => Nat.zero_le _) (mem_univ k)

/-- Any wire of `thresholdCost`-depth `0` in a `Threshold.signature` program computes a signed input
literal `b ^^ x i` (so an integer LTF of `ℓ₁`-weight `1`). -/
private theorem exists_intLtf_of_wireDepth_zero {n g : ℕ}
    (p : Program Threshold.signature n g) :
    ∀ (w : Wire n g), p.wireDepthsWith Threshold.thresholdCost w = 0 →
      ∃ (wt : Fin n → ℤ) (θ : ℤ),
        (∑ a : Fin n, (wt a).natAbs) ≤ 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = intLtfEval wt θ x := by
  refine fun w => p.wire_induction
    (P := fun w => p.wireDepthsWith Threshold.thresholdCost w = 0 →
      ∃ (wt : Fin n → ℤ) (θ : ℤ), (∑ a : Fin n, (wt a).natAbs) ≤ 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = intLtfEval wt θ x)
    (fun i _ => ?_) (fun k ih h0 => ?_) w
  · refine ⟨fun a => if a = i then 1 else 0, 1, ?_, fun x => ?_⟩
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Int.natAbs_one, le_refl]
      · intro a _ ha; simp only [ha, ↓reduceIte, Int.natAbs_zero]
      · intro h; exact (h (mem_univ i)).elim
    · simp only [Program.trace_input, intLtfEval]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
        cases x i <;> decide
      · intro a _ ha; simp only [ha, ↓reduceIte, zero_mul]
      · intro h; exact (h (mem_univ i)).elim
  · cases hop : (p.lines k).op with
    | threshold m j =>
      have hge := (p.lines k).cost_le_depthWith Threshold.thresholdCost
        (p.wireDepthsWith Threshold.thresholdCost)
      have hc : Threshold.thresholdCost (p.lines k).op = 1 := by rw [hop]; rfl
      have hd_eq := p.depthsWith_eq_depthWith_lines Threshold.thresholdCost k
      change p.depthsWith Threshold.thresholdCost k = 0 at h0
      omega
    | not =>
      obtain ⟨wt, θ, hwt, heval⟩ :=
        ih _ (Nat.eq_zero_of_le_zero (wireDepth_not_arg_le p k hop h0.le))
      refine ⟨fun a => -wt a, 1 - θ, by simpa only [Int.natAbs_neg] using hwt, fun x => ?_⟩
      rw [trace_gate_not p k hop x, heval x, not_intLtfEval]

/-- Any wire of `thresholdCost`-depth `≤ 1` in a `Threshold.signature` program computes an integer
LTF whose `ℓ₁`-weight is at most `p.cost Threshold.signature.Arity + 1`. -/
private theorem exists_intLtf_of_wireDepth_le_one {n g : ℕ}
    (p : Program Threshold.signature n g) :
    ∀ (w : Wire n g), p.wireDepthsWith Threshold.thresholdCost w ≤ 1 →
      ∃ (wt : Fin n → ℤ) (θ : ℤ),
        (∑ a : Fin n, (wt a).natAbs) ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = intLtfEval wt θ x := by
  refine fun w => p.wire_induction
    (P := fun w => p.wireDepthsWith Threshold.thresholdCost w ≤ 1 →
      ∃ (wt : Fin n → ℤ) (θ : ℤ),
        (∑ a : Fin n, (wt a).natAbs) ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = intLtfEval wt θ x)
    (fun i _ => ?_) (fun k ih hle => ?_) w
  · obtain ⟨wt, θ, hwt, heval⟩ := exists_intLtf_of_wireDepth_zero p (.input i) rfl
    exact ⟨wt, θ, hwt.trans (by omega), heval⟩
  · cases hop : (p.lines k).op with
    | not =>
      obtain ⟨wt, θ, hwt, heval⟩ := ih _ (wireDepth_not_arg_le p k hop hle)
      refine ⟨fun a => -wt a, 1 - θ, by simpa only [Int.natAbs_neg] using hwt, fun x => ?_⟩
      rw [trace_gate_not p k hop x, heval x, not_intLtfEval]
    | threshold m j =>
      choose aw aθ hawt haeval using fun a =>
        exists_intLtf_of_wireDepth_zero p _
          (Nat.eq_zero_of_le_zero (wireDepth_threshold_arg_le p k hop hle a))
      have haff (a : Fin ((p.lines k).op).arity) :
          ∃ (c : Fin n → ℤ) (b : ℤ), (∑ i : Fin n, (c i).natAbs) ≤ 1 ∧
            ∀ x : BitString n,
              ((p.trace Threshold.interpretation x ((p.lines k).wires a)).toNat : ℤ) =
                b + ∑ i : Fin n, c i * ((x i).toNat : ℤ) := by
        have hle1 := hawt a
        by_cases hall0 : ∀ i : Fin n, aw a i = 0
        · refine ⟨0, ((decide (aθ a ≤ 0)).toNat : ℤ),
            by simp only [Pi.zero_apply, Int.natAbs_zero, sum_const_zero, Nat.zero_le], fun x => ?_⟩
          rw [haeval a x, intLtfEval]
          simp only [hall0, zero_mul, sum_const_zero, Pi.zero_apply, add_zero]
        · push Not at hall0
          obtain ⟨i₀, hi₀⟩ := hall0
          have hrest : ∀ i : Fin n, i ≠ i₀ → aw a i = 0 := by
            intro i hi
            by_contra hne
            have h2 : (aw a i₀).natAbs + (aw a i).natAbs ≤ ∑ t : Fin n, (aw a t).natAbs := by
              have hsub : ({i₀, i} : Finset (Fin n)) ⊆ univ := subset_univ _
              have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun _ _ _ => Nat.zero_le _) (f := fun t => (aw a t).natAbs)
              rwa [Finset.sum_pair hi.symm] at hs
            omega
          have hval (x : BitString n) :
              intLtfEval (aw a) (aθ a) x = decide (aθ a ≤ aw a i₀ * ((x i₀).toNat : ℤ)) := by
            rw [intLtfEval]
            have hsum_single :
                (∑ i : Fin n, aw a i * ((x i).toNat : ℤ)) = aw a i₀ * ((x i₀).toNat : ℤ) := by
              rw [Finset.sum_eq_single i₀]
              · intro i _ hi; rw [hrest i hi, zero_mul]
              · intro h; exact (h (mem_univ i₀)).elim
            rw [hsum_single]
          let b0 : ℤ := ((decide (aθ a ≤ 0)).toNat : ℤ)
          let b1 : ℤ := ((decide (aθ a ≤ aw a i₀)).toNat : ℤ)
          refine ⟨fun i => if i = i₀ then b1 - b0 else 0, b0, ?_, fun x => ?_⟩
          · rw [Finset.sum_eq_single i₀]
            · simp only [↓reduceIte, b0, b1]
              cases decide (aθ a ≤ 0) <;> cases decide (aθ a ≤ aw a i₀) <;> decide
            · intro i _ hi; simp only [hi, ↓reduceIte, Int.natAbs_zero]
            · intro h; exact (h (mem_univ i₀)).elim
          · rw [haeval a x, hval x, Finset.sum_eq_single i₀]
            · simp only [↓reduceIte, b0, b1]
              cases x i₀
              · simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero]
              · simp only [Bool.toNat_true, Nat.cast_one, mul_one]; ring
            · intro i _ hi; simp only [hi, ↓reduceIte, zero_mul]
            · intro h; exact (h (mem_univ i₀)).elim
      choose ac ab hac hab using haff
      let wt (i : Fin n) : ℤ := ∑ a : Fin ((p.lines k).op).arity, ac a i
      let θ : ℤ := (j : ℤ) - ∑ a : Fin ((p.lines k).op).arity, ab a
      have harity_le := arity_le_cost_arity p k
      refine ⟨wt, θ, ?_, fun x => ?_⟩
      · calc (∑ i : Fin n, (wt i).natAbs)
            ≤ ∑ i : Fin n, ∑ a : Fin ((p.lines k).op).arity, (ac a i).natAbs :=
              sum_le_sum fun i _ => Int.natAbs_sum_le _ _
          _ = ∑ a : Fin ((p.lines k).op).arity, ∑ i : Fin n, (ac a i).natAbs := sum_comm
          _ ≤ ∑ _a : Fin ((p.lines k).op).arity, 1 := sum_le_sum fun a _ => hac a
          _ = ((p.lines k).op).arity := by
              simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          _ ≤ p.cost Threshold.signature.Arity + 1 := by omega
      · rw [trace_gate_threshold p k hop x, intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff,
          decide_eq_true_iff]
        have hsum_eq :
            (∑ a : Fin ((p.lines k).op).arity,
                ((p.trace Threshold.interpretation x ((p.lines k).wires a)).toNat : ℤ)) =
              (∑ a : Fin ((p.lines k).op).arity, ab a) + ∑ i : Fin n, wt i * ((x i).toNat : ℤ) := by
          simp_rw [hab, sum_add_distrib]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          dsimp only [wt]
          rw [Finset.sum_mul]
        rw [hsum_eq]
        dsimp only [θ]
        omega

/-- Any wire of `thresholdCost`-depth `≤ 2` in a `Threshold.signature` program evaluates identically
to a `MajOfMajGate n` with `topWeightL1 ≤ p.cost Threshold.signature.Arity + 1` and
`maxBottomWeightL1 ≤ p.cost Threshold.signature.Arity + 1`. -/
private theorem exists_majOfMajGate_of_wireDepth_le_two {n g : ℕ}
    (p : Program Threshold.signature n g) :
    ∀ (w : Wire n g), p.wireDepthsWith Threshold.thresholdCost w ≤ 2 →
      ∃ C : MajOfMajGate n,
        C.topWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        C.maxBottomWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = C.eval x := by
  refine fun w => p.wire_induction
    (P := fun w => p.wireDepthsWith Threshold.thresholdCost w ≤ 2 →
      ∃ C : MajOfMajGate n,
        C.topWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        C.maxBottomWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = C.eval x)
    (fun i _ => ?_) (fun k ih hle => ?_) w
  · obtain ⟨wt, θ, hwt, heval⟩ :=
      exists_intLtf_of_wireDepth_le_one p (.input i) (Nat.zero_le 1)
    refine ⟨⟨1, fun _ => 1, 1, fun _ => wt, fun _ => θ⟩, ?_, ?_, fun x => ?_⟩
    · simp only [MajOfMajGate.topWeightL1, Fin.sum_univ_one, Int.natAbs_one]
      omega
    · simpa only [MajOfMajGate.maxBottomWeightL1, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sup_singleton] using hwt
    · rw [heval x]
      dsimp only [MajOfMajGate.eval]
      change intLtfEval wt θ x = decide (1 ≤ ∑ _ : Fin 1, (1 : ℤ) * ((intLtfEval wt θ x).toNat : ℤ))
      simp only [Fin.sum_univ_one, one_mul]
      cases intLtfEval wt θ x <;> decide
  · cases hop : (p.lines k).op with
    | not =>
      obtain ⟨C, htop, hbot, heval⟩ := ih _ (wireDepth_not_arg_le p k hop hle)
      refine ⟨⟨C.gateCount, fun j => -C.topWeight j, 1 - C.topThreshold,
        C.bottomWeight, C.bottomThreshold⟩,
        by simpa only [MajOfMajGate.topWeightL1, Int.natAbs_neg] using htop, hbot, fun x => ?_⟩
      rw [trace_gate_not p k hop x, heval x, MajOfMajGate.eval, not_intLtfEval]; rfl
    | threshold m j =>
      choose bw bθ hbw hbeval using fun a =>
        exists_intLtf_of_wireDepth_le_one p _ (wireDepth_threshold_arg_le p k hop hle a)
      refine ⟨{
        gateCount := ((p.lines k).op).arity
        topWeight := fun _ => 1
        topThreshold := (j : ℤ)
        bottomWeight := bw
        bottomThreshold := bθ
      }, ?_, Finset.sup_le fun a _ => hbw a, fun x => ?_⟩
      · simp only [MajOfMajGate.topWeightL1, Int.natAbs_one, sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
        exact (arity_le_cost_arity p k).trans (Nat.le_succ _)
      · rw [trace_gate_threshold p k hop x, MajOfMajGate.eval, intLtfEval]
        congr 2
        refine sum_congr rfl fun a _ => by rw [one_mul, hbeval a x]

/-- **Canonical `Circuit Threshold.signature` depth-2 equality (`MajDepth 2 = MajOfMajClass`)**:
polynomial-wire threshold-depth-2 unweighted threshold circuits (`MajDepth 2`) decide the exact
same language class as `MajOfMajClass`. -/
theorem majDepth_two_eq_majOfMajClass :
    (MajDepth 2 : Set (Set (List Bool))) = MajOfMajClass := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => s n + 1, by fun_prop, fun n => ?_⟩
    obtain ⟨C, hcomp, hdw, -, -, hwire⟩ := hL n
    have hout : C.program.wireDepthsWith Threshold.thresholdCost (C.outputs 0) ≤ 2 :=
      (C.wireDepthsWith_outputs_le_depthWith Threshold.thresholdCost 0).trans hdw
    obtain ⟨M, htop, hbot, heval⟩ := exists_majOfMajGate_of_wireDepth_le_two C.program _ hout
    refine ⟨M, htop.trans (Nat.add_le_add_right hwire 1),
      hbot.trans (Nat.add_le_add_right hwire 1), fun x => ?_⟩
    classical
    have hx := congrFun (hcomp x) 0
    rw [single_apply, Circuit.eval, Function.comp_apply, heval x] at hx
    change List.ofFn x ∈ L ↔ M.eval x = true
    have hsl : L.slice n x = decide (List.ofFn x ∈ L) := by
      simp [Language.slice]
    rw [hsl] at hx
    rw [hx, decide_eq_true_iff]
  · rintro L ⟨s, hs, hL⟩
    let s' (n : ℕ) : ℕ :=
      max (s n * (n + 1) + 1) (s n + s n * (n + s n))
    have hs' : PolynomiallyBounded s' := by
      dsimp only [s']
      have h1 : PolynomiallyBounded (fun n => s n * (n + 1) + 1) := by fun_prop
      have h2 : PolynomiallyBounded (fun n => s n + s n * (n + s n)) := by fun_prop
      exact h1.max h2
    refine ⟨s', hs', fun n => ?_⟩
    obtain ⟨C, htop, hbot, heval⟩ := hL n
    obtain ⟨D, hDeval, hdw, hd, hsz, hwire⟩ := exists_thresholdCircuit_of_majOfMajGate C
    refine ⟨D, fun x => funext fun o => ?_, hdw, hd, ?_, ?_⟩
    · classical
      rw [Subsingleton.elim o 0, single_apply, hDeval x]
      have hsl : L.slice n x = decide (List.ofFn x ∈ L) := by
        simp [Language.slice]
      rw [hsl, Bool.eq_iff_iff, decide_eq_true_iff]
      exact (heval x).symm
    · exact (hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ htop) 1)).trans
        (le_max_left _ _)
    · have h1 : C.topWeightL1 * (n + C.maxBottomWeightL1) ≤ s n * (n + s n) :=
        Nat.mul_le_mul htop (Nat.add_le_add_left hbot n)
      exact (hwire.trans (Nat.add_le_add htop h1)).trans (le_max_right _ _)

/-! #### Exact-threshold depth-2 collapse (`OR ∘ EMAJ ⊆ MAJ ∘ MAJ`, `MAJ ∘ ETHR_∞ = MAJ ∘ MAJ`) -/

/-- Exact real-weight threshold evaluation `decide (∑ i, w i * x_i = θ)` on `BitString n`. -/
@[expose]
noncomputable def exactLtfEval {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) (x : BitString n) : Bool :=
  decide ((∑ i : Fin n, w i * ((x i).toNat : ℝ)) = θ)

/-- Exact-threshold identity: `1[S = θ] + 1 = 1[θ ≤ S] + 1[-θ ≤ -S]`. -/
private theorem exactLtfEval_add_one {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) (x : BitString n) :
    ((exactLtfEval w θ x).toNat : ℤ) + 1 =
      ((ltfEval w θ x).toNat : ℤ) + ((ltfEval (fun i => -w i) (-θ) x).toNat : ℤ) := by
  have hneg : (∑ i : Fin n, -w i * ((x i).toNat : ℝ)) =
      -(∑ i : Fin n, w i * ((x i).toNat : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [exactLtfEval, ltfEval, hneg]
  set S : ℝ := ∑ i : Fin n, w i * ((x i).toNat : ℝ)
  rcases lt_trichotomy S θ with hlt | heq | hgt
  · have h1 : ¬ (S = θ) := hlt.ne
    have h2 : ¬ (θ ≤ S) := not_le.mpr hlt
    have h3 : -θ ≤ -S := by linarith
    simp only [h1, h2, h3, decide_false, decide_true, Bool.toNat_false, Bool.toNat_true,
      Nat.cast_zero, Nat.cast_one]
  · rw [heq]
    simp only [le_refl, decide_true, Bool.toNat_true, Nat.cast_one]
  · have h1 : ¬ (S = θ) := hgt.ne'
    have h2 : θ ≤ S := hgt.le
    have h3 : ¬ (-θ ≤ -S) := by linarith
    simp only [h1, h2, h3, decide_false, decide_true, Bool.toNat_false, Bool.toNat_true,
      Nat.cast_zero, Nat.cast_one]
    norm_num

/-- A depth-two `OR ∘ EMAJ` circuit: monotone unweighted `OR` over `gateCount` polynomial-weight
exact-threshold (`EMAJ`) bottom gates. -/
structure OrOfEmajGate (n : ℕ) where
  /-- Number of bottom exact-threshold gates. -/
  gateCount : ℕ
  /-- Integer weights of each bottom exact-threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℤ
  /-- Integer target value of each bottom exact-threshold gate. -/
  bottomTarget : Fin gateCount → ℤ

/-- Evaluate an `OrOfEmajGate` on `BitString n`. -/
@[expose]
def OrOfEmajGate.eval {n : ℕ} (C : OrOfEmajGate n) (z : BitString n) : Bool :=
  decide (∃ j : Fin C.gateCount, exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) z = true)

/-- Maximum `ℓ₁`-weight across bottom exact-threshold gates. -/
@[expose]
def OrOfEmajGate.maxBottomWeightL1 {n : ℕ} (C : OrOfEmajGate n) : ℕ :=
  univ.sup fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs

/-- Non-uniform polynomial-size `OR ∘ EMAJ` language class. -/
@[expose]
def OrOfEmajClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : OrOfEmajGate n, C.gateCount ≤ s n ∧ C.maxBottomWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- A depth-two `MAJ ∘ ETHR_∞` circuit: signed integer-weight top threshold gate over arbitrary
real-weight exact-threshold bottom gates. -/
structure MajOfEthrGate (n : ℕ) where
  /-- Number of bottom exact-threshold gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Arbitrary real weights of each bottom exact-threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℝ
  /-- Arbitrary real target of each bottom exact-threshold gate. -/
  bottomTarget : Fin gateCount → ℝ

/-- Evaluate a `MajOfEthrGate` on `BitString n`. -/
@[expose]
noncomputable def MajOfEthrGate.eval {n : ℕ} (C : MajOfEthrGate n) (z : BitString n) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j =>
    exactLtfEval (C.bottomWeight j) (C.bottomTarget j) z

/-- Top signed `ℓ₁`-weight `∑ j, |c_j|`. -/
@[expose]
def MajOfEthrGate.topWeightL1 {n : ℕ} (C : MajOfEthrGate n) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- Non-uniform polynomial-top-weight `MAJ ∘ ETHR_∞` language class. -/
@[expose]
def MajOfEthrClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : MajOfEthrGate n, C.topWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

private theorem sum_two_mul_finProd {m : ℕ} (f : Fin 2 → Fin m → ℤ) :
    (∑ idx : Fin (2 * m), f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) =
      ∑ j : Fin m, (f 0 j + f 1 j) := by
  rw [finProdFinEquiv.symm.sum_comp (fun p : Fin 2 × Fin m => f p.1 p.2),
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

/-- Every `MajOfEthrGate` compiles directly to a `MajOfThrGate` with `2 * gateCount` bottom gates
and `topWeightL1 = 2 * C.topWeightL1`, via `1[S = θ] = 1[θ ≤ S] + 1[-θ ≤ -S] - 1`
[HansenPodolskii2010]. -/
theorem exists_majOfThrGate_of_majOfEthrGate {n : ℕ} (C : MajOfEthrGate n) :
    ∃ D : MajOfThrGate n,
      D.gateCount = 2 * C.gateCount ∧
      D.topWeightL1 = 2 * C.topWeightL1 ∧
      ∀ z : BitString n, D.eval z = C.eval z := by
  let e : Fin (2 * C.gateCount) ≃ Fin 2 × Fin C.gateCount := finProdFinEquiv.symm
  let D : MajOfThrGate n := {
    gateCount := 2 * C.gateCount
    topWeight := fun idx => C.topWeight (e idx).2
    topThreshold := C.topThreshold + ∑ j : Fin C.gateCount, C.topWeight j
    bottomWeight := fun idx a =>
      if (e idx).1 = 0 then C.bottomWeight (e idx).2 a else -C.bottomWeight (e idx).2 a
    bottomThreshold := fun idx =>
      if (e idx).1 = 0 then C.bottomTarget (e idx).2 else -C.bottomTarget (e idx).2
  }
  refine ⟨D, rfl, ?_, fun z => ?_⟩
  · unfold MajOfThrGate.topWeightL1 MajOfEthrGate.topWeightL1
    dsimp only [D]
    rw [e.sum_comp (fun p : Fin 2 × Fin C.gateCount => (C.topWeight p.2).natAbs),
      Fintype.sum_prod_type, Fin.sum_univ_two, two_mul]
  · unfold MajOfThrGate.eval MajOfEthrGate.eval intLtfEval
    dsimp only [D]
    rw [sum_two_mul_finProd (fun b j => C.topWeight j *
      ((ltfEval (fun a => if b = 0 then C.bottomWeight j a else -C.bottomWeight j a)
        (if b = 0 then C.bottomTarget j else -C.bottomTarget j) z).toNat : ℤ))]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one]
    have hsum :
        (∑ j : Fin C.gateCount,
          (C.topWeight j * ((ltfEval (C.bottomWeight j) (C.bottomTarget j) z).toNat : ℤ) +
           C.topWeight j *
            ((ltfEval (fun a => -C.bottomWeight j a) (-C.bottomTarget j) z).toNat : ℤ))) =
        (∑ j : Fin C.gateCount, C.topWeight j *
          ((exactLtfEval (C.bottomWeight j) (C.bottomTarget j) z).toNat : ℤ)) +
        ∑ j : Fin C.gateCount, C.topWeight j := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h := exactLtfEval_add_one (C.bottomWeight j) (C.bottomTarget j) z
      linear_combination -(C.topWeight j) * h
    rw [hsum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega

/-- **`OR ∘ EMAJ ⊆ MAJ ∘ MAJ`** [HansenPodolskii2010]: every `OrOfEmajGate` with `m` bottom
exact-threshold gates of `ℓ₁`-weight `≤ W` evaluates identically to a `2 m`-gate `MajOfMajGate`
with `topWeightL1 = 2 m` and `maxBottomWeightL1 ≤ W`. -/
theorem orOfEmajClass_subset_majOfMajClass : OrOfEmajClass ⊆ MajOfMajClass := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨fun n => 2 * s n, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hm, hW, heval⟩ := hL n
  let e : Fin (2 * C.gateCount) ≃ Fin 2 × Fin C.gateCount := finProdFinEquiv.symm
  let D : MajOfMajGate n := {
    gateCount := 2 * C.gateCount
    topWeight := fun _ => 1
    topThreshold := (C.gateCount : ℤ) + 1
    bottomWeight := fun idx a =>
      if (e idx).1 = 0 then C.bottomWeight (e idx).2 a else -C.bottomWeight (e idx).2 a
    bottomThreshold := fun idx =>
      if (e idx).1 = 0 then C.bottomTarget (e idx).2 else -C.bottomTarget (e idx).2
  }
  refine ⟨D, ?_, ?_, fun x => (heval x).trans ?_⟩
  · simp only [D, MajOfMajGate.topWeightL1, Int.natAbs_one, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    exact Nat.mul_le_mul_left 2 hm
  · refine Finset.sup_le fun idx _ => ?_
    have heq : (∑ a : Fin n, (D.bottomWeight idx a).natAbs) =
        ∑ a : Fin n, (C.bottomWeight (e idx).2 a).natAbs :=
      sum_congr rfl fun a _ => by dsimp only [D]; split_ifs <;> [rfl; exact Int.natAbs_neg _]
    rw [heq]
    exact (Finset.le_sup (f := fun j : Fin C.gateCount =>
      ∑ a : Fin n, (C.bottomWeight j a).natAbs) (mem_univ (e idx).2)).trans
      (hW.trans (Nat.le_mul_of_pos_left (s n) (by decide)))
  · rw [OrOfEmajGate.eval, MajOfMajGate.eval, intLtfEval, decide_eq_true_iff, decide_eq_true_iff]
    dsimp only [D]
    rw [sum_two_mul_finProd (fun b j => (1 : ℤ) *
      ((intLtfEval (fun a => if b = 0 then C.bottomWeight j a else -C.bottomWeight j a)
        (if b = 0 then C.bottomTarget j else -C.bottomTarget j) x).toNat : ℤ))]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, one_mul]
    have hpair (j : Fin C.gateCount) :
        ((intLtfEval (C.bottomWeight j) (C.bottomTarget j) x).toNat : ℤ) +
          ((intLtfEval (fun a => -C.bottomWeight j a) (-C.bottomTarget j) x).toNat : ℤ) =
        ((exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x).toNat : ℤ) + 1 := by
      have h := exactLtfEval_add_one (fun a => (C.bottomWeight j a : ℝ)) (C.bottomTarget j : ℝ) x
      have h1 := ltfEval_intCast (C.bottomWeight j) (C.bottomTarget j) x
      have h2 : ltfEval (fun a => -(C.bottomWeight j a : ℝ)) (-(C.bottomTarget j : ℝ)) x =
          intLtfEval (fun a => -C.bottomWeight j a) (-C.bottomTarget j) x := by
        simpa only [Int.cast_neg] using
          ltfEval_intCast (fun a => -C.bottomWeight j a) (-C.bottomTarget j) x
      have h3 : exactLtfEval (fun a => (C.bottomWeight j a : ℝ)) (C.bottomTarget j : ℝ) x =
          exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x := by
        rw [exactLtfEval, exactIntLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        have hs : (∑ a : Fin n, (C.bottomWeight j a : ℝ) * ((x a).toNat : ℝ)) =
            ((∑ a : Fin n, C.bottomWeight j a * ((x a).toNat : ℤ) : ℤ) : ℝ) := by
          simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        rw [hs, Int.cast_inj]
      rw [h1, h2, h3] at h
      exact h.symm
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨j₀, hj₀⟩
      have hge := Finset.single_le_sum
        (f := fun j : Fin C.gateCount =>
          ((exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x).toNat : ℤ))
        (fun _ _ => Int.natCast_nonneg _) (mem_univ j₀)
      rw [hj₀] at hge
      simp only [Bool.toNat_true, Nat.cast_one] at hge
      omega
    · intro hge
      by_contra hall; push Not at hall
      have hzero : (∑ j : Fin C.gateCount,
          ((exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x).toNat : ℤ)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [Bool.eq_false_iff.mpr (hall j)]; rfl
      omega

/-- **`MAJ ∘ ETHR_∞ = MAJ ∘ MAJ = MAJ ∘ THR_∞`** [HansenPodolskii2010]: combining
`exists_majOfThrGate_of_majOfEthrGate` with `majOfThrClass_eq_majOfMajClass` and the fact that
any integer-weight threshold `θ ≤ S ≤ W` equals the disjoint sum of `W + 1` exact-threshold
checks `S = v`. -/
theorem majOfEthrClass_eq_majOfMajClass : MajOfEthrClass = MajOfMajClass := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← majOfThrClass_eq_majOfMajClass]
    rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => 2 * s n, by fun_prop, fun n => ?_⟩
    obtain ⟨C, hW, heval⟩ := hL n
    obtain ⟨D, -, hDW, hDeval⟩ := exists_majOfThrGate_of_majOfEthrGate C
    exact ⟨D, hDW.le.trans (Nat.mul_le_mul_left 2 hW), fun x => (heval x).trans (by rw [hDeval x])⟩
  · rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => s n * (2 * s n + 1), by fun_prop, fun n => ?_⟩
    obtain ⟨C, htop, hbot, heval⟩ := hL n
    -- Expand each bottom integer LTF `intLtfEval w θ` with `ℓ₁`-weight `≤ s n` as the sum over
    -- `v ∈ [-s n, s n]` with `θ ≤ v` of `exactLtfEval w v`.
    let K := 2 * s n + 1
    let e : Fin (C.gateCount * K) ≃ Fin C.gateCount × Fin K := finProdFinEquiv.symm
    let targetVal (r : Fin K) : ℤ := (r.val : ℤ) - (s n : ℤ)
    let D : MajOfEthrGate n := {
      gateCount := C.gateCount * K
      topWeight := fun idx =>
        if C.bottomThreshold (e idx).1 ≤ targetVal (e idx).2 then C.topWeight (e idx).1 else 0
      topThreshold := C.topThreshold
      bottomWeight := fun idx a => (C.bottomWeight (e idx).1 a : ℝ)
      bottomTarget := fun idx => (targetVal (e idx).2 : ℝ)
    }
    refine ⟨D, ?_, fun x => (heval x).trans ?_⟩
    · unfold MajOfEthrGate.topWeightL1
      dsimp only [D]
      rw [e.sum_comp (fun p : Fin C.gateCount × Fin K =>
        (if C.bottomThreshold p.1 ≤ targetVal p.2 then C.topWeight p.1 else 0).natAbs),
        Fintype.sum_prod_type]
      calc (∑ j : Fin C.gateCount, ∑ r : Fin K,
            (if C.bottomThreshold j ≤ targetVal r then C.topWeight j else 0).natAbs)
          ≤ ∑ j : Fin C.gateCount, ∑ _r : Fin K, (C.topWeight j).natAbs :=
            sum_le_sum fun j _ => sum_le_sum fun r _ => by
              split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
        _ = C.topWeightL1 * K := by
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul,
              MajOfMajGate.topWeightL1, mul_comm K]
        _ ≤ s n * K := Nat.mul_le_mul_right K htop
    · rw [MajOfMajGate.eval, MajOfEthrGate.eval, intLtfEval, intLtfEval, decide_eq_true_iff,
        decide_eq_true_iff]
      suffices hsum :
          (∑ j : Fin C.gateCount, C.topWeight j *
            ((intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x).toNat : ℤ)) =
          ∑ idx : Fin D.gateCount, D.topWeight idx *
            ((exactLtfEval (D.bottomWeight idx) (D.bottomTarget idx) x).toNat : ℤ) by
        rw [hsum]
      dsimp only [D]
      rw [e.sum_comp (fun p : Fin C.gateCount × Fin K =>
        (if C.bottomThreshold p.1 ≤ targetVal p.2 then C.topWeight p.1 else 0) *
          ((exactLtfEval (fun a => (C.bottomWeight p.1 a : ℝ)) (targetVal p.2 : ℝ) x).toNat : ℤ)),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      set S : ℤ := ∑ a : Fin n, C.bottomWeight j a * ((x a).toNat : ℤ)
      have hSabs : S.natAbs ≤ s n := by
        have h1 : S.natAbs ≤ ∑ a : Fin n, (C.bottomWeight j a).natAbs := by
          calc S.natAbs ≤ ∑ a : Fin n, (C.bottomWeight j a * ((x a).toNat : ℤ)).natAbs :=
                Int.natAbs_sum_le _ _
            _ ≤ ∑ a : Fin n, (C.bottomWeight j a).natAbs := sum_le_sum fun a _ => by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                cases x a <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one,
                  Nat.zero_le, le_refl]
        exact h1.trans ((Finset.le_sup (f := fun j' : Fin C.gateCount =>
          ∑ a : Fin n, (C.bottomWeight j' a).natAbs) (mem_univ j)).trans hbot)
      let r₀ : Fin K := ⟨(S + (s n : ℤ)).toNat, by dsimp only [K]; omega⟩
      have hr₀ : targetVal r₀ = S := by dsimp only [targetVal, r₀]; omega
      have hex_eq (r : Fin K) :
          exactLtfEval (fun a => (C.bottomWeight j a : ℝ)) (targetVal r : ℝ) x =
            decide (S = targetVal r) := by
        rw [exactLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        have hs : (∑ a : Fin n, (C.bottomWeight j a : ℝ) * ((x a).toNat : ℝ)) = (S : ℝ) := by
          dsimp only [S]
          simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        rw [hs, Int.cast_inj]
      simp_rw [hex_eq]
      rw [Finset.sum_eq_single r₀]
      · simp only [hr₀, decide_true, Bool.toNat_true, Nat.cast_one, mul_one]
        unfold intLtfEval
        change C.topWeight j * ((decide (C.bottomThreshold j ≤ S)).toNat : ℤ) = _
        split_ifs with hle <;> simp [hle]
      · intro r _ hne
        have hne_val : S ≠ targetVal r := by
          intro h
          apply hne
          apply Fin.ext
          dsimp only [targetVal, r₀] at h ⊢
          omega
        simp [hne_val]
      · intro h; exact (h (mem_univ r₀)).elim

/-! ### 2. `ODD-MAX-BIT`, Discrete Lagrange Jump Lemma, and Beigel's PTF Weight Bound -/

/-- `ODD-MAX-BIT_m` (`OMB_m`): `true` iff the highest set bit of `z : BitString m` has even
0-based index (equivalently odd 1-based index), and `false` on the all-zero string [Beigel1994]. -/
@[expose]
def omb (m : ℕ) (z : BitString m) : Bool :=
  intLtfEval (fun i : Fin m => (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val) 1 z

private theorem sum_two_pow_lt_two_pow (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 : ℤ) ^ i) = (2 : ℤ) ^ k - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    ring

private theorem sum_fin_eq_add_lt {m : ℕ} (h : Fin m) (g : Fin m → ℤ)
    (habove : ∀ i : Fin m, h < i → g i = 0) :
    (∑ i : Fin m, g i) = g h + ∑ i : Fin m with i < h, g i := by
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun i => i < h), add_comm]
  congr 1
  rw [Finset.sum_eq_single h]
  · intro i hi hne
    exact habove i (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2) hne.symm)
  · intro hnot
    exact (hnot (mem_filter.mpr ⟨mem_univ h, lt_irrefl h⟩)).elim

private theorem abs_sum_fin_lt_two_pow_mul_le {m : ℕ} (h : Fin m) (c : Fin m → ℤ)
    (hc : ∀ i : Fin m, i < h → |c i| ≤ 1) :
    |∑ i : Fin m with i < h, (2 : ℤ) ^ i.val * c i| ≤ (2 : ℤ) ^ h.val - 1 := by
  calc _ ≤ ∑ i : Fin m with i < h, |(2 : ℤ) ^ i.val * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m with i < h, (2 : ℤ) ^ i.val := sum_le_sum fun i hi => by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ i.val)]
        nlinarith [hc i (mem_filter.mp hi).2, show (0 : ℤ) < (2 : ℤ) ^ i.val by positivity]
    _ = ∑ k ∈ Finset.range h.val, (2 : ℤ) ^ k :=
        Finset.sum_bij (fun i _ => i.val)
          (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
          (fun _ _ _ _ heq => Fin.ext heq)
          (fun k hk => ⟨⟨k, lt_trans (mem_range.mp hk) h.isLt⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
          (fun _ _ => rfl)
    _ = (2 : ℤ) ^ h.val - 1 := sum_two_pow_lt_two_pow h.val

/-- Explicit characterization of `omb m z`: `omb m z = true` iff there exists an even-indexed set
bit `h` such that all bits strictly above `h` are `false`. -/
theorem omb_eq_true_iff {m : ℕ} (z : BitString m) :
    omb m z = true ↔ ∃ h : Fin m, z h = true ∧ h.val % 2 = 0 ∧ ∀ i : Fin m,
        h < i → z i = false := by
  unfold omb intLtfEval
  rw [decide_eq_true_iff]
  set S : ℤ := ∑ i : Fin m, (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ)
  have hprefix_abs (h : Fin m) :
      |(∑ i : Fin m with i < h, (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ))| ≤
        (2 : ℤ) ^ h.val - 1 := by
    have hrew : (∑ i : Fin m with i < h, (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ)) =
        ∑ i : Fin m with i < h, (2 : ℤ) ^ i.val * ((-1 : ℤ) ^ i.val * ((z i).toNat : ℤ)) :=
      sum_congr rfl fun i _ => by ring
    rw [hrew]
    refine abs_sum_fin_lt_two_pow_mul_le h _ fun i _ => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    cases z i <;> norm_num
  have hsplit (h : Fin m) (habove : ∀ i : Fin m, h < i → z i = false) :
      S = (-1 : ℤ) ^ h.val * (2 : ℤ) ^ h.val * ((z h).toNat : ℤ) +
          ∑ i : Fin m with i < h, (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ) :=
    sum_fin_eq_add_lt h _ fun i hi => by rw [habove i hi, Bool.toNat_false, Nat.cast_zero, mul_zero]
  constructor
  · intro hS
    set ones : Finset (Fin m) := univ.filter fun i => z i = true
    have hne : ones.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : S = 0 := Finset.sum_eq_zero fun i _ => by
        have hfalse : z i = false := by
          cases hzi : z i
          · rfl
          · exact absurd (hemp ▸ mem_filter.mpr ⟨mem_univ i, hzi⟩) (notMem_empty i)
        rw [hfalse, Bool.toNat_false, Nat.cast_zero, mul_zero]
      omega
    let h : Fin m := ones.max' hne
    have hh_true : z h = true := (mem_filter.mp (Finset.max'_mem ones hne)).2
    have habove : ∀ i : Fin m, h < i → z i = false := fun i hi => by
      cases hzi : z i
      · rfl
      · exact absurd (Finset.le_max' ones i (mem_filter.mpr ⟨mem_univ i, hzi⟩)) (not_le.mpr hi)
    refine ⟨h, hh_true, ?_, habove⟩
    by_contra hodd
    have hneg1 : (-1 : ℤ) ^ h.val = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    have hsp := hsplit h habove
    rw [hh_true, Bool.toNat_true, Nat.cast_one, mul_one, hneg1, neg_one_mul] at hsp
    have habs := abs_le.mp (hprefix_abs h)
    omega
  · rintro ⟨h, hh_true, heven, habove⟩
    have hpos1 : (-1 : ℤ) ^ h.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
    have hsp := hsplit h habove
    rw [hh_true, Bool.toNat_true, Nat.cast_one, mul_one, hpos1, one_mul] at hsp
    have habs := abs_le.mp (hprefix_abs h)
    omega

/-- `omb m 0 = false` (all-zero input). -/
@[simp]
theorem omb_zero (m : ℕ) : omb m (0 : BitString m) = false := by
  unfold omb intLtfEval
  have h0 : ∀ i : Fin m, (0 : BitString m) i = false := fun _ => rfl
  simp only [h0, Bool.toNat_false, Nat.cast_zero, mul_zero, sum_const_zero]
  decide

/-! #### Discrete Lagrange Jump Lemma on Quadratic Nodes `t_k = 12 * k^2 + 1` -/

private theorem prod_Icc_one_nat (n : ℕ) : ∏ j ∈ Finset.Icc 1 n, j = n.factorial := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [Finset.prod_insert (by simp only [mem_Icc]; omega), ih, Nat.factorial_succ]

private theorem prod_Icc_one_real (n : ℕ) : ∏ j ∈ Finset.Icc 1 n, (j : ℝ) = (n.factorial : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (prod_Icc_one_nat n)
  simpa only [Nat.cast_prod] using h

/-- Exact telescoping identity for quadratic denominators:
`∏_{j=1, j≠k}^d (j² / |j² - k²|) ≤ 2` for every `1 ≤ k ≤ d`. -/
private theorem prod_sq_div_abs_sub_sq_le_two {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∏ j ∈ (Finset.Icc 1 d).erase k,
      ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤ 2 := by
  have hk_mem : k ∈ Finset.Icc 1 d := mem_Icc.mpr ⟨hk1, hkd⟩
  have hden_pos : (0 : ℝ) < ∏ j ∈ (Finset.Icc 1 d).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| :=
    Finset.prod_pos fun j hj => abs_pos.mpr <| sub_ne_zero.mpr fun heq =>
      (mem_erase.mp hj).1 <| Nat.cast_injective (R := ℝ)
        ((sq_eq_sq₀ (Nat.cast_nonneg k) (Nat.cast_nonneg j)).mp heq).symm
  have hnum : (∏ j ∈ (Finset.Icc 1 d).erase k, (j : ℝ) ^ 2) * (k : ℝ) ^ 2 =
      ((d.factorial : ℝ)) ^ 2 := by
    rw [mul_comm, Finset.mul_prod_erase _ (fun j : ℕ => (j : ℝ) ^ 2) hk_mem,
      Finset.prod_pow, prod_Icc_one_real d]
  have hdiff_prod :
      ∏ j ∈ (Finset.Icc 1 d).erase k, |(k : ℝ) - (j : ℝ)| =
        ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) := by
    have hlo : ((Finset.Icc 1 d).erase k).filter (· < k) = Finset.Icc 1 (k - 1) := by
      ext j
      simp only [mem_filter, mem_erase, mem_Icc]
      omega
    have hhi : ((Finset.Icc 1 d).erase k).filter (¬ · < k) = Finset.Icc (k + 1) d := by
      ext j
      simp only [mem_filter, mem_erase, mem_Icc]
      omega
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.Icc 1 d).erase k) (· < k),
      hlo, hhi, ← prod_Icc_one_real (k - 1), ← prod_Icc_one_real (d - k)]
    congr 1
    · refine Finset.prod_bij (fun j _ => k - j)
        (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ heq => by simp only [mem_Icc] at hj₁ hj₂; omega)
        (fun t ht => ⟨k - t, by simp only [mem_Icc] at ht ⊢; omega,
          by simp only [mem_Icc] at ht; omega⟩)
        fun j hj => ?_
      have hlt : j < k := by simp only [mem_Icc] at hj; omega
      rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt)), Nat.cast_sub hlt.le]
    · refine Finset.prod_bij (fun j _ => j - k)
        (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ heq => by simp only [mem_Icc] at hj₁ hj₂; omega)
        (fun t ht => ⟨k + t, by simp only [mem_Icc] at ht ⊢; omega, by omega⟩)
        fun j hj => ?_
      have hgt : k < j := by simp only [mem_Icc] at hj; omega
      rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hgt)), neg_sub, Nat.cast_sub hgt.le]
  have hsum_prod :
      (∏ j ∈ (Finset.Icc 1 d).erase k, ((k : ℝ) + (j : ℝ))) * (2 * (k : ℝ)) * (k.factorial : ℝ) =
        ((d + k).factorial : ℝ) := by
    have hmul : (∏ j ∈ (Finset.Icc 1 d).erase k, ((k : ℝ) + (j : ℝ))) * (2 * (k : ℝ)) =
        ∏ j ∈ Finset.Icc 1 d, ((k : ℝ) + (j : ℝ)) := by
      rw [show (2 : ℝ) * (k : ℝ) = (k : ℝ) + (k : ℝ) by ring, mul_comm]
      exact Finset.mul_prod_erase (Finset.Icc 1 d) (fun j : ℕ => (k : ℝ) + (j : ℝ)) hk_mem
    have hnat : ∀ n : ℕ, (∏ j ∈ Finset.Icc 1 n, (k + j)) * k.factorial = (n + k).factorial := by
      intro n
      induction n with
      | zero => simp only [show Finset.Icc 1 0 = ∅ from rfl, prod_empty, one_mul, zero_add]
      | succ m ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), mul_right_comm, ih,
          show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ, mul_comm (m + k + 1),
          show k + (m + 1) = m + k + 1 by omega]
    rw [hmul]
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] using
      congrArg (Nat.cast (R := ℝ)) (hnat d)
  have hden :
      (∏ j ∈ (Finset.Icc 1 d).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
        (2 * (k : ℝ) ^ 2 * ((k - 1).factorial : ℝ)) =
      ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) * ((d + k).factorial : ℝ) := by
    have hfac_split (j : ℕ) :
        |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| = |(k : ℝ) - (j : ℝ)| * ((k : ℝ) + (j : ℝ)) := by
      rw [show (k : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + (j : ℝ))]
    have hk_fac : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
    simp_rw [hfac_split, Finset.prod_mul_distrib]
    rw [hdiff_prod]
    linear_combination ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) * hsum_prod +
      ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) *
        (∏ j ∈ (Finset.Icc 1 d).erase k, ((k : ℝ) + (j : ℝ))) * (2 * (k : ℝ)) * hk_fac
  have hfac_ineq : ∀ t : ℕ, t ≤ d →
      d.factorial * d.factorial ≤ (d - t).factorial * (d + t).factorial := by
    intro t
    induction t with
    | zero => intro _; simp only [Nat.sub_zero, add_zero, le_refl]
    | succ t ih =>
      intro ht
      have h1 : (d - t).factorial = (d - t) * (d - (t + 1)).factorial :=
        (Nat.mul_factorial_pred (by omega : d - t ≠ 0)).symm
      have h2 : (d + (t + 1)).factorial = (d + t + 1) * (d + t).factorial := by
        rw [show d + (t + 1) = (d + t) + 1 by omega, Nat.factorial_succ]
      have hih := ih (by omega)
      rw [h1] at hih
      rw [h2]
      calc d.factorial * d.factorial
          ≤ (d - t) * ((d - (t + 1)).factorial * (d + t).factorial) := by linarith
        _ ≤ (d + t + 1) * ((d - (t + 1)).factorial * (d + t).factorial) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (d - (t + 1)).factorial * ((d + t + 1) * (d + t).factorial) := by ring
  have hfac_r : ((d.factorial : ℝ)) ^ 2 ≤ ((d - k).factorial : ℝ) * ((d + k).factorial : ℝ) := by
    rw [sq]
    exact_mod_cast hfac_ineq k hkd
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Finset.prod_div_distrib, div_le_iff₀ hden_pos]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2 * ((k - 1).factorial : ℝ))
  nlinarith [mul_le_mul_of_nonneg_right hfac_r hfac_pos.le]

/-- Telescoping bound `∏_{j=1}^d (1 + 1 / (12 j²)) ≤ 3 / 2`. -/
private theorem prod_one_add_inv_twelve_sq_le (d : ℕ) :
    ∏ j ∈ Finset.Icc 1 d, (1 + 1 / (12 * (j : ℝ) ^ 2)) ≤ 3 / 2 := by
  have hstep : ∀ n : ℕ,
      ∏ j ∈ Finset.Icc 1 n, (1 + 1 / (12 * (j : ℝ) ^ 2)) ≤
        (3 / 2 : ℝ) / (1 + 1 / (2 * ((n : ℝ) + 1))) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, Nat.cast_zero,
        zero_add, mul_one]
      norm_num
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [Finset.prod_insert (by simp only [mem_Icc]; omega)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hfactor : (1 + 1 / (12 * ((m + 1 : ℕ) : ℝ) ^ 2)) *
          (1 + 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1))) ≤ 1 + 1 / (2 * ((m : ℝ) + 1)) := by
        push_cast
        have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
        field_simp
        nlinarith
      have hden_pos : (0 : ℝ) < 1 + 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1)) := by positivity
      have hden_m : (0 : ℝ) < 1 + 1 / (2 * ((m : ℝ) + 1)) := by positivity
      rw [le_div_iff₀ hden_pos]
      calc (1 + 1 / (12 * ((m + 1 : ℕ) : ℝ) ^ 2)) *
              (∏ j ∈ Finset.Icc 1 m, (1 + 1 / (12 * (j : ℝ) ^ 2))) *
              (1 + 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1)))
          ≤ (1 + 1 / (12 * ((m + 1 : ℕ) : ℝ) ^ 2)) *
              ((3 / 2 : ℝ) / (1 + 1 / (2 * ((m : ℝ) + 1)))) *
              (1 + 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1))) := by
            have hnn : (0 : ℝ) ≤ (1 + 1 / (12 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih hnn) hden_pos.le
        _ = (3 / 2 : ℝ) * (((1 + 1 / (12 * ((m + 1 : ℕ) : ℝ) ^ 2)) *
              (1 + 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1)))) / (1 + 1 / (2 * ((m : ℝ) + 1)))) := by ring
        _ ≤ (3 / 2 : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (div_le_one hden_m).mpr hfactor
        _ = 3 / 2 := mul_one _
  refine (hstep d).trans ?_
  have hnn : (0 : ℝ) ≤ 1 / (2 * ((d : ℝ) + 1)) := by positivity
  exact div_le_self (by norm_num) (by linarith)

/-- Telescoping bound `∑_{k=1}^d 1 / k² ≤ 2`. -/
private theorem sum_inv_sq_le_two (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  have h : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [mem_Icc]; omega)]
        have hih := ih hm
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          rw [div_sub_div _ _ hmpos.ne' hm1pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · linarith [h d hd, show (0 : ℝ) < 1 / (d : ℝ) by positivity]

/-- **Noisy Discrete Lagrange Jump Lemma**: if a real polynomial `q` of degree `≤ d` satisfies
`q(0) ≤ -A` and `q(t) ≥ -ε` at all integers `t ∈ {1, ..., 12 d² + 1}`, then some integer
`t ∈ {1, ..., 12 d² + 1}` satisfies `q(t) ≥ 2 A - 3 ε`. -/
private theorem discrete_lagrange_jump_noisy {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {A ε : ℝ} (h0 : q.eval 0 ≤ -A)
    (hpos : ∀ t : ℕ, 1 ≤ t → t ≤ 12 * d ^ 2 + 1 → -ε ≤ q.eval (t : ℝ)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 12 * d ^ 2 + 1 ∧ 2 * A - 3 * ε ≤ q.eval (t : ℝ) := by
  by_cases hA : A ≤ ε
  · exact ⟨1, le_rfl, by omega, by linarith [hpos 1 le_rfl (by omega)]⟩
  push Not at hA
  have hd_pos : 1 ≤ d := by
    by_contra h0d
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)
    have h1 := hpos 1 le_rfl (by omega)
    rw [hconst, Polynomial.eval_C] at h0 h1
    linarith
  let q' : ℝ[X] := q + Polynomial.C ε
  let s : Finset ℕ := Finset.range (d + 1)
  let v : ℕ → ℝ := fun k => 12 * (k : ℝ) ^ 2 + 1
  have hq'_deg : q'.degree < #s := by
    rw [card_range]
    have hnd : q'.natDegree ≤ d :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hq (by simp))
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hnd)
  have hv_inj : Set.InjOn v s := fun a _ b _ hab =>
    Nat.cast_injective (R := ℝ) ((sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp
      (by dsimp only [v] at hab; linarith))
  have hinterp := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv_inj hq'_deg)
  rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum] at hinterp
  simp only [Polynomial.coe_evalRingHom] at hinterp
  have hq'_nn (k : ℕ) (hk : k ∈ s) : 0 ≤ q'.eval (v k) := by
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h := hpos (12 * k ^ 2 + 1) (by omega) (by nlinarith)
    have hcast : ((12 * k ^ 2 + 1 : ℕ) : ℝ) = v k := by push_cast [v]; rfl
    rw [hcast] at h
    simp only [q', Polynomial.eval_add, Polynomial.eval_C]
    linarith
  have hbasis0 (k : ℕ) : (Lagrange.basis s v k).eval 0 = ∏ j ∈ s.erase k, (-v j) / (v k - v j) := by
    rw [Lagrange.basis, Polynomial.eval_prod]
    exact prod_congr rfl fun j _ => by
      simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, zero_sub, div_eq_mul_inv, mul_comm]
  have h0_erase : s.erase 0 = Finset.Icc 1 d := by
    ext k
    simp only [s, mem_erase, mem_range, mem_Icc]
    omega
  have hL0_nn : 0 ≤ (Lagrange.basis s v 0).eval 0 := by
    rw [hbasis0 0, h0_erase]
    refine Finset.prod_nonneg fun j hj => ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hj).1
    exact div_nonneg_of_nonpos (by dsimp only [v]; nlinarith) (by dsimp only [v]; norm_num)
  have hLk_le (k : ℕ) (hk : k ∈ Finset.Icc 1 d) :
      |(Lagrange.basis s v k).eval 0| ≤ 1 / (4 * (k : ℝ) ^ 2) := by
    have ⟨hk1, hkd⟩ := mem_Icc.mp hk
    rw [hbasis0 k, Finset.abs_prod, ← Finset.mul_prod_erase _ _
      (mem_erase.mpr ⟨(by omega : (0 : ℕ) ≠ k), mem_range.mpr (by omega)⟩),
      Finset.erase_right_comm, h0_erase]
    have hfirst : |(-v 0) / (v k - v 0)| = 1 / (12 * (k : ℝ) ^ 2) := by
      simp only [v, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add, add_sub_cancel_right, abs_div, abs_neg, abs_one]
      rw [abs_of_pos (by positivity)]
    have hrest : ∏ j ∈ (Finset.Icc 1 d).erase k, |(-v j) / (v k - v j)| =
        (∏ j ∈ (Finset.Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2))) *
          ∏ j ∈ (Finset.Icc 1 d).erase k, ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun j hj => ?_
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_erase.mp hj).2).1
      simp only [v, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 12 * (j : ℝ) ^ 2 + 1)]
      rw [show (12 * (k : ℝ) ^ 2 + 1) - (12 * (j : ℝ) ^ 2 + 1) =
          12 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      field_simp
    have h1 : ∏ j ∈ (Finset.Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2)) ≤ 3 / 2 := by
      have hnn : 0 ≤ ∏ j ∈ (Finset.Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hge : 1 ≤ 1 + 1 / (12 * (k : ℝ) ^ 2) := by
        linarith [show (0 : ℝ) ≤ 1 / (12 * (k : ℝ) ^ 2) by positivity]
      exact (by rw [← Finset.mul_prod_erase _ _ hk]; nlinarith :
        _ ≤ ∏ j ∈ Finset.Icc 1 d, (1 + 1 / (12 * (j : ℝ) ^ 2))).trans
          (prod_one_add_inv_twelve_sq_le d)
    have h2 := prod_sq_div_abs_sub_sq_le_two hk1 hkd
    have h2_nn : 0 ≤ ∏ j ∈ (Finset.Icc 1 d).erase k,
        ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) := Finset.prod_nonneg fun _ _ => by positivity
    rw [hfirst, hrest]
    have hprod_le : (∏ j ∈ (Finset.Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2))) *
        (∏ j ∈ (Finset.Icc 1 d).erase k, ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) ≤ 3 :=
      (mul_le_mul h1 h2 h2_nn (by norm_num)).trans_eq (by norm_num)
    calc (1 / (12 * (k : ℝ) ^ 2)) * _ ≤ (1 / (12 * (k : ℝ) ^ 2)) * 3 :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 1 / (4 * (k : ℝ) ^ 2) := by ring
  have hsum_L : ∑ k ∈ Finset.Icc 1 d, |(Lagrange.basis s v k).eval 0| ≤ 1 / 2 := by
    calc ∑ k ∈ Finset.Icc 1 d, |(Lagrange.basis s v k).eval 0|
        ≤ ∑ k ∈ Finset.Icc 1 d, 1 / (4 * (k : ℝ) ^ 2) := sum_le_sum hLk_le
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ (1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two d) (by norm_num)
      _ = 1 / 2 := by norm_num
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ := Finset.exists_max_image
    (Finset.Icc 1 d) (fun k => q'.eval (v k)) ⟨1, mem_Icc.mpr ⟨le_rfl, hd_pos⟩⟩
  have ⟨hk1, hkd⟩ := mem_Icc.mp hkstar_mem
  have hB_nn : 0 ≤ q'.eval (v kstar) := hq'_nn kstar (mem_range.mpr (by omega))
  have hsplit : q'.eval 0 = q'.eval (v 0) * (Lagrange.basis s v 0).eval 0 +
      ∑ k ∈ Finset.Icc 1 d, q'.eval (v k) * (Lagrange.basis s v k).eval 0 := by
    rw [hinterp, ← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < d + 1)), h0_erase]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have habs : |∑ k ∈ Finset.Icc 1 d, q'.eval (v k) * (Lagrange.basis s v k).eval 0| ≤
      (1 / 2 : ℝ) * q'.eval (v kstar) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 d, |q'.eval (v k) * (Lagrange.basis s v k).eval 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 d, q'.eval (v kstar) * |(Lagrange.basis s v k).eval 0| :=
          sum_le_sum fun k hk => by
            have hk_le : k ≤ d := (mem_Icc.mp hk).2
            rw [abs_mul, abs_of_nonneg (hq'_nn k (mem_range.mpr (by omega)))]
            exact mul_le_mul_of_nonneg_right (hkstar_max k hk) (abs_nonneg _)
      _ = q'.eval (v kstar) * ∑ k ∈ Finset.Icc 1 d, |(Lagrange.basis s v k).eval 0| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * q'.eval (v kstar) := by
          linarith [mul_le_mul_of_nonneg_left hsum_L hB_nn]
  have h0_nn : 0 ≤ q'.eval (v 0) * (Lagrange.basis s v 0).eval 0 :=
    mul_nonneg (hq'_nn 0 (mem_range.mpr (by omega : 0 < d + 1))) hL0_nn
  have hq'0 : q'.eval 0 ≤ -(A - ε) := by
    simp only [q', Polynomial.eval_add, Polynomial.eval_C]
    linarith
  refine ⟨12 * kstar ^ 2 + 1, by omega, by nlinarith, ?_⟩
  have hcast : ((12 * kstar ^ 2 + 1 : ℕ) : ℝ) = v kstar := by push_cast [v]; rfl
  rw [hcast]
  have hq'_star : 2 * (A - ε) ≤ q'.eval (v kstar) := by linarith [(abs_le.mp habs).1]
  simp only [q', Polynomial.eval_add, Polynomial.eval_C] at hq'_star
  linarith

/-- Helper: evaluating a univariate substitution `MvPolynomial.aeval sub Q` at `x : ℝ`. -/
private theorem eval_mvPoly_aeval_eq {r : ℕ} (sub : Fin r → ℝ[X]) (Q : MvPolynomial (Fin r) ℝ)
    (x : ℝ) :
    (MvPolynomial.aeval sub Q).eval x = MvPolynomial.eval (fun a => (sub a).eval x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add f g ihf ihg => simp only [map_add, Polynomial.eval_add, ihf, ihg]
  | mul_X f a ihf =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, MvPolynomial.eval_X, ihf]

/-- **Noisy Beigel polynomial bound on `OMB_m`** (generalizing [Beigel1994]): if `p` has degree
`≤ d` on `BitString m`, `|p z| ≤ M` everywhere, `-ε ≤ signVal (omb m z) * p z` everywhere
(`0 ≤ ε`), and `A₀ ≤ p 0`, then for every `r` with `2 * r * (12 * d ^ 2 + 1) ≤ m`,
`(2 : ℝ) ^ r * (A₀ - 3 * ε) ≤ M`. -/
theorem beigel_omb_noisy_bound {m d r : ℕ} {p : BitString m → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin m) d) {M A₀ ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ z : BitString m, |p z| ≤ M)
    (hsign : ∀ z : BitString m, -ε ≤ signVal (omb m z) * p z)
    (h0 : A₀ ≤ p 0)
    (hm : 2 * r * (12 * d ^ 2 + 1) ≤ m) :
    (2 : ℝ) ^ r * (A₀ - 3 * ε) ≤ M := by
  set s : ℕ := 12 * d ^ 2 + 1
  have hs_pos : 0 < s := by positivity
  let blockIdx (j : Fin r) (t : Fin s) : Fin m :=
    ⟨2 * (j.val * s + t.val) + j.val % 2, by
      have : j.val * s + t.val + 1 ≤ r * s := by nlinarith [j.isLt, t.isLt]
      have : 2 * (r * s) = 2 * r * s := by ring
      omega⟩
  have hsep {j₁ j₂ : Fin r} {t₁ t₂ : Fin s} (h : j₁ < j₂) :
      (blockIdx j₁ t₁).val < (blockIdx j₂ t₂).val := by
    have : j₁.val * s + t₁.val + 1 ≤ j₂.val * s := by
      nlinarith [show j₁.val + 1 ≤ j₂.val from h, t₁.isLt]
    simp only [blockIdx]
    omega
  have hblockIdx_lt {j₁ j₂ : Fin r} {t₁ t₂ : Fin s} (h : blockIdx j₁ t₁ < blockIdx j₂ t₂) :
      j₁ < j₂ ∨ (j₁ = j₂ ∧ t₁ < t₂) := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, Fin.lt_def.mpr (by simp only [Fin.lt_def, blockIdx] at h; omega)⟩
    · exact absurd h (not_lt.mpr (hsep hgt).le)
  have hblockIdx_inj : Function.Injective (fun u : Fin r × Fin s => blockIdx u.1 u.2) := by
    rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ heq
    rcases lt_trichotomy j₁ j₂ with h | rfl | h
    · exact absurd (congrArg Fin.val heq) (ne_of_lt (hsep h))
    · have hval : 2 * (j₁.val * s + t₁.val) + j₁.val % 2 =
          2 * (j₁.val * s + t₂.val) + j₁.val % 2 := congrArg Fin.val heq
      exact Prod.ext rfl (Fin.ext (show t₁.val = t₂.val by omega))
    · exact absurd (congrArg Fin.val heq).symm (ne_of_lt (hsep h))
  let emb (x : BitString (r * s)) : BitString m := fun i =>
    if h : ∃ u : Fin r × Fin s, blockIdx u.1 u.2 = i then
      x (finProdFinEquiv (Classical.choose h))
    else false
  have hemb_apply (x : BitString (r * s)) (j : Fin r) (t : Fin s) :
      emb x (blockIdx j t) = x (finProdFinEquiv (j, t)) := by
    have hex : ∃ u : Fin r × Fin s, blockIdx u.1 u.2 = blockIdx j t := ⟨(j, t), rfl⟩
    simp only [emb, hex, ↓reduceDIte]
    rw [hblockIdx_inj (a₁ := Classical.choose hex) (a₂ := (j, t)) (Classical.choose_spec hex)]
  have hp_emb_deg : (fun x : BitString (r * s) => p (emb x)) ∈ lowDegree ℝ (Fin (r * s)) d := by
    refine comp_mem_lowDegree (fun i => ?_) hp
    by_cases h : ∃ u : Fin r × Fin s, blockIdx u.1 u.2 = i
    · simpa only [emb, h, ↓reduceDIte] using
        bitVal_mem_lowDegree (finProdFinEquiv (Classical.choose h))
    · simpa only [emb, h, ↓reduceDIte, bitVal_false] using const_mem_lowDegree 1 (0 : ℝ)
  obtain ⟨Q, hQdeg, hQeval⟩ :=
    exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage (w := s) (s := r) hp_emb_deg
  have hlayer_ne (k : Fin r → ℕ) (hk : ∀ j, k j ≤ s) : (blockLayer s r k).Nonempty := by
    let x : BitString (r * s) := fun u =>
      decide ((finProdFinEquiv.symm u).2.val < k (finProdFinEquiv.symm u).1)
    refine ⟨x, mem_filter.mpr ⟨mem_univ x, fun j => ?_⟩⟩
    have hfn : (fun t : Fin s => x (finProdFinEquiv (j, t))) = fun t => decide (t.val < k j) :=
      funext fun t => by simp only [x, Equiv.symm_apply_apply]
    rw [hfn, weight]
    exact (Finset.card_bij (fun t _ => t.val)
      (fun t ht => mem_range.mpr
        (by simpa only [mem_filter, mem_univ, true_and, decide_eq_true_eq] using ht))
      (fun _ _ _ _ heq => Fin.ext heq)
      (fun a ha => ⟨⟨a, lt_of_lt_of_le (mem_range.mp ha) (hk j)⟩,
        mem_filter.mpr ⟨mem_univ _, decide_eq_true (mem_range.mp ha)⟩, rfl⟩)).trans (card_range _)
  have homb_layer {k : Fin r → ℕ} {j : Fin r} (hj_pos : 1 ≤ k j)
      (habove : ∀ j' : Fin r, j < j' → k j' = 0)
      {x : BitString (r * s)} (hx : x ∈ blockLayer s r k) :
      omb m (emb x) = decide (j.val % 2 = 0) := by
    have hne_j : (univ.filter fun t : Fin s => x (finProdFinEquiv (j, t)) = true).Nonempty :=
      Finset.card_pos.mp
        ((Nat.lt_of_lt_of_le Nat.zero_lt_one hj_pos).trans_eq ((mem_filter.mp hx).2 j).symm)
    let t_max : Fin s := (univ.filter fun t : Fin s => x (finProdFinEquiv (j, t)) = true).max' hne_j
    have htop_true : emb x (blockIdx j t_max) = true := by
      rw [hemb_apply]
      exact (mem_filter.mp (Finset.max'_mem _ hne_j)).2
    have htop_above : ∀ i : Fin m, blockIdx j t_max < i → emb x i = false := by
      intro i hi
      dsimp only [emb]
      split_ifs with hex
      · rcases hch : Classical.choose hex with ⟨u1, u2⟩
        have hspec := Classical.choose_spec hex
        rw [hch] at hspec
        cases hxu : x (finProdFinEquiv (u1, u2))
        · rfl
        · exfalso
          rcases hblockIdx_lt (hspec ▸ hi) with hgt | ⟨rfl, ht_gt⟩
          · exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨u2, mem_filter.mpr ⟨mem_univ _, hxu⟩⟩)
              (((mem_filter.mp hx).2 u1).trans (habove u1 hgt))
          · exact not_le.mpr ht_gt (Finset.le_max' _ u2 (mem_filter.mpr ⟨mem_univ _, hxu⟩))
      · rfl
    have hpar : (blockIdx j t_max).val % 2 = j.val % 2 := by simp only [blockIdx]; omega
    rw [Bool.eq_iff_iff, omb_eq_true_iff, decide_eq_true_iff]
    refine ⟨fun ⟨h', hh'_true, hh'_even, hh'_above⟩ => ?_,
      fun hj_even => ⟨blockIdx j t_max, htop_true, by omega, htop_above⟩⟩
    rcases lt_trichotomy h' (blockIdx j t_max) with hlt | rfl | hgt
    · exact absurd ((hh'_above _ hlt).symm.trans htop_true) Bool.false_ne_true
    · omega
    · exact absurd ((htop_above _ hgt).symm.trans hh'_true) Bool.false_ne_true
  have hQ_sign {k : Fin r → ℕ} {j : Fin r} (hk : ∀ a, k a ≤ s) (hj_pos : 1 ≤ k j)
      (habove : ∀ j' : Fin r, j < j' → k j' = 0) :
      -ε ≤ (-1 : ℝ) ^ (j.val + 1) * MvPolynomial.eval (fun a => (k a : ℝ)) Q := by
    rw [hQeval k hk, multiLayerAverage, Finset.mul_expect]
    have hsig : (-1 : ℝ) ^ (j.val + 1) = signVal (decide (j.val % 2 = 0)) := by
      rcases Nat.mod_two_eq_zero_or_one j.val with h | h
      · simpa only [h, decide_true, signVal_true] using Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      · simpa only [show j.val % 2 ≠ 0 by omega, decide_false, signVal_false] using
          Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    refine Finset.le_expect (hlayer_ne k hk) fun x hx => ?_
    rw [hsig, ← homb_layer hj_pos habove hx]
    exact hsign (emb x)
  have hQ_abs {k : Fin r → ℕ} (hk : ∀ a, k a ≤ s) :
      |MvPolynomial.eval (fun a => (k a : ℝ)) Q| ≤ M := by
    have hpos : (0 : ℝ) < (#(blockLayer s r k) : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hlayer_ne k hk))
    rw [hQeval k hk, multiLayerAverage, Finset.expect_eq_sum_div_card, abs_div, abs_of_pos hpos,
      div_le_iff₀ hpos]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun x _ => hM (emb x)).trans_eq (by simp only [sum_const, nsmul_eq_mul, mul_comm])
  have hQ_zero : A₀ ≤ MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q := by
    have huniq : blockLayer s r (fun _ => 0) = {0} := by
      ext x
      simp only [blockLayer, mem_filter, mem_univ, true_and, mem_singleton, weight,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Bool.not_eq_true]
      refine ⟨fun hx => funext fun u => ?_, fun hx j _ _ => hx ▸ rfl⟩
      obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u
      exact hx j (x := t) trivial
    have hemb0 : emb 0 = 0 := funext fun i => by
      dsimp only [emb]
      split_ifs <;> rfl
    have hev : MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q = p 0 := by
      simpa only [Nat.cast_zero, multiLayerAverage, huniq, Finset.expect_singleton, hemb0] using
        hQeval (fun _ => 0) fun _ => Nat.zero_le s
    exact hev.symm ▸ h0
  have hind : ∀ t : ℕ, t ≤ r →
      ∃ k : Fin r → ℕ, (∀ j, k j ≤ s) ∧ (∀ j : Fin r, t ≤ j.val → k j = 0) ∧
        (2 : ℝ) ^ t * (A₀ - 3 * ε) + 3 * ε ≤
          (-1 : ℝ) ^ t * MvPolynomial.eval (fun a => (k a : ℝ)) Q := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ => Nat.zero_le s, fun _ _ => rfl, ?_⟩
      simpa only [pow_zero, one_mul, sub_add_cancel, Nat.cast_zero] using hQ_zero
    | succ t ih =>
      intro ht
      obtain ⟨k, hk_le, hk_hi, hk_val⟩ := ih (by omega)
      let jt : Fin r := ⟨t, by omega⟩
      let sub : Fin r → ℝ[X] := fun a => if a = jt then Polynomial.X else Polynomial.C (k a : ℝ)
      let q : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ (t + 1)) * MvPolynomial.aeval sub Q
      have hq_deg : q.natDegree ≤ d := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
        rw [Polynomial.algebraMap_eq]
        refine (Polynomial.natDegree_C_mul_le _ _).trans <|
          (Polynomial.natDegree_prod_le _ _).trans <|
            ((sum_le_sum fun a _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (by
              dsimp only [sub]
              split_ifs
              · exact Polynomial.natDegree_X_le
              · simp only [Polynomial.natDegree_C, Nat.zero_le]))).trans_eq
                (by simp only [mul_one])).trans <|
              (show ∑ a : Fin r, e a ≤ Q.totalDegree by
                rw [← Finsupp.sum_fintype e (fun _ c => c) fun _ => rfl]
                exact Finset.le_sup (f := fun e' : Fin r →₀ ℕ => e'.sum fun _ c => c) he).trans
                hQdeg
      have hq_eval (x : ℝ) :
          q.eval x = (-1 : ℝ) ^ (t + 1) *
            MvPolynomial.eval (Function.update (fun a => (k a : ℝ)) jt x) Q := by
        dsimp only [q]
        rw [Polynomial.eval_mul, Polynomial.eval_C, eval_mvPoly_aeval_eq]
        congr 1
        refine congrArg (fun v => MvPolynomial.eval v Q) (funext fun a => ?_)
        simp only [sub, Function.update_apply]
        split_ifs <;> simp only [Polynomial.eval_X, Polynomial.eval_C]
      have hupd_cast (u : ℕ) :
          Function.update (fun a => (k a : ℝ)) jt (u : ℝ) =
            fun a => (Function.update k jt u a : ℝ) :=
        (Function.comp_update (Nat.cast (R := ℝ)) k jt u).symm
      have hupd_le (u : ℕ) (hus : u ≤ s) (a : Fin r) : Function.update k jt u a ≤ s := by
        rw [Function.update_apply]
        split_ifs
        exacts [hus, hk_le a]
      have hq0 : q.eval 0 ≤ -((2 : ℝ) ^ t * (A₀ - 3 * ε) + 3 * ε) := by
        rw [hq_eval 0, show (0 : ℝ) = ((k jt : ℕ) : ℝ) by rw [hk_hi jt le_rfl, Nat.cast_zero],
          Function.update_eq_self, pow_succ, mul_neg_one, neg_mul]
        linarith
      have hq_pos (u : ℕ) (hu1 : 1 ≤ u) (hus : u ≤ s) : -ε ≤ q.eval (u : ℝ) := by
        rw [hq_eval (u : ℝ), hupd_cast u]
        refine hQ_sign (k := Function.update k jt u) (j := jt) (hupd_le u hus)
          (by simpa only [Function.update_self] using hu1) fun j' hj' => ?_
        rw [Function.update_of_ne (ne_of_gt hj')]
        exact hk_hi j' (le_of_lt hj')
      obtain ⟨u, hu1, hus, hqu⟩ := discrete_lagrange_jump_noisy hq_deg hq0 hq_pos
      refine ⟨Function.update k jt u, hupd_le u hus, fun j' hj' => ?_, ?_⟩
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_succ_le hj')))]
        exact hk_hi j' (by omega)
      · rw [hq_eval (u : ℝ), hupd_cast u] at hqu
        rw [pow_succ']
        linarith
  obtain ⟨k, hk_le, -, hk_val⟩ := hind r le_rfl
  have hle : (-1 : ℝ) ^ r * MvPolynomial.eval (fun a => (k a : ℝ)) Q ≤ M :=
    (le_abs_self _).trans <| by
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hQ_abs hk_le
  linarith

/-- **Beigel's (*Computational Complexity* 1994; conf. SCT 1992) PTF dynamic-range lower bound on
`OMB_m`** [Beigel1994]: every degree-`d` real polynomial `p` sign-representing `omb m` with unit
margin (`1 ≤ signVal (omb m z) * p z`) and range `|p z| ≤ M` satisfies
`2 ^ (m / (24 * d ^ 2 + 2)) ≤ M`. -/
theorem beigel_omb_ptf_range_ge {m d : ℕ} {p : BitString m → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin m) d) {M : ℝ}
    (hM : ∀ z : BitString m, |p z| ≤ M)
    (hsign : ∀ z : BitString m, 1 ≤ signVal (omb m z) * p z) :
    (2 : ℝ) ^ (m / (24 * d ^ 2 + 2)) ≤ M := by
  have h0 : (1 : ℝ) ≤ p 0 := by
    have := hsign 0
    rwa [omb_zero, signVal_false, one_mul] at this
  have hdiv : 2 * (m / (24 * d ^ 2 + 2)) * (12 * d ^ 2 + 1) ≤ m := by
    have h := Nat.mul_div_le m (24 * d ^ 2 + 2)
    have heq : 2 * (m / (24 * d ^ 2 + 2)) * (12 * d ^ 2 + 1) =
        (24 * d ^ 2 + 2) * (m / (24 * d ^ 2 + 2)) := by ring
    omega
  have h := beigel_omb_noisy_bound hp (le_rfl : (0 : ℝ) ≤ 0) hM
    (fun z => by linarith [hsign z]) h0 hdiv
  simpa only [mul_zero, sub_zero, mul_one] using h

/-- **Beigel's (*Computational Complexity* 1994; conf. SCT 1992) integer PTF weight lower bound on
`OMB_m`** [Beigel1994]: any degree-`d` integer-coefficient polynomial threshold function
`∑_{|S| ≤ d} c S * monomial S` computing `omb m` with margin `≥ 1` has `ℓ₁` coefficient weight at
least `2 ^ (m / (24 * d ^ 2 + 2))`. -/
theorem beigel_omb_ptf_weight_ge {m d : ℕ} (c : Finset (Fin m) → ℤ)
    (hsign : ∀ z : BitString m,
      1 ≤ signVal (omb m z) * ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) * monomial ℝ S z) :
    2 ^ (m / (24 * d ^ 2 + 2)) ≤ ∑ S : Finset (Fin m) with #S ≤ d, (c S).natAbs := by
  let p : BitString m → ℝ :=
    fun z => ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) * monomial ℝ S z
  have hp_deg : p ∈ lowDegree ℝ (Fin m) d := by
    have hfun : p = ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) • monomial ℝ S := by
      funext z; simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact sum_mem_lowDegree _ fun S hS =>
      Submodule.smul_mem _ _ (monomial_mem_lowDegree (mem_filter.mp hS).2)
  have hM (z : BitString m) :
      |p z| ≤ ((∑ S : Finset (Fin m) with #S ≤ d, (c S).natAbs : ℕ) : ℝ) := by
    calc |p z| ≤ ∑ S : Finset (Fin m) with #S ≤ d, |(c S : ℝ) * monomial ℝ S z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : Finset (Fin m) with #S ≤ d, ((c S).natAbs : ℝ) := by
          refine sum_le_sum fun S _ => ?_
          rw [abs_mul, monomial_apply, Nat.cast_natAbs, Int.cast_abs]
          split_ifs <;> simp [abs_nonneg]
      _ = _ := (Nat.cast_sum _ _).symm
  have hreal := beigel_omb_ptf_range_ge hp_deg hM hsign
  exact_mod_cast hreal

/-- **Inapproximability of `OMB_m` in degree `d`** [Beigel1994], [BuhrmanVereshchaginDeWolf2007],
[Sherstov2007]: if `0 < δ` and `2 / δ < 2 ^ (m / (24 * d ^ 2 + 2))`, then `omb m` cannot be
`(1 - δ)`-approximated in `ℓ^∞` by any degree-`d` real polynomial. -/
theorem not_isApproxByDegree_omb {m d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgt : 2 / δ < (2 : ℝ) ^ (m / (24 * d ^ 2 + 2))) :
    ¬ IsApproxByDegree d (1 - δ) (omb m) := by
  rintro ⟨q, hqdeg, hqerr⟩
  let p : BitString m → ℝ := fun z => (1 / δ) * q z
  have hp_deg : p ∈ lowDegree ℝ (Fin m) d := by
    have : p = (1 / δ) • q := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hqdeg
  have hsign (z : BitString m) : 1 ≤ signVal (omb m z) * p z := by
    have h1 := hqerr z
    have h2 : signVal (omb m z) * (signVal (omb m z) - q z) ≤ 1 - δ := by
      calc signVal (omb m z) * (signVal (omb m z) - q z)
          ≤ |signVal (omb m z) * (signVal (omb m z) - q z)| := le_abs_self _
        _ = |signVal (omb m z) - q z| := by rw [abs_mul, abs_signVal, one_mul]
        _ ≤ 1 - δ := h1
    have h3 : signVal (omb m z) * (signVal (omb m z) - q z) = 1 - signVal (omb m z) * q z := by
      rw [mul_sub, signVal_mul_self]
    have hδ_le : δ ≤ signVal (omb m z) * q z := by linarith
    dsimp only [p]
    rw [← mul_assoc, mul_comm (signVal (omb m z)), mul_assoc, one_div, inv_mul_eq_div,
      one_le_div hδ]
    exact hδ_le
  have hM (z : BitString m) : |p z| ≤ 2 / δ := by
    have h1 := hqerr z
    have hq_le : |q z| ≤ 2 := by
      have htri : |q z| - |signVal (omb m z)| ≤ |q z - signVal (omb m z)| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_signVal, abs_sub_comm] at htri
      linarith
    dsimp only [p]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hq_le hδ.le
  have hlb := beigel_omb_ptf_range_ge hp_deg hM hsign
  linarith

/-! ### 3. Pattern-Matrix `MAJ ∘ THR_∞` Lower Bounds, `PP^{cc} ⊂ UPP^{cc}`, & `tribes ∘ PM` -/

private theorem sum_patternMatrix_eq_zero_of_isDualPoly {n k d : ℕ} {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ) :
    ∑ x, ∑ y, patternMatrix n k ψ x y = 0 := by
  have hψ0 : ∑ z : Fin n → Bool, ψ z = 0 := by
    have horth := hdual.orth ∅ (Nat.zero_le d)
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card] at horth
    simp only [chi_empty, mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at horth
    exact (div_eq_zero_iff.mp horth).resolve_right (by positivity)
  simpa only [patternMatrix, Matrix.of_apply, hψ0, mul_zero] using
    sum_patternProj (n := n) (k := k) ψ

/-- Exact pattern-matrix rectangle discrepancy from `PatternMatrix.abs_sum_mul_patternMatrix_le`. -/
private theorem abs_sum_rect_patternMatrix_le {n k d : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ)
    (A : Finset (Fin n → Fin k → Bool))
    (B : Finset ((Fin n → Fin k) × (Fin n → Bool))) :
    |∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y| ≤
      (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1)))) *
        √((A.card : ℝ) * (B.card : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hspec_max : patternSpectralMax n k ψ ≤ (1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1)) := by
    have h1 := patternSpectralMax_le_of_pure_high_degree (d := d + 1) hk ψ
      fun S hS => hdual.orth S (Nat.lt_succ_iff.mp hS)
    have hexp : 𝔼 z : Fin n → Bool, |ψ z| = 1 / (2 : ℝ) ^ n := by
      rw [Fintype.expect_eq_sum_div_card, hdual.l1_eq_one]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
    rwa [hexp] at h1
  have hbil := abs_sum_mul_patternMatrix_le hk ψ
    (fun x => if x ∈ A then 1 else 0) (fun y => if y ∈ B then 1 else 0)
  have hsum_AB :
      ∑ x, ∑ y, (if x ∈ A then (1 : ℝ) else 0) * patternMatrix n k ψ x y *
          (if y ∈ B then 1 else 0) =
        ∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y := by
    calc _ = ∑ x, if x ∈ A then ∑ y, (if y ∈ B then patternMatrix n k ψ x y else 0) else 0 :=
          sum_congr rfl fun x _ => by
            by_cases hx : x ∈ A
            · simp only [hx, ↓reduceIte, one_mul]
              exact sum_congr rfl fun y _ => by
                split_ifs <;> simp only [mul_one, mul_zero]
            · simp only [hx, ↓reduceIte, zero_mul, sum_const_zero]
      _ = ∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y := by
          simp only [Finset.sum_ite_mem, Finset.univ_inter]
  have hA : √(∑ x : Fin n → Fin k → Bool, (if x ∈ A then (1 : ℝ) else 0) ^ 2) = √(A.card : ℝ) := by
    congr 1
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hB : √(∑ y : (Fin n → Fin k) × (Fin n → Bool), (if y ∈ B then (1 : ℝ) else 0) ^ 2) =
      √(B.card : ℝ) := by
    congr 1
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum_AB, hA, hB] at hbil
  refine hbil.trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc]
  have h1 : √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * patternSpectralMax n k ψ ≤
      √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1))) :=
    mul_le_mul_of_nonneg_left hspec_max (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- Dyadic-prefix Lindsey correlation bound for any two-party comparison gate against a dual
pattern matrix `patternMatrix n k ψ`. -/
private theorem abs_sum_patternMatrix_mul_signVal_gt_le {n k d : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ)
    (u : (Fin n → Fin k → Bool) → ℝ)
    (v : ((Fin n → Fin k) × (Fin n → Bool)) → ℝ) :
    |∑ x, ∑ y, patternMatrix n k ψ x y * signVal (decide (0 ≤ u x + v y))| ≤
      (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsum0 := sum_patternMatrix_eq_zero_of_isDualPoly (k := k) hdual
  have hrew :
      (∑ x, ∑ y, patternMatrix n k ψ x y * signVal (decide (0 ≤ u x + v y))) =
        -2 * ∑ x, ∑ y, patternMatrix n k ψ x y * ((decide (0 ≤ u x + v y)).toNat : ℝ) := by
    have hpt (b : Bool) : signVal b = 1 - 2 * (b.toNat : ℝ) := by cases b <;> norm_num
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, mul_one, hsum0, zero_sub,
      show ∀ a b : ℝ, a * (2 * b) = 2 * (a * b) from fun a b => by ring, ← Finset.mul_sum]
    ring
  rw [hrew, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  set lam : ℝ :=
    √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1)))
  have hhalf := abs_sum_mul_halfspace_le (patternMatrix n k ψ) (lam := lam)
    (by positivity) (abs_sum_rect_patternMatrix_le hk hdual) u v
  have hcardX : Fintype.card (Fin n → Fin k → Bool) = 2 ^ (n * k) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm k n]
  have hcardY : (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ) = (2 * (k : ℝ)) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm, ← mul_pow]
  have hclog : Nat.clog 2 (Fintype.card (Fin n → Fin k → Bool)) = n * k := by
    rw [hcardX, Nat.clog_pow 2 (n * k) one_lt_two]
  have hXreal : (Fintype.card (Fin n → Fin k → Bool) : ℝ) = (2 : ℝ) ^ (n * k) := by
    rw [hcardX]; exact_mod_cast rfl
  rw [hclog, hXreal, hcardY] at hhalf
  have hsimp :
      2 * ((((n * k : ℕ) : ℝ) + 1) * lam * √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n)) =
        (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
    dsimp only [lam]
    have hsq : √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
        √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) = (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n :=
      Real.mul_self_sqrt (by positivity)
    have hmul : (2 * (k : ℝ)) ^ n = (2 : ℝ) ^ n * (k : ℝ) ^ n := mul_pow 2 (k : ℝ) n
    push_cast
    calc 2 * (((n : ℝ) * (k : ℝ) + 1) *
            (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
              ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1)))) *
            √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n))
        = 2 * ((n : ℝ) * (k : ℝ) + 1) *
            (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
              √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n)) *
            ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1))) := by ring
      _ = 2 * ((n : ℝ) * (k : ℝ) + 1) * ((2 : ℝ) ^ (n * k) * ((2 : ℝ) ^ n * (k : ℝ) ^ n)) *
            ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1))) := by rw [hsq, hmul]
      _ = (2 * ((n : ℝ) * (k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) *
            ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp
  linarith

/-- Elementary pointwise signed-margin inequality for the weighted discriminator lemma. -/
private theorem pointwise_weighted_disc {m s σ W : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h1 : 1 ≤ σ * s) (hs : |s| ≤ 2 * W + 1) :
    |m| - (W + 1) * (|m| - σ * m) ≤ m * s := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  by_cases hpos : 0 ≤ σ * m
  · have heq : σ * m = |m| := by
      rw [← abs_of_nonneg hpos, abs_mul, hσabs, one_mul]
    have hms : m * s = (σ * m) * (σ * s) := by linear_combination -(m * s) * hσ2
    rw [hms, heq]
    nlinarith [abs_nonneg m]
  · have hneg : σ * m < 0 := not_le.mp hpos
    have heq : σ * m = -|m| := by
      have : -(σ * m) = |m| := by
        rw [← abs_of_neg hneg, abs_mul, hσabs, one_mul]
      linarith
    have hms : -|m| * (2 * W + 1) ≤ m * s := by
      have habs : |m * s| ≤ |m| * (2 * W + 1) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg m)
      linarith [(abs_le.mp habs).1]
    rw [heq]
    linarith

/-- A two-party communication `MAJ ∘ GT` circuit on `X × Y`: a signed integer-weight top threshold
gate over arbitrary two-party comparison gates `decide (0 ≤ u_j x + v_j y)`. -/
structure MajOfGtGate (X Y : Type*) where
  /-- Number of bottom comparison gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Left player's real score for each comparison gate. -/
  leftScore : Fin gateCount → X → ℝ
  /-- Right player's real score for each comparison gate. -/
  rightScore : Fin gateCount → Y → ℝ

/-- Evaluate a `MajOfGtGate` on `(x, y)`. -/
@[expose]
noncomputable def MajOfGtGate.eval {X Y : Type*} (C : MajOfGtGate X Y) (x : X) (y : Y) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j => decide (0 ≤ C.leftScore j x + C.rightScore j y)

/-- Signed `ℓ₁`-weight `∑ j, |c_j|` of the top threshold gate. -/
@[expose]
def MajOfGtGate.topWeightL1 {X Y : Type*} (C : MajOfGtGate X Y) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- **Universal Pattern-Matrix Generalized Discrepancy Lower Bound for `MAJ ∘ GT` (and
`MAJ ∘ THR_∞`)**: if `f : (Fin n → Bool) → Bool` admits a dual polynomial `ψ` with
`IsDualPoly d γ f ψ` (`1 ≤ k`), then every `MajOfGtGate` computing `patternFun n k f`
satisfies
`1 ≤ (C.topWeightL1 + 1) * ((1 - γ) + 2 * (n * k + 1) / √(k ^ (d + 1)))`. -/
theorem majOfGt_patternFun_lower_bound {n k d : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ)
    (C : MajOfGtGate (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)))
    (hC : ∀ x y, C.eval x y = patternFun n k f x y) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - γ) + 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) := by
  classical
  by_cases hγ : 0 < γ
  · let X := Fin n → Fin k → Bool
    let Y := (Fin n → Fin k) × (Fin n → Bool)
    let M := patternMatrix n k ψ
    set Z : ℝ := (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n
    have hZ_pos : 0 < Z := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      positivity
    have hnorm : ∑ x : X, ∑ y : Y, |M x y| = Z := by
      simpa only [M, patternMatrix, Matrix.of_apply, hdual.l1_eq_one, mul_one, Z] using
        sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
    have hcorr : γ * Z ≤ ∑ x : X, ∑ y : Y, M x y * signVal (patternFun n k f x y) := by
      have hrew : ∑ x : X, ∑ y : Y, M x y * signVal (patternFun n k f x y) =
          Z * ∑ z : Fin n → Bool, ψ z * signVal (f z) := by
        simpa only [M, patternMatrix, patternFun, Matrix.of_apply, Z] using
          sum_patternProj (n := n) (k := k) (fun z => ψ z * signVal (f z))
      rw [hrew]
      nlinarith [hdual.corr_ge]
    have hsum0 : ∑ x : X, ∑ y : Y, M x y = 0 := sum_patternMatrix_eq_zero_of_isDualPoly hdual
    set W : ℕ := C.topWeightL1
    let e : ((j : Fin C.gateCount) × Fin (C.topWeight j).natAbs) ≃ Fin W :=
      (Fintype.equivFin _).trans (finCongr (by simp only [W, MajOfGtGate.topWeightL1,
        Fintype.card_sigma, Fintype.card_fin]))
    let g (j : Fin C.gateCount) (x : X) (y : Y) : Bool :=
      decide (0 ≤ C.leftScore j x + C.rightScore j y)
    let g' (j : Fin C.gateCount) (x : X) (y : Y) : Bool :=
      if C.topWeight j < 0 then !(g j x y) else g j x y
    let v (x : X) (y : Y) (i : Fin W) : Bool := g' (e.symm i).1 x y
    let shift : ℤ :=
      ∑ j : Fin C.gateCount, if C.topWeight j < 0 then ((C.topWeight j).natAbs : ℤ) else 0
    let θN : ℕ := (C.topThreshold + shift).toNat
    have hwt (x : X) (y : Y) :
        weight (v x y) = ∑ j : Fin C.gateCount, (C.topWeight j).natAbs * (g' j x y).toNat := by
      rw [weight_eq_sum_toNat]
      simpa only [smul_eq_mul] using
        sum_replicated (fun j => (C.topWeight j).natAbs) e (fun j => (g' j x y).toNat)
    have hC_th (x : X) (y : Y) : patternFun n k f x y = threshold W θN (v x y) := by
      rw [← hC x y, MajOfGtGate.eval, intLtfEval, threshold_apply, Bool.eq_iff_iff,
        decide_eq_true_iff, decide_eq_true_iff]
      have hsumZ := sum_int_mul_toNat_add_negWeightShift C.topWeight (fun j => g j x y)
      rw [← hwt x y] at hsumZ
      have hto : θN ≤ weight (v x y) ↔ C.topThreshold + shift ≤ (weight (v x y) : ℤ) := Int.toNat_le
      change C.topThreshold ≤ ∑ j, C.topWeight j * ((g j x y).toNat : ℤ) ↔ _
      rw [hto, ← hsumZ]
      omega
    have hθle : θN ≤ W + 1 := by
      by_contra hgt
      have hfalse (x : X) (y : Y) : patternFun n k f x y = false :=
        (hC_th x y).trans (threshold_eq_false_of_lt (by omega) (v x y))
      have hzero : ∑ x : X, ∑ y : Y, M x y * signVal (patternFun n k f x y) = 0 := by
        simp only [hfalse, signVal_false, mul_one, hsum0]
      linarith [mul_pos hγ hZ_pos]
    set c : ℝ := 2 * (θN : ℝ) - 1 - (W : ℝ)
    have hc_abs : |c| ≤ (W : ℝ) + 1 := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) θN], by
      have : (θN : ℝ) ≤ (W : ℝ) + 1 := by exact_mod_cast hθle
      linarith⟩
    let S (x : X) (y : Y) : ℝ := c + ∑ i : Fin W, signVal (v x y i)
    have hS_margin (x : X) (y : Y) : 1 ≤ signVal (patternFun n k f x y) * S x y := by
      dsimp only [S]
      rw [sum_signVal_eq_sub_two_mul_weight, hC_th x y, threshold_apply]
      by_cases hle : θN ≤ weight (v x y)
      · have : (θN : ℝ) ≤ (weight (v x y) : ℝ) := by exact_mod_cast hle
        simp only [hle, decide_true, signVal_true, c]
        linarith
      · have : (weight (v x y) : ℝ) + 1 ≤ (θN : ℝ) := by
          exact_mod_cast (by omega : weight (v x y) + 1 ≤ θN)
        simp only [hle, decide_false, signVal_false, c]
        linarith
    have hS_abs (x : X) (y : Y) : |S x y| ≤ 2 * (W : ℝ) + 1 := by
      have hsum_abs : |∑ i : Fin W, signVal (v x y i)| ≤ (W : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (by
          simp only [abs_signVal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
      linarith [abs_add_le c (∑ i : Fin W, signVal (v x y i))]
    have hlo : (1 - ((W : ℝ) + 1) * (1 - γ)) * Z ≤ ∑ x : X, ∑ y : Y, M x y * S x y := by
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
        Finset.sum_le_sum fun y (_ : y ∈ univ) =>
          pointwise_weighted_disc (m := M x y)
            (by cases patternFun n k f x y <;> [exact Or.inl rfl; exact Or.inr rfl])
            (hS_margin x y) (hS_abs x y)
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
      have hcomm : (∑ x : X, ∑ y : Y, signVal (patternFun n k f x y) * M x y) =
          ∑ x : X, ∑ y : Y, M x y * signVal (patternFun n k f x y) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_comm _ _
      rw [hcomm, hnorm] at hsum
      nlinarith [show (0 : ℝ) ≤ (W : ℝ) + 1 by positivity]
    have hhi : ∑ x : X, ∑ y : Y, M x y * S x y ≤
        (W : ℝ) * (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by
      have hdecomp : (∑ x : X, ∑ y : Y, M x y * S x y) =
          c * (∑ x : X, ∑ y : Y, M x y) +
            ∑ j : Fin C.gateCount, ((C.topWeight j).natAbs : ℝ) *
              ∑ x : X, ∑ y : Y, M x y * signVal (g' j x y) := by
        have h1 (x : X) : ∑ y : Y, M x y * S x y =
            c * (∑ y : Y, M x y) + ∑ i : Fin W, ∑ y : Y, M x y * signVal (v x y i) := by
          simp_rw [S, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
          rw [Finset.sum_comm]
          congr 1
          exact sum_congr rfl fun _ _ => mul_comm _ _
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simpa only [v, nsmul_eq_mul] using
          sum_replicated (fun j => (C.topWeight j).natAbs) e
            (fun j => ∑ x : X, ∑ y : Y, M x y * signVal (g' j x y))
      rw [hdecomp, hsum0, mul_zero, zero_add]
      have hbound (j : Fin C.gateCount) :
          ∑ x : X, ∑ y : Y, M x y * signVal (g' j x y) ≤
            (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by
        refine (le_abs_self _).trans ?_
        have habs : |∑ x : X, ∑ y : Y, M x y * signVal (g' j x y)| =
            |∑ x : X, ∑ y : Y, M x y * signVal (g j x y)| := by
          dsimp only [g']
          split_ifs
          · rw [show (∑ x : X, ∑ y : Y, M x y * signVal (!g j x y)) =
                -(∑ x : X, ∑ y : Y, M x y * signVal (g j x y)) by
              simp_rw [signVal_not, mul_neg, Finset.sum_neg_distrib], abs_neg]
          · rfl
        exact habs.trans_le
          (abs_sum_patternMatrix_mul_signVal_gt_le hk hdual (C.leftScore j) (C.rightScore j))
      calc _ ≤ ∑ j : Fin C.gateCount, ((C.topWeight j).natAbs : ℝ) *
              ((2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbound j) (Nat.cast_nonneg _)
        _ = (W : ℝ) * (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, mul_assoc]
            rfl
    have hcomb : (1 - ((W : ℝ) + 1) * (1 - γ)) * Z ≤
        ((W : ℝ) + 1) * (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by
      have hnn : 0 ≤ (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by positivity
      nlinarith
    have hcancel := le_of_mul_le_mul_right hcomb hZ_pos
    nlinarith [mul_add ((W : ℝ) + 1) (1 - γ) (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)))]
  · have hnn : 0 ≤ 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)) := by positivity
    nlinarith [not_lt.mp hγ, Nat.cast_nonneg (α := ℝ) C.topWeightL1]

/-- Corollary from approximate-degree inapproximability: if `f` cannot be `ε₀`-approximated in
degree `d`, then every `MajOfGtGate` computing `patternFun n k f` (`1 ≤ k`) satisfies
`1 ≤ (C.topWeightL1 + 1) * ((1 - ε₀) + 2 * (n * k + 1) / √(k ^ (d + 1)))`. -/
theorem majOfGt_patternFun_lower_bound_of_not_isApproxByDegree {n k d : ℕ} (hk : 1 ≤ k)
    {ε₀ : ℝ} {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    (C : MajOfGtGate (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)))
    (hC : ∀ x y, C.eval x y = patternFun n k f x y) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - ε₀) + 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) := by
  by_cases hε₀ : 0 ≤ ε₀
  · obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree hε₀ hnot
    exact majOfGt_patternFun_lower_bound hk hdual C hC
  · have hnn : 0 ≤ 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)) := by positivity
    nlinarith [not_le.mp hε₀, Nat.cast_nonneg (α := ℝ) C.topWeightL1]

/-! #### Bit encoding for `(m, 4)`-pattern matrices and `OMB ∘ PM` / `Tribes ∘ PM` -/

/-- Alice's bit length `4 * m` for an `(m, 4)`-pattern matrix. -/
@[expose] def pmAliceLen (m : ℕ) : ℕ := 4 * m

/-- Bob's bit length `3 * m` for an `(m, 4)`-pattern matrix (2 selector bits + 1 mask bit per
coordinate). -/
@[expose] def pmBobLen (m : ℕ) : ℕ := 3 * m

/-- Total bit length `7 * m` for an `(m, 4)`-pattern matrix. -/
@[expose] def pmTotalLen (m : ℕ) : ℕ := 7 * m

/-- Encode Alice's input `x : Fin m → Fin 4 → Bool` into `BitString (4 * m)`. -/
private def pmEncodeAlice (m : ℕ) (x : Fin m → Fin 4 → Bool) : BitString (pmAliceLen m) :=
  fun t => x ⟨t.val / 4, by have := t.isLt; unfold pmAliceLen at this; omega⟩
    ⟨t.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Decode `BitString (4 * m)` into Alice's input `Fin m → Fin 4 → Bool`. -/
@[expose] def pmDecodeAlice (m : ℕ) (u : BitString (pmAliceLen m)) : Fin m → Fin 4 → Bool :=
  fun i a => u ⟨4 * i.val + a.val, by unfold pmAliceLen; omega⟩

private theorem pmDecodeAlice_encode (m : ℕ) (x : Fin m → Fin 4 → Bool) :
    pmDecodeAlice m (pmEncodeAlice m x) = x := by
  funext i a
  simp only [pmDecodeAlice, pmEncodeAlice]
  have h1 : (4 * i.val + a.val) / 4 = i.val := by
    rw [Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt a.isLt, add_zero]
  have h2 : (4 * i.val + a.val) % 4 = a.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

/-- Encode Bob's input `(V, w) : (Fin m → Fin 4) × (Fin m → Bool)` into `BitString (3 * m)`. -/
private def pmEncodeBob (m : ℕ) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    BitString (pmBobLen m) :=
  fun t =>
    let i : Fin m := ⟨t.val / 3, by have := t.isLt; unfold pmBobLen at this; omega⟩
    if t.val % 3 = 0 then (y.1 i).val.testBit 0
    else if t.val % 3 = 1 then (y.1 i).val.testBit 1
    else y.2 i

/-- Decode `BitString (3 * m)` into Bob's input `(Fin m → Fin 4) × (Fin m → Bool)`. -/
@[expose] def pmDecodeBob (m : ℕ) (v : BitString (pmBobLen m)) :
    (Fin m → Fin 4) × (Fin m → Bool) :=
  (fun i => ⟨(v ⟨3 * i.val, by unfold pmBobLen; omega⟩).toNat +
      2 * (v ⟨3 * i.val + 1, by unfold pmBobLen; omega⟩).toNat, by
      have h0 := Bool.toNat_le (v ⟨3 * i.val, by unfold pmBobLen; omega⟩)
      have h1 := Bool.toNat_le (v ⟨3 * i.val + 1, by unfold pmBobLen; omega⟩)
      omega⟩,
   fun i => v ⟨3 * i.val + 2, by unfold pmBobLen; omega⟩)

private theorem pmDecodeBob_encode (m : ℕ) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    pmDecodeBob m (pmEncodeBob m y) = y := by
  rcases y with ⟨V, w⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · apply Fin.ext
    simp only [pmDecodeBob, pmEncodeBob]
    have h0div : (3 * i.val) / 3 = i.val := by omega
    have h0mod : (3 * i.val) % 3 = 0 := by omega
    have h1div : (3 * i.val + 1) / 3 = i.val := by omega
    have h1mod : (3 * i.val + 1) % 3 = 1 := by omega
    have h0eq : (⟨(3 * i.val) / 3, by omega⟩ : Fin m) = i := Fin.ext h0div
    have h1eq : (⟨(3 * i.val + 1) / 3, by omega⟩ : Fin m) = i := Fin.ext h1div
    simp only [h0mod, h1mod, ↓reduceIte, h0eq, h1eq]
    have hlt := (V i).isLt
    rcases V i with ⟨a, ha⟩
    dsimp only
    interval_cases a <;> decide
  · simp only [pmDecodeBob, pmEncodeBob]
    have h2div : (3 * i.val + 2) / 3 = i.val := by omega
    have h2mod : (3 * i.val + 2) % 3 = 2 := by omega
    have h2eq : (⟨(3 * i.val + 2) / 3, by omega⟩ : Fin m) = i := Fin.ext h2div
    simp only [h2mod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h2eq]

private theorem pmTotalLen_eq (m : ℕ) : pmTotalLen m = pmAliceLen m + pmBobLen m := by
  unfold pmTotalLen pmAliceLen pmBobLen
  omega

/-- Convert a `MajOfThrGate (pmTotalLen m)` into a `MajOfGtGate` on `(m, 4)`-pattern inputs. -/
private def majOfThrToPatternGt {m : ℕ} (C : MajOfThrGate (pmTotalLen m)) :
    MajOfGtGate (Fin m → Fin 4 → Bool) ((Fin m → Fin 4) × (Fin m → Bool)) where
  gateCount := C.gateCount
  topWeight := C.topWeight
  topThreshold := C.topThreshold
  leftScore j x :=
    ∑ a : Fin (pmAliceLen m),
      C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.castAdd (pmBobLen m) a)) *
        ((pmEncodeAlice m x a).toNat : ℝ)
  rightScore j y :=
    (∑ b : Fin (pmBobLen m),
      C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.natAdd (pmAliceLen m) b)) *
        ((pmEncodeBob m y b).toNat : ℝ)) - C.bottomThreshold j

private theorem eval_majOfThrToPatternGt {m : ℕ} (C : MajOfThrGate (pmTotalLen m))
    (x : Fin m → Fin 4 → Bool) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    (majOfThrToPatternGt C).eval x y =
      C.eval (fun i =>
        Fin.append (pmEncodeAlice m x) (pmEncodeBob m y) (Fin.cast (pmTotalLen_eq m) i)) := by
  unfold MajOfGtGate.eval MajOfThrGate.eval majOfThrToPatternGt
  dsimp only
  congr 1
  funext j
  rw [ltfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  rw [← (finCongr (pmTotalLen_eq m).symm).sum_comp, Fin.sum_univ_add]
  have hL :
      (∑ a : Fin (pmAliceLen m),
        C.bottomWeight j (finCongr (pmTotalLen_eq m).symm (Fin.castAdd (pmBobLen m) a)) *
          ((Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
            (Fin.cast (pmTotalLen_eq m)
              (finCongr (pmTotalLen_eq m).symm (Fin.castAdd (pmBobLen m) a)))).toNat : ℝ)) =
      ∑ a : Fin (pmAliceLen m),
        C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.castAdd (pmBobLen m) a)) *
          ((pmEncodeAlice m x a).toNat : ℝ) :=
    sum_congr rfl fun a _ => by
      have hcast : Fin.cast (pmTotalLen_eq m)
          (finCongr (pmTotalLen_eq m).symm (Fin.castAdd (pmBobLen m) a)) =
          Fin.castAdd (pmBobLen m) a := Fin.ext rfl
      rw [hcast, Fin.append_left]
      rfl
  have hR :
      (∑ b : Fin (pmBobLen m),
        C.bottomWeight j (finCongr (pmTotalLen_eq m).symm (Fin.natAdd (pmAliceLen m) b)) *
          ((Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
            (Fin.cast (pmTotalLen_eq m)
              (finCongr (pmTotalLen_eq m).symm (Fin.natAdd (pmAliceLen m) b)))).toNat : ℝ)) =
      ∑ b : Fin (pmBobLen m),
        C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.natAdd (pmAliceLen m) b)) *
          ((pmEncodeBob m y b).toNat : ℝ) :=
    sum_congr rfl fun b _ => by
      have hcast : Fin.cast (pmTotalLen_eq m)
          (finCongr (pmTotalLen_eq m).symm (Fin.natAdd (pmAliceLen m) b)) =
          Fin.natAdd (pmAliceLen m) b := Fin.ext rfl
      rw [hcast, Fin.append_right]
      rfl
  rw [hL, hR]
  constructor <;> intro h <;> linarith

/-- Explicit `OMB` parameter length `26 * r ^ 3` balancing degree `r` and error `2 ^ (-(r - 2))`. -/
@[expose] def ombParamLen (r : ℕ) : ℕ := 26 * r ^ 3

/-- The explicit `(26 * r ^ 3, 4)`-pattern matrix of `ODD-MAX-BIT` separating `MAJ ∘ THR_∞` from
`THR_∞ ∘ MAJ` and `PP^{cc}` from `UPP^{cc}` [BuhrmanVereshchaginDeWolf2007],
[Sherstov2011PatternMatrix]. -/
@[expose] def ombPatternMatrix (r : ℕ) :
    (Fin (ombParamLen r) → Fin 4 → Bool) →
      ((Fin (ombParamLen r) → Fin 4) × (Fin (ombParamLen r) → Bool)) → Bool :=
  patternFun (ombParamLen r) 4 (omb (ombParamLen r))

/-- Evaluation of `patternFun m 4 f` on a flat `BitString (pmTotalLen m)`. -/
@[expose] def pmFlatEval (m : ℕ) (f : (Fin m → Bool) → Bool)
    (z : BitString (pmTotalLen m)) : Bool :=
  patternFun m 4 f
    (pmDecodeAlice m fun a => z ⟨a.val,
        by have := a.isLt; unfold pmAliceLen pmTotalLen at *; omega⟩)
    (pmDecodeBob m fun b => z ⟨pmAliceLen m + b.val, by
      have := b.isLt; unfold pmAliceLen pmBobLen pmTotalLen at *; omega⟩)

private theorem sqrt_four_pow_succ (d : ℕ) :
    √(((4 : ℕ) : ℝ) ^ (d + 1)) = (2 : ℝ) ^ (d + 1) := by
  rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (d + 1),
    pow_mul, Real.sqrt_sq (by positivity)]

private theorem omb_not_isApproxByDegree_pow {r k : ℕ} (hr : 2 ≤ r) (hk : k + 1 < r) :
    ¬ IsApproxByDegree r (1 - 1 / (2 : ℝ) ^ k) (omb (ombParamLen r)) := by
  have hdiv_ge : r ≤ ombParamLen r / (24 * r ^ 2 + 2) := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 24 * r ^ 2 + 2), ombParamLen]
    have hr2 : 2 ≤ 2 * r ^ 2 := by nlinarith
    nlinarith
  refine not_isApproxByDegree_omb (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ k) ?_
  have h2div : 2 / (1 / (2 : ℝ) ^ k) = (2 : ℝ) ^ (k + 1) := by
    rw [one_div, div_inv_eq_mul, mul_comm, ← pow_succ]
  rw [h2div]
  exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num) hk)
    (pow_le_pow_right₀ (by norm_num) hdiv_ge)

private theorem one_sub_inv_two_pow_pos {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ k := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast ((by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk)
  have hdiv : 1 / (2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- Lifting a one-sided approximate-degree lower bound `¬ IsApproxByDegree d ε₀ f` on `f` through
the flat `(m, 4)`-pattern matrix `pmFlatEval m f` gives a top-weight lower bound on any
`MajOfThrGate (pmTotalLen m)` computing `pmFlatEval m f`. -/
theorem majOfThr_patternFlat_lower_bound {m d : ℕ} {ε₀ : ℝ}
    {f : (Fin m → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    (C : MajOfThrGate (pmTotalLen m))
    (hC : ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m f z) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - ε₀) + 2 * ((m * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (d + 1)) := by
  have hgt_eval (x : Fin m → Fin 4 → Bool) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
      (majOfThrToPatternGt C).eval x y = patternFun m 4 f x y := by
    rw [eval_majOfThrToPatternGt, hC]
    simp only [pmFlatEval]
    congr 1
    · have hA : (fun a : Fin (pmAliceLen m) =>
          Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
            (Fin.cast (pmTotalLen_eq m) ⟨a.val, by
              have := a.isLt
              unfold pmAliceLen pmTotalLen at *
              omega⟩)) =
          pmEncodeAlice m x := funext fun a => by
        have hcast : Fin.cast (pmTotalLen_eq m)
            (⟨a.val, by
              have := a.isLt
              unfold pmAliceLen pmTotalLen at *
              omega⟩ : Fin (pmTotalLen m)) =
            Fin.castAdd (pmBobLen m) a := Fin.ext rfl
        rw [hcast, Fin.append_left]
      rw [hA, pmDecodeAlice_encode]
    · have hB : (fun b : Fin (pmBobLen m) =>
          Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
            (Fin.cast (pmTotalLen_eq m) ⟨pmAliceLen m + b.val, by
              have := b.isLt
              unfold pmAliceLen pmBobLen pmTotalLen at *
              omega⟩)) =
          pmEncodeBob m y := funext fun b => by
        have hcast : Fin.cast (pmTotalLen_eq m)
            (⟨pmAliceLen m + b.val, by
              have := b.isLt
              unfold pmAliceLen pmBobLen pmTotalLen at *
              omega⟩ :
              Fin (pmTotalLen m)) = Fin.natAdd (pmAliceLen m) b := Fin.ext rfl
        rw [hcast, Fin.append_right]
      rw [hB, pmDecodeBob_encode]
  have hlb := majOfGt_patternFun_lower_bound_of_not_isApproxByDegree (k := 4) (by omega)
    hnot (majOfThrToPatternGt C) hgt_eval
  rwa [sqrt_four_pow_succ] at hlb

/-- **Exponential `2^{Ω(n^{1/3})}` `MAJ ∘ THR_∞` lower bound on `OMB ∘ PM`**
[BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]: for every `r : ℕ`, any `MajOfThrGate`
computing `pmFlatEval (ombParamLen r) (omb (ombParamLen r))` on `182 * r ^ 3` bits satisfies
`2 ^ r ≤ (C.topWeightL1 + 1) * (104 * r ^ 3 + 5)`. -/
theorem two_pow_le_majOfThr_ombPattern {r : ℕ}
    (C : MajOfThrGate (pmTotalLen (ombParamLen r)))
    (hC : ∀ z : BitString (pmTotalLen (ombParamLen r)),
      C.eval z = pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z) :
    (2 : ℝ) ^ r ≤ ((C.topWeightL1 : ℝ) + 1) * (104 * (r : ℝ) ^ 3 + 5) := by
  by_cases hr : 3 ≤ r
  · have hlb := majOfThr_patternFlat_lower_bound
      (omb_not_isApproxByDegree_pow (by omega) (by omega : r - 2 + 1 < r)) C hC
    have hpow : (2 : ℝ) ^ r = 4 * (2 : ℝ) ^ (r - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (r - 2) = r by omega]
    have hsimp : 1 - (1 - 1 / (2 : ℝ) ^ (r - 2)) +
        2 * ((ombParamLen r * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (r + 1) =
        (104 * (r : ℝ) ^ 3 + 5) / (2 : ℝ) ^ r := by
      simp only [ombParamLen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ', hpow]
      have hpos : (2 : ℝ) ^ (r - 2) ≠ 0 := by positivity
      field_simp
      ring
    rwa [hsimp, ← mul_div_assoc, one_le_div (by positivity)] at hlb
  · have h2le : (2 : ℝ) ^ r ≤ 4 := by
      have : r ≤ 2 := by omega
      exact (pow_le_pow_right₀ (by norm_num) this).trans (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) C.topWeightL1, pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]

/-- Named wire index `(coord, sel, mask)` for the `8 * m` pattern-matrix product terms. -/
private structure PatternWireIdx (m : ℕ) where
  coord : Fin m
  sel : Fin 4
  mask : Bool

private def pmWireEquiv (m : ℕ) : Fin (8 * m) ≃ PatternWireIdx m :=
  ((finCongr (show 8 * m = m * (4 * 2) by omega)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv))))).trans
    ⟨fun ⟨i, a, b⟩ => ⟨i, a, b⟩, fun w => (w.coord, w.sel, w.mask), fun _ => rfl, fun _ => rfl⟩

private theorem ombPattern_eq_ltfEval (m : ℕ) (x : Fin m → Fin 4 → Bool)
    (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    patternFun m 4 (omb m) x y =
      ltfEval (fun idx : Fin (8 * m) =>
        (-1 : ℝ) ^ (pmWireEquiv m idx).coord.val * (2 : ℝ) ^ (pmWireEquiv m idx).coord.val) 1
        (fun idx => decide (x (pmWireEquiv m idx).coord (pmWireEquiv m idx).sel =
          !(pmWireEquiv m idx).mask ∧
          y.1 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).sel ∧
          y.2 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).mask)) := by
  let e3 : Fin (8 * m) ≃ Fin m × Fin 4 × Bool :=
    (pmWireEquiv m).trans
      ⟨fun w => (w.coord, w.sel, w.mask), fun ⟨i, a, b⟩ => ⟨i, a, b⟩, fun _ => rfl, fun _ => rfl⟩
  rw [patternFun, omb, ← ltfEval_intCast, ltfEval, ltfEval, Int.cast_one]
  congr 2
  let f3 : Fin m × Fin 4 × Bool → ℝ := fun ⟨i, a, b⟩ =>
    ((-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val) *
      ((decide (x i a = !b ∧ y.1 i = a ∧ y.2 i = b)).toNat : ℝ)
  rw [show (∑ idx : Fin (8 * m),
      ((-1 : ℝ) ^ (pmWireEquiv m idx).coord.val * (2 : ℝ) ^ (pmWireEquiv m idx).coord.val) *
        ((decide (x (pmWireEquiv m idx).coord (pmWireEquiv m idx).sel =
          !(pmWireEquiv m idx).mask ∧
          y.1 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).sel ∧
          y.2 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).mask)).toNat : ℝ)) =
      ∑ idx : Fin (8 * m), f3 (e3 idx) from rfl,
    e3.sum_comp f3, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [f3]
  rw [← Finset.mul_sum, show (((-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val : ℤ) : ℝ) =
    (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val by push_cast; rfl]
  congr 1
  rw [Finset.sum_eq_single (y.1 i, y.2 i)]
  · simp only [and_true, patternProj]
    cases x i (y.1 i) <;> cases y.2 i <;> norm_num
  · rintro ⟨a, b⟩ _ hne
    have hf : ¬ (x i a = !b ∧ y.1 i = a ∧ y.2 i = b) := by
      rintro ⟨-, ha, hb⟩; exact hne (Prod.ext ha.symm hb.symm)
    simp only [hf, decide_false, Bool.toNat_false, Nat.cast_zero]
  · intro h; exact (h (mem_univ _)).elim

/-- **Linear-size `THR_∞ ∘ MAJ_4` upper bound on `OMB ∘ PM`**: for every `m`,
`pmFlatEval m (omb m)` is computed identically by an `8 * m`-gate `ThrOfPolyThrGate (pmTotalLen m)`
with `maxBottomWeightL1 ≤ 4`. -/
theorem exists_thrOfPolyThrGate_ombPattern (m : ℕ) :
    ∃ C : ThrOfPolyThrGate (pmTotalLen m),
      C.gateCount = 8 * m ∧
      C.maxBottomWeightL1 ≤ 4 ∧
      ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m (omb m) z := by
  let e := pmWireEquiv m
  let posA (i : Fin m) (a : Fin 4) : Fin (pmTotalLen m) :=
    ⟨4 * i.val + a.val, by
      unfold pmTotalLen
      omega⟩
  let posV0 (i : Fin m) : Fin (pmTotalLen m) :=
    ⟨pmAliceLen m + 3 * i.val, by
      unfold pmAliceLen pmTotalLen
      omega⟩
  let posV1 (i : Fin m) : Fin (pmTotalLen m) :=
    ⟨pmAliceLen m + (3 * i.val + 1), by
      unfold pmAliceLen pmTotalLen
      omega⟩
  let posW (i : Fin m) : Fin (pmTotalLen m) :=
    ⟨pmAliceLen m + (3 * i.val + 2), by
      unfold pmAliceLen pmTotalLen
      omega⟩
  let litSign (b : Bool) : ℤ := if b then 1 else -1
  let bw (i : Fin m) (a : Fin 4) (b : Bool) (t : Fin (pmTotalLen m)) : ℤ :=
    if t = posA i a then litSign (!b)
    else if t = posV0 i then litSign (a.val.testBit 0)
    else if t = posV1 i then litSign (a.val.testBit 1)
    else if t = posW i then litSign b
    else 0
  let bθ (a : Fin 4) (b : Bool) : ℤ :=
    ((!b).toNat : ℤ) + ((a.val.testBit 0).toNat : ℤ) + ((a.val.testBit 1).toNat : ℤ) + (b.toNat : ℤ)
  have hord (i : Fin m) (a : Fin 4) :
      posA i a < posV0 i ∧ posV0 i < posV1 i ∧ posV1 i < posW i := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [Fin.lt_def]
        dsimp only [posA, posV0, posV1, posW, pmAliceLen]
        omega
  have hbw_out (i : Fin m) (a : Fin 4) (b : Bool) (t : Fin (pmTotalLen m))
      (ht : t ∉ ({posA i a, posV0 i, posV1 i, posW i} : Finset (Fin (pmTotalLen m)))) :
      bw i a b t = 0 := by
    simp only [mem_insert, mem_singleton, not_or] at ht
    rcases ht with ⟨h1, h2, h3, h4⟩
    simp only [bw, h1, h2, h3, h4, ↓reduceIte]
  have hsum_bw (i : Fin m) (a : Fin 4) (b : Bool) (z : BitString (pmTotalLen m)) :
      (∑ t : Fin (pmTotalLen m), bw i a b t * ((z t).toNat : ℤ)) =
        litSign (!b) * ((z (posA i a)).toNat : ℤ) +
        litSign (a.val.testBit 0) * ((z (posV0 i)).toNat : ℤ) +
        litSign (a.val.testBit 1) * ((z (posV1 i)).toNat : ℤ) +
        litSign b * ((z (posW i)).toNat : ℤ) := by
    have ⟨h01, h12, h23⟩ := hord i a
    have h02 := h01.trans h12
    have h03 := h02.trans h23
    have h13 := h12.trans h23
    let S4 : Finset (Fin (pmTotalLen m)) := {posA i a, posV0 i, posV1 i, posW i}
    rw [← Finset.sum_subset (subset_univ S4) (fun t _ ht => by rw [hbw_out i a b t ht, zero_mul]),
      Finset.sum_insert (by simp [h01.ne, h02.ne, h03.ne]),
      Finset.sum_insert (by simp [h12.ne, h13.ne]),
      Finset.sum_insert (by simp [h23.ne]), Finset.sum_singleton]
    simp only [bw, ↓reduceIte, h01.ne', h02.ne', h03.ne', h12.ne', h13.ne', h23.ne']
    ring
  have hL1_bw (i : Fin m) (a : Fin 4) (b : Bool) :
      (∑ t : Fin (pmTotalLen m), (bw i a b t).natAbs) ≤ 4 := by
    let S4 : Finset (Fin (pmTotalLen m)) := {posA i a, posV0 i, posV1 i, posW i}
    rw [← Finset.sum_subset (subset_univ S4)
      (fun t _ ht => by rw [hbw_out i a b t ht, Int.natAbs_zero])]
    have hcard : S4.card ≤ 4 := by
      dsimp only [S4]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])) 1)) 1)
    exact (sum_le_sum fun t _ => by
      dsimp only [bw, litSign]
      split_ifs <;> decide).trans <|
      (by simp only [sum_const, smul_eq_mul, mul_one] : ∑ _t ∈ S4, 1 = S4.card).trans_le hcard
  have hterm_eval (i : Fin m) (a : Fin 4) (b : Bool) (z : BitString (pmTotalLen m)) :
      intLtfEval (bw i a b) (bθ a b) z =
        decide (z (posA i a) = !b ∧ z (posV0 i) = a.val.testBit 0 ∧
          z (posV1 i) = a.val.testBit 1 ∧ z (posW i) = b) := by
    rw [intLtfEval, hsum_bw, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    dsimp only [bθ, litSign]
    cases z (posA i a) <;> cases z (posV0 i) <;> cases z (posV1 i) <;>
      cases z (posW i) <;> cases b <;> cases a.val.testBit 0 <;> cases a.val.testBit 1 <;>
      decide
  let C : ThrOfPolyThrGate (pmTotalLen m) := {
    gateCount := 8 * m
    topWeight := fun idx => (-1 : ℝ) ^ (e idx).coord.val * (2 : ℝ) ^ (e idx).coord.val
    topThreshold := 1
    bottomWeight := fun idx => bw (e idx).coord (e idx).sel (e idx).mask
    bottomThreshold := fun idx => bθ (e idx).sel (e idx).mask
  }
  refine ⟨C, rfl, Finset.sup_le fun idx _ => hL1_bw _ _ _, fun z => ?_⟩
  rw [pmFlatEval, ombPattern_eq_ltfEval, ThrOfPolyThrGate.eval]
  dsimp only [C, e]
  congr 1
  funext idx
  rw [hterm_eval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  dsimp only [pmDecodeAlice, pmDecodeBob, posA, posV0, posV1, posW]
  have hsel (b0 b1 : Bool) (a' : Fin 4) :
      (b0 = a'.val.testBit 0 ∧ b1 = a'.val.testBit 1) ↔
        (⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ : Fin 4) = a' := by
    cases b0 <;> cases b1 <;> fin_cases a' <;> decide
  exact and_congr_right fun _ => by rw [← and_assoc, hsel]

/-- Padded `OMB ∘ PM` slice on every input length `n` (active at `n = pmTotalLen (ombParamLen r)`
when `r ≥ 2`, else `false`). -/
@[expose] noncomputable def ombPatternSlice (n : ℕ) (z : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ r : ℕ, 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n then
    pmFlatEval (ombParamLen (Nat.find h)) (omb (ombParamLen (Nat.find h)))
      (fun i => z (Fin.cast (Nat.find_spec h).2 i))
  else false

/-- The padded `OMB ∘ PM` language on `List Bool`. -/
@[expose] noncomputable def ombPatternLang : Language Bool :=
  Language.ofSlices ombPatternSlice

private theorem ombParamLen_inj {r₁ r₂ : ℕ}
    (h : pmTotalLen (ombParamLen r₁) = pmTotalLen (ombParamLen r₂)) : r₁ = r₂ := by
  unfold pmTotalLen ombParamLen at h
  have hcube : r₁ ^ 3 = r₂ ^ 3 := by omega
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · exact absurd hcube (Nat.pow_lt_pow_left hlt (by decide)).ne
  · exact heq
  · exact absurd hcube (Nat.pow_lt_pow_left hgt (by decide)).ne'

private theorem mem_ofSlices_ofFn {s : ∀ n, BitString n → Bool} {n : ℕ} (x : BitString n) :
    List.ofFn x ∈ (Language.ofSlices s : Language Bool) ↔ s n x = true := by
  rw [← Language.slice_ofSlices s n]
  simp [Language.slice]

private theorem ombPatternSlice_at {r : ℕ} (hr : 2 ≤ r)
    (z : BitString (pmTotalLen (ombParamLen r))) :
    ombPatternSlice (pmTotalLen (ombParamLen r)) z =
      pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z := by
  classical
  have hex : ∃ r' : ℕ, 2 ≤ r' ∧ pmTotalLen (ombParamLen r') = pmTotalLen (ombParamLen r) :=
    ⟨r, hr, rfl⟩
  simp only [ombPatternSlice, hex, ↓reduceDIte]
  have heq : Nat.find hex = r := ombParamLen_inj (Nat.find_spec hex).2
  generalize_proofs hspec
  revert hspec
  rw [heq]
  intro hspec
  rfl

/-- **`ombPatternLang ∈ ThrOfPolyThrClass`**: computed by linear-size `THR_∞ ∘ MAJ_4` circuits. -/
theorem ombPatternLang_mem_thrOfPolyThrClass :
    (ombPatternLang : Set (List Bool)) ∈ ThrOfPolyThrClass := by
  classical
  refine ⟨fun n => 2 * n + 4, by fun_prop, fun n => ?_⟩
  by_cases h : ∃ r : ℕ, 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n
  · set r := Nat.find h
    have hspec : 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n := Nat.find_spec h
    obtain ⟨C, hcnt, hbot, heval⟩ := exists_thrOfPolyThrGate_ombPattern (ombParamLen r)
    let C' : ThrOfPolyThrGate n := {
      gateCount := C.gateCount
      topWeight := C.topWeight
      topThreshold := C.topThreshold
      bottomWeight := fun j a => C.bottomWeight j (Fin.cast hspec.2.symm a)
      bottomThreshold := C.bottomThreshold
    }
    refine ⟨C', ?_, ?_, fun x => ?_⟩
    · have hlen : 7 * ombParamLen r = n := hspec.2
      dsimp only [C']
      omega
    · have hbot_eq : C'.maxBottomWeightL1 = C.maxBottomWeightL1 := by
        unfold ThrOfPolyThrGate.maxBottomWeightL1
        refine Finset.sup_congr rfl fun j _ => ?_
        exact (finCongr hspec.2.symm).sum_comp (fun a => (C.bottomWeight j a).natAbs)
      rw [hbot_eq]
      exact hbot.trans (Nat.le_add_left 4 (2 * n))
    · change List.ofFn x ∈ (Language.ofSlices ombPatternSlice : Language Bool) ↔ _
      rw [mem_ofSlices_ofFn]
      simp only [ombPatternSlice, h, ↓reduceDIte]
      have hce : C'.eval x = C.eval (fun i => x (Fin.cast hspec.2 i)) := by
        simp only [ThrOfPolyThrGate.eval, C']
        congr 1; funext j
        simp only [intLtfEval]
        have hsum : (∑ i : Fin n, C.bottomWeight j (Fin.cast hspec.2.symm i) * ((x i).toNat : ℤ)) =
            ∑ i : Fin (pmTotalLen (ombParamLen r)),
              C.bottomWeight j i * ((x (Fin.cast hspec.2 i)).toNat : ℤ) := by
          rw [← (finCongr hspec.2).sum_comp]
          refine sum_congr rfl fun i _ => ?_
          rw [show (finCongr hspec.2) i = Fin.cast hspec.2 i from rfl,
            show Fin.cast hspec.2.symm (Fin.cast hspec.2 i) = i from Fin.ext rfl]
        rw [hsum]
      rw [hce, heval]
  · let C0 : ThrOfPolyThrGate n := {
      gateCount := 0
      topWeight := Fin.elim0
      topThreshold := 1
      bottomWeight := Fin.elim0
      bottomThreshold := Fin.elim0
    }
    refine ⟨C0, Nat.zero_le _, by simp [C0, ThrOfPolyThrGate.maxBottomWeightL1], fun x => ?_⟩
    change List.ofFn x ∈ (Language.ofSlices ombPatternSlice : Language Bool) ↔ _
    rw [mem_ofSlices_ofFn]
    simp only [ombPatternSlice, h, ↓reduceDIte, ThrOfPolyThrGate.eval, C0, ltfEval,
      univ_eq_empty, sum_empty]
    norm_num

/-- **`ombPatternLang ∉ MajOfThrClass`** [BuhrmanVereshchaginDeWolf2007],
[Sherstov2011PatternMatrix]. -/
theorem ombPatternLang_notMem_majOfThrClass :
    (ombPatternLang : Set (List Bool)) ∉ MajOfThrClass := by
  rintro ⟨s, hs, hL⟩
  have hlen_poly : PolynomiallyBounded (fun r : ℕ => pmTotalLen (ombParamLen r)) := by
    unfold pmTotalLen ombParamLen; fun_prop
  have hs_comp : PolynomiallyBounded (fun r : ℕ => s (pmTotalLen (ombParamLen r))) :=
    hs.comp hlen_poly
  have hpoly : PolynomiallyBounded
      (fun r : ℕ => (s (pmTotalLen (ombParamLen r)) + 1) * (104 * r ^ 3 + 5)) := by
    have h1 : PolynomiallyBounded (fun r : ℕ => s (pmTotalLen (ombParamLen r)) + 1) := by fun_prop
    have h2 : PolynomiallyBounded (fun r : ℕ => 104 * r ^ 3 + 5) := by fun_prop
    exact h1.mul h2
  obtain ⟨r, hlt, hr⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 3)).exists
  obtain ⟨C, hW, heval⟩ := hL (pmTotalLen (ombParamLen r))
  have hcomp : ∀ z : BitString (pmTotalLen (ombParamLen r)),
      C.eval z = pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z := by
    intro z
    rw [Bool.eq_iff_iff, ← heval z]
    change List.ofFn z ∈ (Language.ofSlices ombPatternSlice : Language Bool) ↔ _
    rw [mem_ofSlices_ofFn, ombPatternSlice_at (by omega) z]
  have hlb := two_pow_le_majOfThr_ombPattern C hcomp
  have hub : ((C.topWeightL1 : ℝ) + 1) * (104 * (r : ℝ) ^ 3 + 5) < (2 : ℝ) ^ r := by
    have hnat : (C.topWeightL1 + 1) * (104 * r ^ 3 + 5) < 2 ^ r :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hW 1)) hlt
    exact_mod_cast hnat
  linarith

/-- **Strict inclusion `MajOfThrClass ⊂ ThrOfPolyThrClass`** (`MAJ ∘ THR_∞ ⊊ THR_∞ ∘ MAJ`)
[Beigel1994], [BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem majOfThrClass_ssubset_thrOfPolyThrClass : MajOfThrClass ⊂ ThrOfPolyThrClass :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨by rw [majOfThrClass_eq_majOfMajClass]; exact majOfMajClass_subset_thrOfPolyThrClass,
     fun h => ombPatternLang_notMem_majOfThrClass (h ▸ ombPatternLang_mem_thrOfPolyThrClass)⟩

/-! #### Sherstov (STOC 2008 / SICOMP 2011): `2^{Ω(n^{1/3})}` bound on `tribes ∘ PM` -/

/-- **Sherstov's `2^{Ω(n^{1/3})}` `MAJ ∘ THR_∞` lower bound on `tribes ∘ PM`**
[Sherstov2011PatternMatrix] (sharpening [Sherstov2007]): for every `m : ℕ`, any `MajOfThrGate`
computing `pmFlatEval (m * (4 * m ^ 2)) (tribes (4 * m ^ 2) m)` on `28 * m ^ 3` bits satisfies
`2 ^ (m - 1) ≤ (C.topWeightL1 + 1) * (16 * m ^ 3 + 2)`. -/
theorem two_pow_le_majOfThr_tribesPattern {m : ℕ}
    (C : MajOfThrGate (pmTotalLen (m * (4 * m ^ 2))))
    (hC : ∀ z : BitString (pmTotalLen (m * (4 * m ^ 2))),
      C.eval z = pmFlatEval (m * (4 * m ^ 2)) (tribes (4 * m ^ 2) m) z) :
    (2 : ℝ) ^ (m - 1) ≤ ((C.topWeightL1 : ℝ) + 1) * (16 * (m : ℝ) ^ 3 + 2) := by
  by_cases hm : 2 ≤ m
  · have hnot : ¬ IsApproxByDegree (m - 1) (1 - 1 / (2 : ℝ) ^ (m - 1)) (tribes (4 * m ^ 2) m) :=
      not_isApproxByDegree_of_not_isPTF
        (by linarith [(by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (m - 1))])
        (not_isPTF_minskyPapert_of_lt (by omega))
    have hlb := majOfThr_patternFlat_lower_bound hnot C hC
    have hpow : (2 : ℝ) ^ (m - 1 + 1) = 2 * (2 : ℝ) ^ (m - 1) := by rw [pow_succ']
    have hsimp : 1 - (1 - 1 / (2 : ℝ) ^ (m - 1)) +
        2 * (((m * (4 * m ^ 2) : ℕ) * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m - 1 + 1) =
        (16 * (m : ℝ) ^ 3 + 2) / (2 : ℝ) ^ (m - 1) := by
      rw [hpow]
      push_cast
      have hpos : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
      field_simp
      ring
    rwa [hsimp, ← mul_div_assoc, one_le_div (by positivity)] at hlb
  · have hm0 : m - 1 = 0 := by omega
    rw [hm0, pow_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) C.topWeightL1, pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]

end Cslib.Circuits.Boolean.WeightedThreshold

/-! ### 4. Weakly-Unbounded-Error Communication (`PP^{cc}`) and `PP^{cc} ⊂ UPP^{cc}` -/

namespace Cslib.Communication

open Finset BitString Probability Cslib.Circuits.Boolean.WeightedThreshold

/-- **Weakly-unbounded-error (`PP`) communication complexity** [BabaiFranklSimon1986],
[BuhrmanVereshchaginDeWolf2007]: the minimum of `c + t` over all `c, t : ℕ` for which a
public-coin randomized protocol of depth at most `c` computes `f` with worst-case error at most
`1 / 2 - 2 ^ (-t)`. -/
@[expose] noncomputable def PublicCoin.ppComplexityFun {X Y : Type*} (f : X → Y → Bool) : ℕ∞ :=
  ⨅ (c : ℕ) (t : ℕ) (_ : PublicCoin.ecomplexityFun (1 / 2 - 1 / (2 : ℝ) ^ t) f ≤ c),
    ((c + t : ℕ) : ℕ∞)

theorem PublicCoin.le_ppComplexityFun_iff {X Y : Type*} {f : X → Y → Bool} {k : ℕ∞} :
    k ≤ PublicCoin.ppComplexityFun f ↔
      ∀ c t : ℕ, PublicCoin.ecomplexityFun (1 / 2 - 1 / (2 : ℝ) ^ t) f ≤ c → k ≤ c + t := by
  simp only [PublicCoin.ppComplexityFun, le_iInf_iff, Nat.cast_add]

theorem PublicCoin.ppComplexityFun_le_iff {X Y : Type*} {f : X → Y → Bool} {k : ℕ} :
    PublicCoin.ppComplexityFun f ≤ k ↔
      ∃ c t : ℕ, PublicCoin.ecomplexityFun (1 / 2 - 1 / (2 : ℝ) ^ t) f ≤ c ∧ c + t ≤ k := by
  classical
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ PublicCoin.ppComplexityFun f := by
      rw [PublicCoin.le_ppComplexityFun_iff]
      intro c t hct
      exact_mod_cast hnot c t hct
    have hlt : k + 1 ≤ k := by exact_mod_cast hge.trans h
    omega
  · rintro ⟨c, t, hct, hle⟩
    exact (iInf_le_of_le c (iInf_le_of_le t (iInf_le _ hct))).trans (Nat.cast_le.mpr hle)

theorem PublicCoin.ppComplexityFun_comap_le {X Y X' Y' : Type*} (f : X → Y → Bool)
    (a : X' → X) (b : Y' → Y) :
    PublicCoin.ppComplexityFun (fun x y => f (a x) (b y)) ≤ PublicCoin.ppComplexityFun f := by
  rw [PublicCoin.le_ppComplexityFun_iff]
  intro c t hct
  have hle := (PublicCoin.ecomplexityFun_comap_le (ε := 1 / 2 - 1 / (2 : ℝ) ^ t) f a b).trans hct
  exact iInf_le_of_le c (iInf_le_of_le t (iInf_le _ hle))

/-- The communication complexity class `PP^{cc}` of families of two-party Boolean functions with
polylogarithmic weakly-unbounded-error communication complexity [BabaiFranklSimon1986]. -/
@[expose] def PPCC : Set (∀ n, BitString n → BitString n → Bool) :=
  {F | ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ n, PublicCoin.ppComplexityFun (F n) ≤ (p (Nat.clog 2 n + 1) : ℕ∞)}

/-- **`PP^{cc} ⊆ UPP^{cc}`**: by Newman's theorem (`PrivateCoin.ecomplexity_le_add_clog`), any
public-coin protocol of depth `c` with error `1 / 2 - 2 ^ (-t)` on `n`-bit inputs converts to a
private-coin protocol of depth `c + O(log n + t)` with error `1 / 2 - 2 ^ (-(t + 1)) < 1 / 2`. -/
theorem PPCC_subset_UPPCC : PPCC ⊆ UPPCC := by
  rintro F ⟨p, hp, hF⟩
  refine ⟨fun l => 3 * p l + l + 4, by fun_prop, fun n => ?_⟩
  obtain ⟨c, t, hct, hle⟩ := PublicCoin.ppComplexityFun_le_iff.mp (hF n)
  have hcard : Nat.card (BitString n) ≤ 2 ^ n := by
    rw [Nat.card_eq_fintype_card, BitString.card]
  have hnewman := PrivateCoin.ecomplexity_le_add_clog
    (R := fun x y z => F n x y = z) (A := Set.univ) (B := Set.univ)
    (n := n) hcard hcard (ε := 1 / 2 - 1 / (2 : ℝ) ^ t)
    (δ := 1 / (2 : ℝ) ^ (t + 1)) (by positivity)
  have hsum_err : 1 / 2 - 1 / (2 : ℝ) ^ t + 1 / (2 : ℝ) ^ (t + 1) < 1 / 2 := by
    rw [pow_succ']
    have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h1 : 1 / (2 * (2 : ℝ) ^ t) < 1 / (2 : ℝ) ^ t := by
      rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
    linarith
  have hupp := PrivateCoin.uppComplexity_le_ecomplexity
    (R := fun x y z => F n x y = z) (A := Set.univ) (B := Set.univ) hsum_err
  have hceil_le : ⌈(n : ℝ) / (1 / (2 : ℝ) ^ (t + 1)) ^ 2⌉₊ ≤ n * 4 ^ (t + 1) := by
    refine Nat.ceil_le.mpr ?_
    have h4 : ((2 : ℝ) ^ (t + 1)) ^ 2 = (4 : ℝ) ^ (t + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [one_div, inv_pow, div_inv_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h4]
  have hclog_le : Nat.clog 2 ⌈(n : ℝ) / (1 / (2 : ℝ) ^ (t + 1)) ^ 2⌉₊ ≤
      Nat.clog 2 n + 2 * t + 2 := by
    refine (Nat.clog_mono_right 2 hceil_le).trans (Nat.clog_le_of_le_pow ?_)
    have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
    calc n * 4 ^ (t + 1) ≤ 2 ^ Nat.clog 2 n * (2 ^ 2) ^ (t + 1) :=
          Nat.mul_le_mul_right _ hn
      _ = 2 ^ (Nat.clog 2 n + 2 * t + 2) := by
          rw [← pow_mul, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hstep1 : PrivateCoin.uppComplexityFun (F n) ≤
      (c : ℕ∞) + (Nat.clog 2 ⌈(n : ℝ) / (1 / (2 : ℝ) ^ (t + 1)) ^ 2⌉₊ : ℕ∞) :=
    hupp.trans (hnewman.trans (add_le_add_left hct _))
  refine hstep1.trans ?_
  exact_mod_cast (by omega : c + Nat.clog 2 ⌈(n : ℝ) / (1 / (2 : ℝ) ^ (t + 1)) ^ 2⌉₊ ≤
    3 * p (Nat.clog 2 n + 1) + (Nat.clog 2 n + 1) + 4)

private theorem le_ppComplexityFun_patternFun_of_not_isApproxByDegree {m d b : ℕ}
    (hb : b ≤ d + 1) {f : (Fin m → Bool) → Bool}
    (hnot : ∀ t < b, ¬ IsApproxByDegree d (1 - 1 / (2 : ℝ) ^ (t + 1)) f) :
    (b : ℕ∞) ≤ PublicCoin.ppComplexityFun (patternFun m 4 f) := by
  rw [PublicCoin.le_ppComplexityFun_iff]
  intro c t hct
  by_contra hlt
  have hnat_lt : c + t < b := by
    have hcast : ¬ (b : ℕ∞) ≤ ((c + t : ℕ) : ℕ∞) := by simpa only [Nat.cast_add] using hlt
    exact Nat.lt_of_not_le fun h => hcast (Nat.cast_le.mpr h)
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hct
  have hε₀_nn : (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (t + 1) :=
    (one_sub_inv_two_pow_pos (k := t + 1) (by omega)).le
  have hlb := PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree (k := 4)
    (by omega) hε₀_nn (hnot t (by omega)) hsol hdepth
  rw [sqrt_four_pow_succ] at hlb
  have hgap : (1 / (2 : ℝ) ^ t) ≤ (1 - 1 / (2 : ℝ) ^ (t + 1)) - 2 * (1 / 2 - 1 / (2 : ℝ) ^ t) := by
    rw [pow_succ']
    have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hhalf : 1 / (2 * (2 : ℝ) ^ t) ≤ 1 / (2 : ℝ) ^ t := by
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
    linarith
  have h2le : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (c + t) := by
    have h1 : (1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ c :=
      (mul_le_mul_of_nonneg_right hgap (by positivity)).trans hlb
    rwa [one_div, inv_mul_le_iff₀ (by positivity), ← pow_add, add_comm t c] at h1
  have hnat : 2 ^ (d + 1) ≤ 2 ^ (c + t) := by exact_mod_cast h2le
  have := (Nat.pow_le_pow_iff_right one_lt_two).mp hnat
  omega

/-- **`PP` lower bound on `OMB ∘ PM`**: for every `r : ℕ`,
`r - 2 ≤ PublicCoin.ppComplexityFun (ombPatternMatrix r)` (`Ω(n^{1/3})`)
[BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem le_ppComplexityFun_ombPattern (r : ℕ) :
    ((r - 2 : ℕ) : ℕ∞) ≤ PublicCoin.ppComplexityFun (ombPatternMatrix r) := by
  by_cases hr : 2 ≤ r
  · exact le_ppComplexityFun_patternFun_of_not_isApproxByDegree (d := r) (by omega)
      fun _ ht => omb_not_isApproxByDegree_pow hr (by omega)
  · simp [show r - 2 = 0 by omega]

/-- **`UPP` upper bound on `OMB ∘ PM`**: for every `m`,
`signRank (patternFun m 4 (omb m)) ≤ 8 * m + 1` and therefore
`PrivateCoin.uppComplexityFun (patternFun m 4 (omb m)) ≤ Nat.log 2 (8 * m + 1) + 2`. -/
theorem signRank_ombPattern_le (m : ℕ) :
    signRank (patternFun m 4 (omb m)) ≤ 8 * m + 1 := by
  let g (idx : Fin (8 * m)) (x : Fin m → Fin 4 → Bool)
      (y : (Fin m → Fin 4) × (Fin m → Bool)) : Bool :=
    let w := pmWireEquiv m idx
    decide (x w.coord w.sel = !w.mask ∧ y.1 w.coord = w.sel ∧ y.2 w.coord = w.mask)
  let wt (idx : Fin (8 * m)) : ℝ :=
    (-1 : ℝ) ^ (pmWireEquiv m idx).coord.val * (2 : ℝ) ^ (pmWireEquiv m idx).coord.val
  have hfun : patternFun m 4 (omb m) = fun x y => ltfEval wt 1 (fun idx => g idx x y) :=
    funext fun x => funext fun y => ombPattern_eq_ltfEval m x y
  rw [hfun]
  refine (signRank_le_of_realThreshold wt 1 g).trans ?_
  have hr1 (idx : Fin (8 * m)) : (communicationMatrix ℝ (g idx)).rank ≤ 1 := by
    let w := pmWireEquiv m idx
    let uA (x : Fin m → Fin 4 → Bool) : ℝ := if x w.coord w.sel = !w.mask then 1 else 0
    let uB (y : (Fin m → Fin 4) × (Fin m → Bool)) : ℝ :=
      if y.1 w.coord = w.sel ∧ y.2 w.coord = w.mask then 1 else 0
    have hmat : communicationMatrix ℝ (g idx) = Matrix.vecMulVec uA uB := by
      ext x y
      simp only [communicationMatrix_apply, Matrix.vecMulVec_apply, g, uA, uB, w, decide_eq_true_eq]
      by_cases hA : x (pmWireEquiv m idx).coord (pmWireEquiv m idx).sel =
          !(pmWireEquiv m idx).mask <;>
        by_cases hB : y.1 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).sel ∧
          y.2 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).mask <;>
        simp [hA, hB]
    rw [hmat]
    exact Matrix.rank_vecMulVec_le uA uB
  have hsum : ∑ idx : Fin (8 * m), (communicationMatrix ℝ (g idx)).rank ≤ 8 * m := by
    calc _ ≤ ∑ _idx : Fin (8 * m), 1 := sum_le_sum fun idx _ => hr1 idx
      _ = 8 * m := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- **`UPP` logarithmic upper bound on `OMB ∘ PM`**:
`PrivateCoin.uppComplexityFun (patternFun m 4 (omb m)) ≤ Nat.log 2 (8 * m + 1) + 2`. -/
theorem uppComplexityFun_ombPattern_le (m : ℕ) :
    PrivateCoin.uppComplexityFun (patternFun m 4 (omb m)) ≤ (Nat.log 2 (8 * m + 1) + 2 : ℕ) := by
  refine (PrivateCoin.uppComplexityFun_le_log_signRank_add_two _).trans ?_
  exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (signRank_ombPattern_le m)) 2

/-- Padded two-party communication family separating `PP^{cc}` from `UPP^{cc}` on
`BitString n × BitString n`. -/
@[expose] noncomputable def ombPatternCommFamily (n : ℕ) (x y : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ r : ℕ, 2 ≤ r ∧ pmAliceLen (ombParamLen r) = n then
    let r := Nat.find h
    have hA : pmAliceLen (ombParamLen r) = n := (Nat.find_spec h).2
    have hB : pmBobLen (ombParamLen r) ≤ n := by
      unfold pmAliceLen pmBobLen at *; omega
    ombPatternMatrix r
      (pmDecodeAlice (ombParamLen r) fun a => x (Fin.cast hA a))
      (pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, lt_of_lt_of_le b.isLt hB⟩)
  else false

/-- **`ombPatternCommFamily ∈ UPPCC`** (with `O(log n)` unbounded-error communication cost). -/
theorem ombPatternCommFamily_mem_UPPCC : ombPatternCommFamily ∈ UPPCC := by
  classical
  refine ⟨fun l => l + 5, by fun_prop, fun n => ?_⟩
  by_cases h : ∃ r : ℕ, 2 ≤ r ∧ pmAliceLen (ombParamLen r) = n
  · set r := Nat.find h
    have hA : pmAliceLen (ombParamLen r) = n := (Nat.find_spec h).2
    have hB : pmBobLen (ombParamLen r) ≤ n := by unfold pmAliceLen pmBobLen at *; omega
    let fA (x : BitString n) := pmDecodeAlice (ombParamLen r) fun a => x (Fin.cast hA a)
    let fB (y : BitString n) :=
      pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
    have hfun : ombPatternCommFamily n = fun x y => ombPatternMatrix r (fA x) (fB y) :=
      funext fun x => funext fun y => by simp only [ombPatternCommFamily, h, ↓reduceDIte, r, fA, fB]
    rw [hfun]
    refine (PrivateCoin.uppComplexityFun_comap_le (ombPatternMatrix r) fA fB).trans ?_
    refine (uppComplexityFun_ombPattern_le (ombParamLen r)).trans ?_
    have hle : 8 * ombParamLen r + 1 ≤ 4 * n := by
      have : 4 * ombParamLen r = n := hA
      have hr2 : 2 ≤ r := (Nat.find_spec h).1
      have hpos : 1 ≤ ombParamLen r := by
        unfold ombParamLen; have : 1 ≤ r ^ 3 := one_le_pow₀ (by omega); omega
      omega
    have hlog : Nat.log 2 (8 * ombParamLen r + 1) ≤ Nat.clog 2 n + 2 := by
      have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
      have hpow : 8 * ombParamLen r + 1 < 2 ^ (Nat.clog 2 n + 3) := by
        have hpos2 : 0 < 2 ^ Nat.clog 2 n := Nat.two_pow_pos _
        calc 8 * ombParamLen r + 1 ≤ 4 * n := hle
          _ ≤ 4 * 2 ^ Nat.clog 2 n := Nat.mul_le_mul_left 4 hn
          _ < 8 * 2 ^ Nat.clog 2 n := by omega
          _ = 2 ^ (Nat.clog 2 n + 3) := by
              rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_comm]
      have := Nat.log_lt_of_lt_pow (by omega) hpow
      omega
    exact_mod_cast (by omega : Nat.log 2 (8 * ombParamLen r + 1) + 2 ≤ (Nat.clog 2 n + 1) + 5)
  · have hconst : ombPatternCommFamily n = fun _ _ => false :=
      funext fun x => funext fun y => by simp only [ombPatternCommFamily, h, ↓reduceDIte]
    rw [hconst]
    refine (PrivateCoin.uppComplexityFun_le_protocol).trans ?_
    have hdet : Protocol.ecomplexityFun (fun (_ _ : BitString n) => false) ≤ (0 : ℕ) :=
      Protocol.ecomplexity_le_depth (p := .output false) (fun _ _ _ _ => rfl)
    exact hdet.trans (by exact_mod_cast Nat.zero_le _)

private theorem ombPatternCommFamily_at {r : ℕ} (hr : 2 ≤ r)
    (x y : BitString (pmAliceLen (ombParamLen r))) :
    ombPatternCommFamily (pmAliceLen (ombParamLen r)) x y =
      ombPatternMatrix r (pmDecodeAlice (ombParamLen r) x)
        (pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, by
          have := b.isLt; unfold pmAliceLen pmBobLen at *; omega⟩) := by
  classical
  have hex : ∃ r' : ℕ, 2 ≤ r' ∧ pmAliceLen (ombParamLen r') = pmAliceLen (ombParamLen r) :=
    ⟨r, hr, rfl⟩
  simp only [ombPatternCommFamily, hex, ↓reduceDIte]
  have hfind : Nat.find hex = r := by
    have hspec : 4 * (26 * (Nat.find hex) ^ 3) = 4 * (26 * r ^ 3) := (Nat.find_spec hex).2
    have hcube : (Nat.find hex) ^ 3 = r ^ 3 := by omega
    rcases lt_trichotomy (Nat.find hex) r with hlt | heq | hgt
    · exact absurd hcube (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hcube (Nat.pow_lt_pow_left hgt (by decide)).ne'
  have hcast : ∀ {r' : ℕ} (hr' : r' = r)
      (hA : pmAliceLen (ombParamLen r') = pmAliceLen (ombParamLen r))
      (hB : ∀ b : Fin (pmBobLen (ombParamLen r')), b.val < pmAliceLen (ombParamLen r)),
      ombPatternMatrix r' (pmDecodeAlice (ombParamLen r') fun a => x (Fin.cast hA a))
          (pmDecodeBob (ombParamLen r') fun b => y ⟨b.val, hB b⟩) =
        ombPatternMatrix r (pmDecodeAlice (ombParamLen r) x)
          (pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, by
            have := b.isLt; unfold pmAliceLen pmBobLen at *; omega⟩) := by
    rintro _ rfl hA hB
    rfl
  exact hcast hfind _ _

/-- **`ombPatternCommFamily ∉ PPCC`** (`PP` complexity is `Ω(n^{1/3})`). -/
theorem ombPatternCommFamily_notMem_PPCC : ombPatternCommFamily ∉ PPCC := by
  classical
  rintro ⟨p, ⟨d, hd⟩, hbound⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hd
  let M : ℕ := ((range N₀).sup p) + 1
  have hp_le (t : ℕ) : p t ≤ M + t ^ d := by
    by_cases ht : N₀ ≤ t
    · exact (hN₀ t ht).trans (Nat.le_add_left _ _)
    · exact (le_sup (mem_range.mpr (Nat.lt_of_not_le ht))).trans (by omega)
  have hpoly : PolynomiallyBounded (fun k : ℕ => M + (3 * k + 8) ^ d + 2) := by fun_prop
  obtain ⟨k, hk_lt, hk1⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 1)).exists
  set r := 2 ^ k
  have hr2 : 2 ≤ r := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk1
  set n := pmAliceLen (ombParamLen r)
  have hn_le : n ≤ 2 ^ (3 * k + 7) := by
    have h1 : n = 104 * r ^ 3 := by
      unfold n pmAliceLen ombParamLen
      ring
    have h3 : r ^ 3 = 2 ^ (3 * k) := by
      dsimp only [r]
      rw [← pow_mul, mul_comm]
    rw [h1, h3, pow_add, mul_comm (2 ^ (3 * k))]
    exact Nat.mul_le_mul_right _ (by decide : 104 ≤ 2 ^ 7)
  have hclog_le : Nat.clog 2 n + 1 ≤ 3 * k + 8 :=
    Nat.add_le_add_right (Nat.clog_le_of_le_pow hn_le) 1
  have hpp_lb : ((r - 2 : ℕ) : ℕ∞) ≤ PublicCoin.ppComplexityFun (ombPatternCommFamily n) := by
    refine (le_ppComplexityFun_ombPattern r).trans ?_
    let embA := pmEncodeAlice (ombParamLen r)
    let embB (y : (Fin (ombParamLen r) → Fin 4) × (Fin (ombParamLen r) → Bool)) : BitString n :=
      fun j => if hj : j.val < pmBobLen (ombParamLen r) then
        pmEncodeBob (ombParamLen r) y ⟨j.val, hj⟩ else false
    have hcomap := PublicCoin.ppComplexityFun_comap_le (ombPatternCommFamily n) embA embB
    have heq : (fun x y => ombPatternCommFamily n (embA x) (embB y)) = ombPatternMatrix r := by
      funext x y
      rw [ombPatternCommFamily_at hr2 (embA x) (embB y)]
      have hB_eq : (fun b : Fin (pmBobLen (ombParamLen r)) =>
          embB y ⟨b.val, lt_of_lt_of_le b.isLt (by unfold n pmAliceLen pmBobLen; omega)⟩) =
          pmEncodeBob (ombParamLen r) y := funext fun b => by
        simp only [embB, b.isLt, ↓reduceDIte, Fin.eta]
      rw [hB_eq, pmDecodeAlice_encode, pmDecodeBob_encode]
    rwa [heq] at hcomap
  have hpp_ub : PublicCoin.ppComplexityFun (ombPatternCommFamily n) ≤
      ((M + (3 * k + 8) ^ d : ℕ) : ℕ∞) :=
    (hbound n).trans <| Nat.cast_le.mpr <|
      (hp_le (Nat.clog 2 n + 1)).trans (Nat.add_le_add_left (Nat.pow_le_pow_left hclog_le d) M)
  have hle_nat : r - 2 ≤ M + (3 * k + 8) ^ d := by exact_mod_cast hpp_lb.trans hpp_ub
  omega

/-- **Unconditional exponential communication separation `PP^{cc} ⊂ UPP^{cc}`**
[BabaiFranklSimon1986], [BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem PPCC_ssubset_UPPCC : PPCC ⊂ UPPCC :=
  Set.ssubset_iff_subset_ne.mpr ⟨PPCC_subset_UPPCC, fun h =>
    ombPatternCommFamily_notMem_PPCC (h ▸ ombPatternCommFamily_mem_UPPCC)⟩

/-- **`PP` lower bound on `tribes ∘ PM`** [Sherstov2011PatternMatrix] (sharpening
[Sherstov2007]): for every `m : ℕ`,
`m - 2 ≤ PublicCoin.ppComplexityFun (patternFun (m * (4 * m ^ 2)) 4 (tribes (4 * m ^ 2) m))`
(`Ω(n^{1/3})`). -/
theorem le_ppComplexityFun_tribesPattern (m : ℕ) :
    ((m - 2 : ℕ) : ℕ∞) ≤
      PublicCoin.ppComplexityFun (patternFun (m * (4 * m ^ 2)) 4 (tribes (4 * m ^ 2) m)) := by
  by_cases hm : 2 ≤ m
  · exact le_ppComplexityFun_patternFun_of_not_isApproxByDegree (d := m - 1) (by omega) fun t _ =>
      not_isApproxByDegree_of_not_isPTF
        (by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (t + 1) by positivity])
        (not_isPTF_minskyPapert_of_lt (by omega))
  · simp [show m - 2 = 0 by omega]

end Cslib.Communication

/-! ### 5. Chattopadhyay–Mande `DL-EQ` Sign-Rank Lower Bound and `THR_∞ ∘ MAJ ⊂ THR_∞ ∘ THR_∞` -/

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Polynomial Cslib.Communication
open scoped BigOperators Pointwise

/-- **Decision list of Equalities (`DL-EQ_{m,k}`)** [ChattopadhyayMande2018]: Alice and Bob each
hold `m` bit-strings of width `k`, and the function outputs `omb m (fun i => decide (x i = y i))`.
Equivalently, `dlEq m k x y = omb m (fun i => decide (x i + y i = 0))`. -/
@[expose] def dlEq (m k : ℕ) (x y : Fin m → BitString k) : Bool :=
  omb m (fun i => decide (x i = y i))

/-- Flat `BitString (m * k + m * k)` encoding of `dlEq m k`: the first `m * k` bits encode Alice's
`m` blocks of width `k` via `finProdFinEquiv`, and the second `m * k` bits encode Bob's blocks. -/
@[expose] def dlEqFlat (m k : ℕ) (z : BitString (m * k + m * k)) : Bool :=
  dlEq m k
    (fun i j => z (Fin.castAdd (m * k) (finProdFinEquiv (i, j))))
    (fun i j => z (Fin.natAdd (m * k) (finProdFinEquiv (i, j))))

/-! #### Depth-2 real-weighted threshold upper bound (`2 * m + 1` gates in `RealThrDepth 2`) -/

/-- Binary integer value `∑_{j < k} 2^j * u_j` of a `k`-bit string. -/
private def binVal {k : ℕ} (u : BitString k) : ℤ :=
  ∑ j : Fin k, (2 : ℤ) ^ j.val * ((u j).toNat : ℤ)

private theorem binVal_inj {k : ℕ} {u v : BitString k} (h : binVal u = binVal v) : u = v := by
  by_contra hne
  let D : Finset (Fin k) := univ.filter fun j => u j ≠ v j
  have hD : D.Nonempty := by
    by_contra hempty
    exact hne (funext fun j => by_contra fun hj => hempty ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
  let j₀ : Fin k := D.max' hD
  have hj₀_ne : u j₀ ≠ v j₀ := (mem_filter.mp (max'_mem D hD)).2
  have hgt_eq : ∀ j : Fin k, j₀ < j → u j = v j := fun j hj => by_contra fun hne' =>
    not_lt.mpr (le_max' D j (mem_filter.mpr ⟨mem_univ j, hne'⟩)) hj
  have hdiff : binVal u - binVal v =
      (2 : ℤ) ^ j₀.val * (((u j₀).toNat : ℤ) - ((v j₀).toNat : ℤ)) +
      ∑ j : Fin k with j < j₀, (2 : ℤ) ^ j.val * (((u j).toNat : ℤ) - ((v j).toNat : ℤ)) := by
    unfold binVal
    rw [← Finset.sum_sub_distrib,
      sum_congr rfl fun j _ => (mul_sub ((2 : ℤ) ^ j.val) _ _).symm]
    exact sum_fin_eq_add_lt j₀ _ fun j hj => by rw [hgt_eq j hj, sub_self, mul_zero]
  have htop_abs : |(2 : ℤ) ^ j₀.val * (((u j₀).toNat : ℤ) - ((v j₀).toNat : ℤ))| =
      (2 : ℤ) ^ j₀.val := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ j₀.val)]
    cases hu : u j₀ <;> cases hv : v j₀
    · exact absurd (hu.trans hv.symm) hj₀_ne
    · norm_num
    · norm_num
    · exact absurd (hu.trans hv.symm) hj₀_ne
  have hpref_abs :
      |∑ j : Fin k with j < j₀, (2 : ℤ) ^ j.val * (((u j).toNat : ℤ) - ((v j).toNat : ℤ))| ≤
        (2 : ℤ) ^ j₀.val - 1 :=
    abs_sum_fin_lt_two_pow_mul_le j₀ _ fun j _ => by cases u j <;> cases v j <;> norm_num
  have habs_eq := congrArg abs
    (show (2 : ℤ) ^ j₀.val * (((u j₀).toNat : ℤ) - ((v j₀).toNat : ℤ)) =
      -(∑ j : Fin k with j < j₀,
        (2 : ℤ) ^ j.val * (((u j).toNat : ℤ) - ((v j).toNat : ℤ))) by linarith)
  rw [htop_abs, abs_neg] at habs_eq
  linarith

private theorem decide_eq_from_two_le (a b : ℤ) :
    ((decide ((0 : ℝ) ≤ (a : ℝ) - (b : ℝ))).toNat : ℝ) +
      ((decide ((0 : ℝ) ≤ (b : ℝ) - (a : ℝ))).toNat : ℝ) - 1 =
      ((decide (a = b)).toNat : ℝ) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hlt
    have h1 : ¬ ((0 : ℝ) ≤ (a : ℝ) - (b : ℝ)) := by linarith
    have h2 : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by linarith
    simp [h1, h2, hlt.ne]
  · simp
  · have : (b : ℝ) < (a : ℝ) := Int.cast_lt.mpr hgt
    have h1 : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by linarith
    have h2 : ¬ ((0 : ℝ) ≤ (b : ℝ) - (a : ℝ)) := by linarith
    simp [h1, h2, hgt.ne']

/-- **`DL-EQ_{m,k}` in depth-2 `THR_∞ ∘ THR_∞` with `2 * m + 1` gates** [ChattopadhyayMande2018]:
each block equality `x_i = y_i` is realized as the sum of two binary-weighted linear thresholds
`1[B(x_i) ≥ B(y_i)] + 1[B(y_i) ≥ B(x_i)] - 1`, and `OMB_m` combines them with weights
`(-1)^i * 2^i`. -/
theorem exists_depthTwo_dlEq (m k : ℕ) :
    ∃ D : Circuit WeightedThreshold.signature (m * k + m * k) 1,
      (∀ z : BitString (m * k + m * k), D.eval interpretation z 0 = dlEqFlat m k z) ∧
      D.depth ≤ 2 ∧
      D.size = 2 * m + 1 := by
  let botW (s : ℝ) (i : Fin m) : Fin (m * k + m * k) → ℝ := Fin.addCases
    (fun a => if (finProdFinEquiv.symm a).1 = i then s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val
      else 0)
    (fun a => if (finProdFinEquiv.symm a).1 = i then -s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val
      else 0)
  let bot (j : Fin (m + m)) : Op := ⟨m * k + m * k, Fin.addCases (botW 1) (botW (-1)) j, 0⟩
  let top : Op :=
    ⟨m + m, Fin.addCases (fun i => (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val)
        (fun i => (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val),
      1 + ∑ i : Fin m, (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val⟩
  refine ⟨depthTwo top bot (fun _ => id), fun z => ?_, depth_depthTwo_le _ _ _,
    by rw [size_depthTwo]; dsimp only [top]; omega⟩
  let x : Fin m → BitString k := fun i j => z (Fin.castAdd (m * k) (finProdFinEquiv (i, j)))
  let y : Fin m → BitString k := fun i j => z (Fin.natAdd (m * k) (finProdFinEquiv (i, j)))
  have hsum_block (f : Fin m × Fin k → Bool) (i : Fin m) (s : ℝ) :
      (∑ a : Fin (m * k),
        (if (finProdFinEquiv.symm a).1 = i then
            s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val else 0) *
          ((f (finProdFinEquiv.symm a)).toNat : ℝ)) =
        s * (binVal (fun j => f (i, j)) : ℝ) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single_of_mem i (mem_univ i) fun i' _ hne => by
      simp only [hne, ite_false, zero_mul, sum_const_zero]]
    simp only [ite_true, binVal, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hbot_eval (s : ℝ) (i : Fin m) :
      ltfEval (botW s i) 0 z =
        decide ((0 : ℝ) ≤ s * (binVal (x i) : ℝ) + (-s) * (binVal (y i) : ℝ)) := by
    rw [ltfEval, Fin.sum_univ_add]
    simp only [botW, Fin.addCases_left, Fin.addCases_right]
    have h1 := hsum_block (fun p => z (Fin.castAdd (m * k) (finProdFinEquiv p))) i s
    have h2 := hsum_block (fun p => z (Fin.natAdd (m * k) (finProdFinEquiv p))) i (-s)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2]
  have hpos_eval (i : Fin m) : interpretation (bot (Fin.castAdd m i)) z =
      decide ((0 : ℝ) ≤ (binVal (x i) : ℝ) - (binVal (y i) : ℝ)) := by
    rw [interpretation_eq_ltfEval]
    dsimp only [bot]
    rw [Fin.addCases_left, hbot_eval]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]
  have hneg_eval (i : Fin m) : interpretation (bot (Fin.natAdd m i)) z =
      decide ((0 : ℝ) ≤ (binVal (y i) : ℝ) - (binVal (x i) : ℝ)) := by
    rw [interpretation_eq_ltfEval]
    dsimp only [bot]
    rw [Fin.addCases_right, hbot_eval]
    simp only [neg_mul, one_mul, neg_neg, neg_add_eq_sub]
  rw [eval_depthTwo, interpretation_eq_ltfEval, ltfEval]
  simp only [id_eq, top, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    hpos_eval, hneg_eval]
  rw [dlEqFlat, dlEq, omb, ← ltfEval_intCast, ltfEval, Int.cast_one,
    Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hsum_eq :
      (∑ i : Fin m, (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val *
          ((decide ((0 : ℝ) ≤ (binVal (x i) : ℝ) - (binVal (y i) : ℝ))).toNat : ℝ)) +
        (∑ i : Fin m, (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val *
          ((decide ((0 : ℝ) ≤ (binVal (y i) : ℝ) - (binVal (x i) : ℝ))).toNat : ℝ)) -
        (∑ i : Fin m, (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val) =
      ∑ i : Fin m, (((-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val : ℤ) : ℝ) *
          ((decide (x i = y i)).toNat : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hdec : decide (binVal (x i) = binVal (y i)) = decide (x i = y i) :=
      decide_eq_decide.mpr ⟨binVal_inj, congrArg binVal⟩
    push_cast
    rw [← hdec, ← decide_eq_from_two_le (binVal (x i)) (binVal (y i))]
    ring
  constructor <;> intro h <;> linarith

/-! #### Robust Forster XOR bound and Hahn–Banach primal existence -/

/-- **Robust Forster sign-rank bound for XOR functions**: if `|fourierCoeff ψ S| ≤ L` for every
`S : Finset ι`, then for every threshold `μ : ℝ`,
`μ ≤ (L + 𝔼 z, max 0 (μ - signVal (g z) * ψ z)) * signRank (fun x y => g (x + y))`. -/
theorem forster_xor_robust_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (ψ : (ι → Bool) → ℝ) {μ L : ℝ}
    (hL : ∀ S : Finset ι, |fourierCoeff ψ S| ≤ L) :
    μ ≤ (L + 𝔼 z : ι → Bool, max 0 (μ - signVal (g z) * ψ z)) *
      (signRank (fun x y : ι → Bool => g (x + y)) : ℝ) := by
  set C : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hC_pos : 0 < C := by positivity
  have hcard : (Fintype.card (ι → Bool) : ℝ) = C := by
    simp only [C, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  let M : Matrix (ι → Bool) (ι → Bool) ℝ := Matrix.of fun x y => ψ (x + y)
  have hspec : ∀ (p q : (ι → Bool) → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤
        (L * C) * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
    intro p q
    have hbilin :
        (∑ x : ι → Bool, ∑ y : ι → Bool, p x * M x y * q y) =
          ∑ S : Finset ι,
            fourierCoeff ψ S * ((∑ x, p x * chi ℝ S x) * (∑ y, q y * chi ℝ S y)) := by
      have hexp (x y : ι → Bool) :
          p x * M x y * q y =
            ∑ S : Finset ι, fourierCoeff ψ S * ((p x * chi ℝ S x) * (q y * chi ℝ S y)) := by
        dsimp only [M, Matrix.of_apply]
        rw [← sum_fourierCoeff_mul_chi ψ (x + y), Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun S _ => ?_
        rw [chi_add]
        ring
      simp only [hexp]
      calc (∑ x : ι → Bool, ∑ y : ι → Bool, ∑ S : Finset ι,
              fourierCoeff ψ S * ((p x * chi ℝ S x) * (q y * chi ℝ S y)))
          = ∑ x : ι → Bool, ∑ S : Finset ι, ∑ y : ι → Bool,
              fourierCoeff ψ S * ((p x * chi ℝ S x) * (q y * chi ℝ S y)) :=
            sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ S : Finset ι, ∑ x : ι → Bool, ∑ y : ι → Bool,
              fourierCoeff ψ S * ((p x * chi ℝ S x) * (q y * chi ℝ S y)) :=
            Finset.sum_comm
        _ = ∑ S : Finset ι,
              fourierCoeff ψ S * ((∑ x, p x * chi ℝ S x) * (∑ y, q y * chi ℝ S y)) := by
            refine sum_congr rfl fun S _ => ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
    have hsum_eq (f : (ι → Bool) → ℝ) (S : Finset ι) :
        (∑ x : ι → Bool, f x * chi ℝ S x) = C * fourierCoeff f S := by
      rw [fourierCoeff_eq_sum]
      exact (mul_div_cancel₀ _ hC_pos.ne').symm
    have hparseval (f : (ι → Bool) → ℝ) :
        √(∑ S : Finset ι, fourierCoeff f S ^ 2) = √(∑ x, f x ^ 2) / √C := by
      rw [← expect_sq_eq_sum_fourierCoeff_sq, Fintype.expect_eq_sum_div_card, hcard,
        Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)]
    have hL_nn : 0 ≤ L := (abs_nonneg _).trans (hL ∅)
    rw [hbilin]
    calc |∑ S : Finset ι, fourierCoeff ψ S *
            ((∑ x, p x * chi ℝ S x) * (∑ y, q y * chi ℝ S y))|
        ≤ ∑ S : Finset ι, |fourierCoeff ψ S *
            ((∑ x, p x * chi ℝ S x) * (∑ y, q y * chi ℝ S y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S : Finset ι, |fourierCoeff ψ S| *
            ((C * |fourierCoeff p S|) * (C * |fourierCoeff q S|)) := by
          refine sum_congr rfl fun S _ => ?_
          rw [hsum_eq p S, hsum_eq q S, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos hC_pos]
      _ ≤ ∑ S : Finset ι, L * ((C * |fourierCoeff p S|) * (C * |fourierCoeff q S|)) := by
          refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hL S) (by positivity)
      _ = (L * (C * C)) * ∑ S : Finset ι, |fourierCoeff p S| * |fourierCoeff q S| := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun S _ => by ring
      _ ≤ (L * (C * C)) *
            (√(∑ S : Finset ι, |fourierCoeff p S| ^ 2) *
              √(∑ S : Finset ι, |fourierCoeff q S| ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.sum_mul_le_sqrt_mul_sqrt univ
            (fun S => |fourierCoeff p S|) (fun S => |fourierCoeff q S|)
      _ = (L * (C * C)) * ((√(∑ x, p x ^ 2) / √C) * (√(∑ y, q y ^ 2) / √C)) := by
          simp only [sq_abs, hparseval]
      _ = (L * C) * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
          have hsq : √C * √C = C := Real.mul_self_sqrt hC_pos.le
          have h1 : (L * (C * C)) * ((√(∑ x, p x ^ 2) / √C) * (√(∑ y, q y ^ 2) / √C)) =
              L * (C * C / (√C * √C)) * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by ring
          rw [h1, hsq, mul_div_cancel_right₀ C hC_pos.ne']
  have hforster := mul_card_mul_card_le_add_mul_signRank
    (fun x y : ι → Bool => g (x + y)) M (μ := μ) hspec
  rw [hcard, Real.sqrt_mul_self hC_pos.le] at hforster
  have hdef_sum :
      (∑ x : ι → Bool, ∑ y : ι → Bool,
        max 0 (μ - signMatrix ℝ (fun a b : ι → Bool => g (a + b)) x y * M x y)) =
      (C * C) * 𝔼 z : ι → Bool, max 0 (μ - signVal (g z) * ψ z) := by
    have hinner (x : ι → Bool) :
        (∑ y : ι → Bool,
          max 0 (μ - signMatrix ℝ (fun a b : ι → Bool => g (a + b)) x y * M x y)) =
        ∑ z : ι → Bool, max 0 (μ - signVal (g z) * ψ z) :=
      Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => by
        change max 0 (μ - signVal (g (x + y)) * ψ (x + y)) =
          max 0 (μ - signVal (g (x + y)) * ψ (x + y))
        rfl
    simp only [hinner, sum_const, card_univ, nsmul_eq_mul, hcard, Fintype.expect_eq_sum_div_card]
    field_simp [hC_pos.ne']
  rw [hdef_sum] at hforster
  have hC2_pos : 0 < C * C := mul_pos hC_pos hC_pos
  have hscaled :
      μ * (C * C) ≤
        ((L + 𝔼 z : ι → Bool, max 0 (μ - signVal (g z) * ψ z)) *
          (signRank (fun x y : ι → Bool => g (x + y)) : ℝ)) * (C * C) := by
    linarith
  exact le_of_mul_le_mul_right hscaled hC2_pos

/-- Sorting a finite type `X` in nondecreasing order of `u : X → ℝ`. -/
private theorem exists_equivFin_monotone {X : Type*} [Fintype X] (u : X → ℝ) :
    ∃ e : Fin (Fintype.card X) ≃ X, Monotone (u ∘ e) := by
  let _ : LinearOrder X :=
    LinearOrder.lift' (fun x => toLex (u x, Fintype.equivFin X x))
      fun _ _ h => (Fintype.equivFin X).injective (congrArg (fun p => (ofLex p).2) h)
  let e : Fin (Fintype.card X) ≃ X := (monoEquivOfFin X rfl).toEquiv
  refine ⟨e, fun i j hij => ?_⟩
  have hle : e i ≤ e j := (monoEquivOfFin X rfl).monotone hij
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- **Hahn–Banach primal existence from robust Forster sign-rank** [ChattopadhyayMande2018]:
for every `g : (ι → Bool) → Bool`, there exists a real function `p` with Fourier `ℓ₁`-norm at
most `1` that weakly sign-represents `g` in `[0, 1]` with average correlation at least
`1 / signRank (fun x y => g (x + y))`. -/
theorem exists_fourierL1_primal_of_signRank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) :
    ∃ p : (ι → Bool) → ℝ,
      (∑ S : Finset ι, |fourierCoeff p S|) ≤ 1 ∧
      (∀ z : ι → Bool, 0 ≤ signVal (g z) * p z ∧ signVal (g z) * p z ≤ 1) ∧
      1 / (signRank (fun x y : ι → Bool => g (x + y)) : ℝ) ≤
        𝔼 z : ι → Bool, signVal (g z) * p z := by
  classical
  let R : ℝ := (signRank (fun x y : ι → Bool => g (x + y)) : ℝ)
  have hR_ge_one : 1 ≤ R :=
    Nat.one_le_cast.mpr (Nat.succ_le_of_lt (signRank_pos (fun x y : ι → Bool => g (x + y))))
  have hR_pos : 0 < R := by linarith
  set α : ℝ := 1 / R
  let E := (ι → Bool) → ℝ
  let F : E := fun z => signVal (g z)
  let A : Set E := {p : E | (∑ S : Finset ι, |fourierCoeff p S|) ≤ 1}
  let D : Set E := {q : E | (∀ z, 0 ≤ F z * q z ∧ F z * q z ≤ 1) ∧ α ≤ 𝔼 z, F z * q z}
  have hA_conv : Convex ℝ A := fun p₁ hp₁ p₂ hp₂ a b ha hb hab => by
    change (∑ S : Finset ι, |fourierCoeff (a • p₁ + b • p₂) S|) ≤ 1
    calc _ = ∑ S : Finset ι, |a * fourierCoeff p₁ S + b * fourierCoeff p₂ S| :=
          sum_congr rfl fun S _ => by
            rw [show (a • p₁ + b • p₂ : E) = fun x => a * p₁ x + b * p₂ x from rfl,
              fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const_mul]
      _ ≤ ∑ S : Finset ι, (a * |fourierCoeff p₁ S| + b * |fourierCoeff p₂ S|) :=
          sum_le_sum fun S _ => (abs_add_le _ _).trans <| by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * (∑ S, |fourierCoeff p₁ S|) + b * (∑ S, |fourierCoeff p₂ S|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 1 := by
          nlinarith [show (∑ S, |fourierCoeff p₁ S|) ≤ 1 from hp₁,
            show (∑ S, |fourierCoeff p₂ S|) ≤ 1 from hp₂]
  have hA_compact : IsCompact A := by
    let Bhat : Set (Finset ι → ℝ) := {c | (∑ S : Finset ι, |c S|) ≤ 1}
    have hBhat : IsCompact Bhat := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      (isClosed_le (continuous_finsetSum univ fun S _ => (continuous_apply S).abs) continuous_const)
      fun c hc S _ => abs_le.mp <|
        (Finset.single_le_sum (f := fun T => |c T|) (fun _ _ => abs_nonneg _) (mem_univ S)).trans hc
    have hA_eq : A = (fun c : Finset ι → ℝ => (fourierTransform.symm c : E)) '' Bhat := by
      ext p
      refine ⟨fun hp => ⟨fourierCoeff p, hp, funext (sum_fourierCoeff_mul_chi p)⟩, ?_⟩
      rintro ⟨c, hc, rfl⟩
      change (∑ S : Finset ι, |fourierCoeff (fourierTransform.symm c) S|) ≤ 1
      rw [show fourierCoeff (fourierTransform.symm c) = c from fourierTransform.apply_symm_apply c]
      exact hc
    rw [hA_eq]
    exact hBhat.image (continuous_pi fun z =>
      continuous_finsetSum univ fun S _ => (continuous_apply S).mul continuous_const)
  have hD_conv : Convex ℝ D := fun q₁ hq₁ q₂ hq₂ a b ha hb hab => by
    have hpt (z : ι → Bool) :
        F z * (a • q₁ + b • q₂) z = a * (F z * q₁ z) + b * (F z * q₂ z) := by
      change F z * (a * q₁ z + b * q₂ z) = _
      ring
    refine ⟨fun z => ?_, ?_⟩
    · rw [hpt z]
      exact ⟨by nlinarith [(hq₁.1 z).1, (hq₂.1 z).1], by nlinarith [(hq₁.1 z).2, (hq₂.1 z).2]⟩
    · rw [show (fun z => F z * (a • q₁ + b • q₂) z) = _ from funext hpt,
        expect_add_distrib, ← mul_expect, ← mul_expect]
      exact (show a * α + b * α = α by rw [← add_mul, hab, one_mul]).symm.trans_le
        (add_le_add (mul_le_mul_of_nonneg_left hq₁.2 ha) (mul_le_mul_of_nonneg_left hq₂.2 hb))
  have hD_compact : IsCompact D := by
    have h1 : IsClosed {q : E | ∀ z, 0 ≤ F z * q z ∧ F z * q z ≤ 1} := by
      rw [show {q : E | ∀ z, 0 ≤ F z * q z ∧ F z * q z ≤ 1} =
          ⋂ z : ι → Bool, ({q : E | 0 ≤ F z * q z} ∩ {q : E | F z * q z ≤ 1}) by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]]
      exact isClosed_iInter fun z =>
        (isClosed_le continuous_const (continuous_const.mul (continuous_apply z))).inter
          (isClosed_le (continuous_const.mul (continuous_apply z)) continuous_const)
    have h2 : IsClosed {q : E | α ≤ 𝔼 z, F z * q z} := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      exact isClosed_le continuous_const <|
        (continuous_finsetSum univ fun z _ => continuous_const.mul (continuous_apply z)).div_const _
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (h1.inter h2)
      fun q hq z _ => abs_le.mp <| by
        have h : |F z * q z| ≤ 1 := abs_le.mpr ⟨by linarith [(hq.1 z).1], (hq.1 z).2⟩
        rwa [abs_mul, show |F z| = 1 from abs_signVal (g z), one_mul] at h
  by_cases h0 : (0 : E) ∈ A - D
  · rcases Set.mem_sub.mp h0 with ⟨p, hpA, q, hqD, hpq⟩
    exact ⟨p, hpA, sub_eq_zero.mp hpq ▸ hqD.1, sub_eq_zero.mp hpq ▸ hqD.2⟩
  exfalso
  have hAD_closed : IsClosed (A - D) := by
    rw [show A - D = (fun p : E × E => p.1 - p.2) '' (A ×ˢ D) by
      ext v
      simp only [Set.mem_sub, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩,
        fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩⟩]
    exact ((hA_compact.prod hD_compact).image (continuous_fst.sub continuous_snd)).isClosed
  obtain ⟨L, c, hL_lt, hc_lt⟩ := geometric_hahn_banach_closed_point
    (hA_conv.sub hD_conv) hAD_closed h0
  have hc_neg : c < 0 := by simpa only [map_zero] using hc_lt
  set C : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hC_pos : 0 < C := by positivity
  have hcard : (Fintype.card (ι → Bool) : ℝ) = C := by
    simp only [C, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  let ψ : E := fun z => C * L (Pi.single z 1)
  have hL_eq (h : E) : L h = 𝔼 z : ι → Bool, ψ z * h z := by
    have hh : h = ∑ z : ι → Bool, h z • Pi.single z (1 : ℝ) := funext fun x => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    conv_lhs => rw [hh]
    rw [map_sum, Fintype.expect_eq_sum_div_card, hcard]
    have hnum : (∑ z : ι → Bool, ψ z * h z) = C * ∑ z : ι → Bool, L (h z • Pi.single z 1) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun z _ => by
        rw [map_smul, smul_eq_mul]
        dsimp only [ψ]
        ring
    rw [hnum, mul_div_cancel_left₀ _ hC_pos.ne']
  let v : E := fun z => F z * ψ z
  let M : ℕ := Fintype.card (ι → Bool)
  obtain ⟨e, he_mono⟩ := exists_equivFin_monotone v
  have hM_pos : 0 < M := Fintype.card_pos
  set Stot : ℝ := α * (M : ℝ)
  have hStot_pos : 0 < Stot := by positivity
  have hStot_le : Stot ≤ (M : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg M) (div_le_one_of_le₀ hR_ge_one hR_pos.le)
  let uFin : Fin M → ℝ := fun i => min 1 (max 0 (Stot - (i.val : ℝ)))
  let u : E := fun z => uFin (e.symm z)
  let qstar : E := fun z => F z * u z
  -- Unified quantile threshold `kNat = min (M - 1) ⌊Stot⌋₊` for both `Stot = M` and `Stot < M`.
  let kNat : ℕ := min (M - 1) ⌊Stot⌋₊
  have hk_lt : kNat < M := lt_of_le_of_lt (min_le_left _ _) (by omega)
  let k : Fin M := ⟨kNat, hk_lt⟩
  let τ : ℝ := v (e k)
  have hk_le : (kNat : ℝ) ≤ Stot :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hStot_pos.le)
  have hlt_k1 : Stot ≤ (kNat : ℝ) + 1 := by
    by_cases hmin : M - 1 ≤ ⌊Stot⌋₊
    · have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
      rw [show kNat = M - 1 from min_eq_left hmin]
      linarith
    · rw [show kNat = ⌊Stot⌋₊ from min_eq_right (le_of_not_ge hmin)]
      exact (Nat.lt_floor_add_one Stot).le
  have hu_lt {i : Fin M} (hi : i.val < kNat) : uFin i = 1 := by
    have : (i.val : ℝ) + 1 ≤ (kNat : ℝ) := by exact_mod_cast hi
    simp only [uFin, max_eq_right (by linarith : (0 : ℝ) ≤ Stot - (i.val : ℝ)),
      min_eq_left (by linarith : (1 : ℝ) ≤ Stot - (i.val : ℝ))]
  have hu_eq : uFin k = Stot - (kNat : ℝ) := by
    simp only [uFin, k, max_eq_right (by linarith : (0 : ℝ) ≤ Stot - (kNat : ℝ)),
      min_eq_right (by linarith : Stot - (kNat : ℝ) ≤ 1)]
  have hu_gt {i : Fin M} (hi : kNat < i.val) : uFin i = 0 := by
    have : (kNat : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hi
    simp only [uFin, max_eq_left (by linarith : Stot - (i.val : ℝ) ≤ 0), min_eq_right zero_le_one]
  have hsum_u : (∑ i : Fin M, uFin i) = Stot := by
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin M)) (fun i => i.val < kNat)]
    have hS1 : (∑ i : Fin M with i.val < kNat, uFin i) = (kNat : ℝ) := by
      rw [sum_congr rfl fun i hi => hu_lt (mem_filter.mp hi).2, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_bij (fun i _ => i.val)
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ _ hval => Fin.ext hval)
        (fun t ht => ⟨⟨t, lt_trans (mem_range.mp ht) hk_lt⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp ht⟩, rfl⟩)).trans (card_range kNat)
    have hS2 : (∑ i : Fin M with ¬ i.val < kNat, uFin i) = Stot - (kNat : ℝ) := by
      rw [Finset.sum_eq_single_of_mem k (mem_filter.mpr ⟨mem_univ k, lt_irrefl kNat⟩)
        fun i hi hne => hu_gt (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2)
          fun h => hne (Fin.ext h.symm)), hu_eq]
    rw [hS1, hS2]
    ring
  have hhinge (i : Fin M) : max 0 (τ - v (e i)) = (τ - v (e i)) * uFin i := by
    rcases lt_trichotomy i.val kNat with hlt | heq | hgt
    · rw [hu_lt hlt, mul_one,
        max_eq_right (sub_nonneg.mpr (show v (e i) ≤ τ from he_mono (Fin.le_def.mpr hlt.le)))]
    · rw [show i = k from Fin.ext heq]
      simp only [τ, sub_self, zero_mul, max_self]
    · rw [hu_gt hgt, mul_zero,
        max_eq_left (sub_nonpos.mpr (show τ ≤ v (e i) from he_mono (Fin.le_def.mpr hgt.le)))]
  have hexp_u : (𝔼 z : ι → Bool, u z) = α := by
    rw [Fintype.expect_eq_sum_div_card,
      show (∑ z : ι → Bool, u z) = ∑ i : Fin M, uFin i by
        simpa only [u, Equiv.symm_apply_apply] using (e.sum_comp u).symm, hsum_u]
    exact mul_div_cancel_right₀ α (by positivity)
  have hFq (z : ι → Bool) : F z * qstar z = u z := by
    simp only [qstar, ← mul_assoc, show F z * F z = 1 from signVal_mul_self (g z), one_mul]
  have hqstarD : qstar ∈ D := ⟨fun z => by
    rw [hFq z]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    by simp only [hFq, hexp_u, le_refl]⟩
  have hhinge_exp : (𝔼 z : ι → Bool, max 0 (τ - v z)) = τ * α - L qstar := by
    have hpt : (fun z : ι → Bool => max 0 (τ - v z)) = fun z => τ * u z - ψ z * qstar z :=
      funext fun z => by
        have h := hhinge (e.symm z)
        rw [Equiv.apply_symm_apply] at h
        rw [h]
        dsimp only [v, qstar]
        ring
    rw [hpt, expect_sub_distrib, ← mul_expect, hexp_u, ← hL_eq qstar]
  let Lmax : ℝ := Finset.univ.sup' univ_nonempty fun S : Finset ι => |fourierCoeff ψ S|
  obtain ⟨S₀, -, hS₀⟩ :=
    Finset.exists_mem_eq_sup' univ_nonempty (fun S : Finset ι => |fourierCoeff ψ S|)
  have hchi_lt (s : ℝ) (hs : |s| = 1) : s * fourierCoeff ψ S₀ - L qstar < c := by
    have hmem : (fun z : ι → Bool => s * chi ℝ S₀ z) ∈ A := by
      change (∑ T : Finset ι, |fourierCoeff (fun z => s * chi ℝ S₀ z) T|) ≤ 1
      simp only [fourierCoeff_const_mul, fourierCoeff_chi, mul_ite, mul_one, mul_zero,
        apply_ite abs, abs_zero, hs, sum_ite_eq, mem_univ, ite_true, le_refl]
    have hlt := hL_lt _ (Set.sub_mem_sub hmem hqstarD)
    rw [map_sub, hL_eq] at hlt
    rwa [show (𝔼 z : ι → Bool, ψ z * (s * chi ℝ S₀ z)) = s * fourierCoeff ψ S₀ by
      rw [fourierCoeff, mul_expect]
      exact expect_congr rfl fun z _ => by ring] at hlt
  have hLmax_lt : Lmax < L qstar := by
    rw [show Lmax = |fourierCoeff ψ S₀| from hS₀, abs_lt]
    exact ⟨by linarith [hchi_lt (-1) (by norm_num)], by linarith [hchi_lt 1 abs_one]⟩
  have hforster := forster_xor_robust_bound g ψ (μ := τ) (L := Lmax)
    fun S => Finset.le_sup' (fun S : Finset ι => |fourierCoeff ψ S|) (mem_univ S)
  change τ ≤ (Lmax + 𝔼 z : ι → Bool, max 0 (τ - v z)) * R at hforster
  rw [hhinge_exp] at hforster
  nlinarith [show (Lmax + (τ * α - L qstar)) * R = τ + (Lmax - L qstar) * R by
    linear_combination τ * (div_mul_cancel₀ 1 hR_pos.ne')]

/-! #### Krause–Pudlák `NOR_k` fiber averaging and conjunction approximation -/

/-- Single-input `OMB ∘ NOR_k` on `Fin m × Fin k → Bool`. -/
private def ombNorProd (m k : ℕ) (z : Fin m × Fin k → Bool) : Bool :=
  omb m fun i => decide (∀ j : Fin k, z (i, j) = false)

/-- Single-block `NOR_k` fiber: `{0}` for `true`, `univ.erase 0` for `false`. -/
private def norFiber (k : ℕ) (b : Bool) : Finset (BitString k) :=
  if b then {0} else univ.erase 0

/-- Block-level basis function `φ_T(w) = ∏_{i ∈ T} (if w_i then 1 else -1/(2^k - 1))`. -/
private noncomputable def norPhi {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (w : BitString m) : ℝ :=
  ∏ i ∈ T, if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))

/-- Set of blocks touched by a character `S : Finset (Fin m × Fin k)`. -/
private def blockSupp {m k : ℕ} (S : Finset (Fin m × Fin k)) : Finset (Fin m) :=
  univ.filter fun i : Fin m => (univ.filter fun j : Fin k => (i, j) ∈ S).Nonempty

private theorem card_norFiber (k : ℕ) (b : Bool) :
    #(norFiber k b) = if b then 1 else 2 ^ k - 1 := by
  cases b with
  | true => simp only [norFiber, ite_true, card_singleton]
  | false =>
    simp only [norFiber, Bool.false_eq_true, ite_false,
      card_erase_of_mem (mem_univ (0 : BitString k)), card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]

private theorem two_pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 2 ≤ 2 ^ k := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk
    exact_mod_cast this
  linarith

private theorem sum_chi_norFiber {k : ℕ} (hk : 1 ≤ k) (A : Finset (Fin k)) (b : Bool) :
    (∑ u ∈ norFiber k b, chi ℝ A u) / (#(norFiber k b) : ℝ) =
      if A.Nonempty then (if b then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))) else 1 := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := two_pow_sub_one_pos hk
  have hcard_pos : (0 : ℝ) < (#(norFiber k b) : ℝ) := by
    rw [card_norFiber]
    cases b with
    | true => norm_num
    | false =>
      have h2 : 2 ≤ 2 ^ k := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk
      exact_mod_cast (by omega : 0 < 2 ^ k - 1)
  have hchi0 : chi ℝ A (0 : BitString k) = 1 := by
    simp only [chi]
    refine Finset.prod_eq_one fun i _ => ?_
    change (-1 : ℝ) ^ (false : Bool).toNat = 1
    norm_num
  by_cases hA : A.Nonempty
  · rw [ite_eq_left hA]
    cases b with
    | true =>
      simp only [norFiber, ite_true, sum_singleton, card_singleton, Nat.cast_one, div_one, hchi0]
    | false =>
      simp only [norFiber, Bool.false_eq_true, ite_false]
      have hzero : (∑ u : BitString k, chi ℝ A u) = 0 := by
        have hexp := expect_chi (ι := Fin k) A
        rw [ite_eq_right hA.ne_empty, Fintype.expect_eq_sum_div_card] at hexp
        have hpos : (Fintype.card (BitString k) : ℝ) ≠ 0 := by positivity
        exact (div_eq_zero_iff.mp hexp).resolve_right hpos
      have hsum : (∑ u ∈ univ.erase (0 : BitString k), chi ℝ A u) = -1 := by
        have hadd := Finset.add_sum_erase (univ : Finset (BitString k)) (chi ℝ A) (mem_univ 0)
        linarith
      have hcard_cast : (#(univ.erase (0 : BitString k)) : ℝ) = (2 : ℝ) ^ k - 1 := by
        have hc := card_norFiber k false
        simp only [norFiber, Bool.false_eq_true, ite_false] at hc
        rw [hc]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [hsum, hcard_cast, neg_div]
  · rw [ite_eq_right hA]
    have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAe
    simp only [chi_empty, sum_const, nsmul_eq_mul, mul_one]
    exact div_self hcard_pos.ne'

private theorem avg_chi_piFinset {m k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin m × Fin k))
    (w : BitString m) :
    (∑ z ∈ Fintype.piFinset (fun i : Fin m => norFiber k (w i)),
        chi ℝ S (Function.uncurry z)) /
      (∏ i : Fin m, (#(norFiber k (w i)) : ℝ)) =
      norPhi k (blockSupp S) w := by
  have hchi_factor (z : Fin m → BitString k) :
      chi ℝ S (Function.uncurry z) =
        ∏ i : Fin m, chi ℝ (univ.filter fun j : Fin k => (i, j) ∈ S) (z i) := by
    have h1 : chi ℝ S (Function.uncurry z) =
        ∏ p : Fin m × Fin k, if p ∈ S then (-1 : ℝ) ^ (z p.1 p.2).toNat else 1 := by
      simp only [chi, Function.uncurry, Finset.prod_ite_mem, Finset.univ_inter]
    rw [h1, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    simp only [chi, Finset.prod_filter]
  simp only [hchi_factor]
  rw [← Finset.prod_univ_sum, ← Finset.prod_div_distrib]
  simp only [sum_chi_norFiber hk, norPhi, blockSupp, Finset.prod_filter]

private theorem abs_norPhi_sub_monomial_le {m k : ℕ} (hk : 1 ≤ k)
    (T : Finset (Fin m)) (w : BitString m) :
    |norPhi k T w - monomial ℝ T w| ≤ 1 / ((2 : ℝ) ^ k - 1) := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := two_pow_sub_one_pos hk
  have hden_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk
      exact_mod_cast this
    linarith
  have hinv_le1 : 1 / ((2 : ℝ) ^ k - 1) ≤ 1 := div_le_one_of_le₀ hden_ge1 hden_pos.le
  by_cases hall : ∀ i ∈ T, w i = true
  · have h1 : norPhi k T w = 1 :=
      Finset.prod_eq_one fun i hi => by simp only [hall i hi, ite_true]
    have h2 : monomial ℝ T w = 1 := by rw [monomial_apply, ite_eq_left hall]
    rw [h1, h2, sub_self, abs_zero]
    positivity
  · have h2 : monomial ℝ T w = 0 := by rw [monomial_apply, ite_eq_right hall]
    rw [h2, sub_zero]
    push Not at hall
    obtain ⟨i₀, hi₀T, hi₀ne⟩ := hall
    have hi₀f : w i₀ = false := Bool.eq_false_iff.mpr hi₀ne
    rw [norPhi, Finset.abs_prod, ← Finset.mul_prod_erase T _ hi₀T]
    simp only [hi₀f, Bool.false_eq_true, ite_false, abs_neg, abs_of_pos (div_pos one_pos hden_pos)]
    have hrest : (∏ i ∈ T.erase i₀, |if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))|) ≤ 1 := by
      have hfac (i : Fin m) : |if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))| ≤ 1 := by
        cases w i with
        | true => simp only [ite_true, abs_one, le_refl]
        | false =>
          simp only [Bool.false_eq_true, ite_false, abs_neg,
            abs_of_pos (div_pos one_pos hden_pos)]
          exact hinv_le1
      induction (T.erase i₀) using Finset.induction_on with
      | empty => simp only [prod_empty, le_refl]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hs0 : 0 ≤ ∏ i ∈ s, |if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))| :=
          Finset.prod_nonneg fun _ _ => abs_nonneg _
        nlinarith [hfac a, abs_nonneg (if w a then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1)))]
    nlinarith [div_pos one_pos hden_pos]

private theorem bernoulli_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have hsq : 0 ≤ (m : ℝ) * x * x := by positivity
    nlinarith

private theorem signRank_ombNorProd_eq_dlEq (m k : ℕ) :
    signRank (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y)) = signRank (dlEq m k) := by
  have heq_curried (x y : Fin m × Fin k → Bool) :
      ombNorProd m k (x + y) = dlEq m k (Function.curry x) (Function.curry y) := by
    unfold ombNorProd dlEq
    congr 1; funext i
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h
      funext j
      have hj := h j
      rw [Pi.add_apply, Bool.add_eq_xor] at hj
      dsimp only [Function.curry]
      revert hj
      cases x (i, j) <;> cases y (i, j) <;> decide
    · intro h j
      have hj := congrFun h j
      rw [Pi.add_apply, Bool.add_eq_xor]
      change x (i, j) = y (i, j) at hj
      rw [hj, Bool.xor_self]
  apply le_antisymm
  · have h1 := signRank_comap_le (dlEq m k) (Function.curry : (Fin m × Fin k → Bool) → _)
      (Function.curry : (Fin m × Fin k → Bool) → _)
    have hfun : (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y)) =
        fun x y => dlEq m k (Function.curry x) (Function.curry y) :=
      funext fun x => funext fun y => heq_curried x y
    rwa [hfun]
  · have h2 := signRank_comap_le (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y))
      (Function.uncurry : (Fin m → BitString k) → _)
      (Function.uncurry : (Fin m → BitString k) → _)
    have hfun : dlEq m k = fun x y => ombNorProd m k (Function.uncurry x + Function.uncurry y) :=
      funext fun x => funext fun y => (heq_curried (Function.uncurry x) (Function.uncurry y)).symm
    rwa [← hfun] at h2

/-- **Krause–Pudlák `NOR_k` fiber averaging**: averages the Hahn–Banach primal function `p` over
the `NOR_k` fibers to obtain `q w = ∑ T, c T * norPhi k T w` with `∑ |c T| ≤ 1`,
`0 ≤ signVal (omb m w) * q w ≤ 1`, and `1 / signRank (dlEq m k) - m / 2^k ≤ q 0`. -/
private theorem exists_nor_averaged_poly {m k : ℕ} (hk : 1 ≤ k) :
    ∃ (q : BitString m → ℝ) (c : Finset (Fin m) → ℝ),
      (∀ w, q w = ∑ T : Finset (Fin m), c T * norPhi k T w) ∧
      (∑ T : Finset (Fin m), |c T|) ≤ 1 ∧
      (∀ w, 0 ≤ signVal (omb m w) * q w ∧ signVal (omb m w) * q w ≤ 1) ∧
      1 / (signRank (dlEq m k) : ℝ) - (m : ℝ) / (2 : ℝ) ^ k ≤ q 0 := by
  classical
  obtain ⟨p, hpL1, hp_bounds, hp_corr⟩ := exists_fourierL1_primal_of_signRank (ombNorProd m k)
  rw [signRank_ombNorProd_eq_dlEq] at hp_corr
  let fib (w : BitString m) : Finset (Fin m → BitString k) :=
    Fintype.piFinset fun i : Fin m => norFiber k (w i)
  have hfib_card (w : BitString m) : (#(fib w) : ℝ) = ∏ i : Fin m, (#(norFiber k (w i)) : ℝ) := by
    simp only [fib, Fintype.card_piFinset, Nat.cast_prod]
  have hfib_pos (w : BitString m) : (0 : ℝ) < (#(fib w) : ℝ) := by
    rw [hfib_card]
    refine Finset.prod_pos fun i _ => ?_
    rw [card_norFiber]
    cases w i with
    | true => norm_num
    | false =>
      have : 2 ≤ 2 ^ k := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk
      exact_mod_cast (by omega : 0 < 2 ^ k - 1)
  let q : BitString m → ℝ := fun w => (∑ z ∈ fib w, p (Function.uncurry z)) / (#(fib w) : ℝ)
  let c : Finset (Fin m) → ℝ := fun T =>
    ∑ S : Finset (Fin m × Fin k) with blockSupp S = T, fourierCoeff p S
  have hq_exp (w : BitString m) : q w = ∑ T : Finset (Fin m), c T * norPhi k T w := by
    have hsub : (∑ z ∈ fib w, p (Function.uncurry z)) =
        ∑ S : Finset (Fin m × Fin k),
          fourierCoeff p S * ∑ z ∈ fib w, chi ℝ S (Function.uncurry z) := by
      have hexp (z : Fin m → BitString k) : p (Function.uncurry z) =
          ∑ S : Finset (Fin m × Fin k), fourierCoeff p S * chi ℝ S (Function.uncurry z) :=
        (sum_fourierCoeff_mul_chi p (Function.uncurry z)).symm
      simp only [hexp]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    dsimp only [q]
    rw [hsub, Finset.sum_div]
    simp_rw [mul_div_assoc, hfib_card w]
    dsimp only [fib]
    simp_rw [avg_chi_piFinset hk _ w]
    rw [← Finset.sum_fiberwise_of_maps_to (g := blockSupp)
      (fun _ _ => mem_univ _) (fun S => fourierCoeff p S * norPhi k (blockSupp S) w)]
    refine sum_congr rfl fun T _ => ?_
    dsimp only [c]
    rw [Finset.sum_mul]
    exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
  have hc_L1 : (∑ T : Finset (Fin m), |c T|) ≤ 1 :=
    (sum_le_sum fun T _ => Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).trans_le hpL1
  have hfib_eval (w : BitString m) {z : Fin m → BitString k} (hz : z ∈ fib w) :
      ombNorProd m k (Function.uncurry z) = omb m w := by
    unfold ombNorProd
    congr 1
    funext i
    have hzi : z i ∈ norFiber k (w i) := Fintype.mem_piFinset.mp hz i
    cases hw : w i with
    | true =>
      simp only [hw, norFiber, ite_true, mem_singleton] at hzi
      exact decide_eq_true fun j => by
        change z i j = false
        rw [hzi]
        rfl
    | false =>
      simp only [hw, norFiber, Bool.false_eq_true, ite_false, mem_erase] at hzi
      exact decide_eq_false fun hall => hzi.1 (funext hall)
  have hq_bounds (w : BitString m) : 0 ≤ signVal (omb m w) * q w ∧ signVal (omb m w) * q w ≤ 1 := by
    have hrew : signVal (omb m w) * q w =
        (∑ z ∈ fib w, signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) /
          (#(fib w) : ℝ) := by
      dsimp only [q]
      rw [mul_div_assoc', Finset.mul_sum]
      exact congrArg (· / _) (sum_congr rfl fun z hz => by rw [hfib_eval w hz])
    rw [hrew]
    exact ⟨div_nonneg (sum_nonneg fun z _ => (hp_bounds _).1) (hfib_pos w).le,
      (div_le_one (hfib_pos w)).mpr <| (sum_le_sum fun z _ => (hp_bounds _).2).trans_eq
        (by simp only [sum_const, nsmul_eq_mul, mul_one])⟩
  have hq0_lb : 1 / (signRank (dlEq m k) : ℝ) - (m : ℝ) / (2 : ℝ) ^ k ≤ q 0 := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have htot_pos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ m := by positivity
    have hcard_tot : (Fintype.card (Fin m × Fin k → Bool) : ℝ) = ((2 : ℝ) ^ k) ^ m := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_comm, pow_mul]
      norm_cast
    have hfib0_card : (#(fib 0) : ℝ) = ((2 : ℝ) ^ k - 1) ^ m := by
      rw [hfib_card 0]
      have h1 (i : Fin m) : (#(norFiber k ((0 : BitString m) i)) : ℝ) = (2 : ℝ) ^ k - 1 := by
        have hc : #(norFiber k false) = 2 ^ k - 1 := by
          simpa only [Bool.false_eq_true, ite_false] using card_norFiber k false
        change (#(norFiber k false) : ℝ) = _
        rw [hc, Nat.cast_sub Nat.one_le_two_pow]
        norm_cast
      simp only [h1, prod_const, card_univ, Fintype.card_fin]
    have hgood : (∑ z ∈ fib 0,
        signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) =
        ((2 : ℝ) ^ k - 1) ^ m * q 0 := by
      rw [sum_congr rfl fun z hz => by rw [hfib_eval 0 hz, omb_zero, signVal_false, one_mul]]
      dsimp only [q]
      rw [hfib0_card]
      exact (mul_div_cancel₀ _ (by rw [← hfib0_card]; exact (hfib_pos 0).ne')).symm
    have hbad : (∑ z ∈ univ \ fib 0,
        signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) ≤
        ((2 : ℝ) ^ k) ^ m - ((2 : ℝ) ^ k - 1) ^ m := by
      refine (sum_le_sum fun z _ => (hp_bounds _).2).trans_eq ?_
      rw [sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ _), hfib0_card, Fintype.card_fun, BitString.card,
        Fintype.card_fin]
      norm_cast
    rw [Fintype.expect_eq_sum_div_card, hcard_tot,
      ← ((Equiv.curry (Fin m) (Fin k) Bool).symm.sum_comp _)] at hp_corr
    simp only [Equiv.curry_symm_apply] at hp_corr
    rw [← Finset.sum_sdiff (subset_univ (fib 0)), add_comm, hgood] at hp_corr
    have hstep : 1 / (signRank (dlEq m k) : ℝ) ≤
        (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ m * q 0 +
          (1 - (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ m) := by
      refine hp_corr.trans <|
        (div_le_div_of_nonneg_right (add_le_add le_rfl hbad) htot_pos.le).trans_eq ?_
      rw [div_pow]
      field_simp [htot_pos.ne']
    have hratio_le1 : (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ m ≤ 1 :=
      pow_le_one₀ (div_nonneg (two_pow_sub_one_pos hk).le h2k_pos.le)
        ((div_le_one h2k_pos).mpr (by linarith))
    have hbern := bernoulli_one_sub_pow (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k)
      (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) h2k_pos.le) m
    rw [show 1 - 1 / (2 : ℝ) ^ k = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k by
      field_simp [h2k_pos.ne']] at hbern
    have hq0_nn : 0 ≤ q 0 := by simpa only [omb_zero, signVal_false, one_mul] using (hq_bounds 0).1
    have hm_div : (m : ℝ) * (1 / (2 : ℝ) ^ k) = (m : ℝ) / (2 : ℝ) ^ k := by ring
    nlinarith
  exact ⟨q, c, hq_exp, hc_L1, hq_bounds, hq0_lb⟩

/-! #### Deterministic-`OMB` pair restriction and `2^{Ω(n^{1/4})}` sign-rank lower bound -/

/-- Pair-restriction slot `4 * j + 2 * b + (j % 2)` in `Fin (4 * m')`: preserves block order and
index parity identically for both `b = false` and `b = true`. -/
private def pairSlot (m' : ℕ) (j : Fin m') (b : Bool) : Fin (4 * m') :=
  ⟨4 * j.val + 2 * b.toNat + j.val % 2, by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

private theorem pairSlot_div_four (m' : ℕ) (j : Fin m') (b : Bool) :
    (pairSlot m' j b).val / 4 = j.val := by
  dsimp only [pairSlot]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem pairSlot_mod_two (m' : ℕ) (j : Fin m') (b : Bool) :
    (pairSlot m' j b).val % 2 = j.val % 2 := by
  dsimp only [pairSlot]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem pairSlot_lt_of_lt {m' : ℕ} {j₁ j₂ : Fin m'} (h : j₁ < j₂) (b₁ b₂ : Bool) :
    pairSlot m' j₁ b₁ < pairSlot m' j₂ b₂ := by
  rw [Fin.lt_def]
  dsimp only [pairSlot]
  have hlt : j₁.val < j₂.val := h
  cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem pairSlot_inj {m' : ℕ} {j₁ j₂ : Fin m'} {b₁ b₂ : Bool}
    (h : pairSlot m' j₁ b₁ = pairSlot m' j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ := by
  have hval := congrArg Fin.val h
  have hj : j₁ = j₂ := Fin.ext (by
    have := congrArg (· / 4) hval
    simpa only [pairSlot_div_four] using this)
  subst hj
  dsimp only [pairSlot] at hval
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] at hval <;>
      first | rfl | omega
  exact ⟨rfl, hb⟩

/-- Pair-restriction embedding `u ↦ pairEmbed m' π u` from `BitString m'` into `BitString (4 * m')`,
placing bit `u j` at slot `pairSlot m' j (π j)` and setting all other coordinates to `false`. -/
private def pairEmbed (m' : ℕ) (π u : BitString m') (i : Fin (4 * m')) : Bool :=
  let j : Fin m' := ⟨i.val / 4, by omega⟩
  if pairSlot m' j (π j) = i then u j else false

private theorem pairEmbed_slot (m' : ℕ) (π u : BitString m') (j : Fin m') :
    pairEmbed m' π u (pairSlot m' j (π j)) = u j := by
  dsimp only [pairEmbed]
  have hj : (⟨(pairSlot m' j (π j)).val / 4, by omega⟩ : Fin m') = j :=
    Fin.ext (pairSlot_div_four m' j (π j))
  simp only [hj, ite_true]

private theorem pairEmbed_zero (m' : ℕ) (π : BitString m') : pairEmbed m' π 0 = 0 := by
  funext i
  dsimp only [pairEmbed]
  split_ifs <;> rfl

/-- For every choice `π : BitString m'`, the pair-restriction embedding preserves `OMB` exactly. -/
private theorem omb_pairEmbed (m' : ℕ) (π u : BitString m') :
    omb (4 * m') (pairEmbed m' π u) = omb m' u := by
  rw [Bool.eq_iff_iff, omb_eq_true_iff, omb_eq_true_iff]
  constructor
  · rintro ⟨h, htrue, hmod, hmax⟩
    let j : Fin m' := ⟨h.val / 4, by omega⟩
    have hslot : pairSlot m' j (π j) = h := by
      dsimp only [pairEmbed] at htrue
      by_contra hne
      simp only [j, hne, ite_false] at htrue
      exact Bool.false_ne_true htrue
    have huj : u j = true := by
      rw [← pairEmbed_slot m' π u j, hslot]
      exact htrue
    refine ⟨j, huj, ?_, fun j' hj' => ?_⟩
    · have := pairSlot_mod_two m' j (π j)
      rw [hslot] at this
      omega
    · have hlt : h < pairSlot m' j' (π j') := by
        rw [← hslot]
        exact pairSlot_lt_of_lt hj' (π j) (π j')
      rw [← pairEmbed_slot m' π u j']
      exact hmax _ hlt
  · rintro ⟨j, huj, hmod, hmax⟩
    refine ⟨pairSlot m' j (π j), ?_, ?_, fun i hi => ?_⟩
    · rw [pairEmbed_slot, huj]
    · rw [pairSlot_mod_two]; exact hmod
    · dsimp only [pairEmbed]
      split_ifs with hslot
      · let j' : Fin m' := ⟨i.val / 4, by omega⟩
        have hlt : j < j' := by
          by_contra hle
          rcases lt_or_eq_of_le (not_lt.mp hle) with hjlt | hjeq
          · have : i < pairSlot m' j (π j) := by
              rw [← hslot]; exact pairSlot_lt_of_lt hjlt (π j') (π j)
            exact not_lt.mpr hi.le this
          · have : i = pairSlot m' j (π j) := by
              rw [← hslot]
              exact congrArg (fun a : Fin m' => pairSlot m' a (π a)) hjeq
            exact ne_of_gt hi this
        exact hmax j' hlt
      · rfl

/-- Predicate that a monomial support `T ⊆ Fin (4 * m')` survives the pair restriction `π`. -/
private abbrev pairSurvives (m' : ℕ) (π : BitString m') (T : Finset (Fin (4 * m'))) : Prop :=
  ∀ i ∈ T, pairSlot m' ⟨i.val / 4, by omega⟩ (π ⟨i.val / 4, by omega⟩) = i

private theorem monomial_pairEmbed_eq_zero_of_not_survives {m' : ℕ} {π : BitString m'}
    {T : Finset (Fin (4 * m'))} (hnot : ¬ pairSurvives m' π T) (u : BitString m') :
    monomial ℝ T (pairEmbed m' π u) = 0 := by
  unfold pairSurvives at hnot
  push Not at hnot
  obtain ⟨i, hiT, hne⟩ := hnot
  rw [monomial_apply, ite_eq_right]
  intro hall
  have htrue := hall i hiT
  dsimp only [pairEmbed] at htrue
  simp only [hne, ite_false] at htrue
  exact Bool.false_ne_true htrue

private theorem monomial_pairEmbed_mem_lowDegree {m' d : ℕ} (π : BitString m')
    {T : Finset (Fin (4 * m'))} (hT : #T ≤ d) :
    (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) ∈ lowDegree ℝ (Fin m') d := by
  classical
  by_cases hs : pairSurvives m' π T
  · let J : Finset (Fin m') := T.image fun i => ⟨i.val / 4, by omega⟩
    have hcard : #J ≤ d := Finset.card_image_le.trans hT
    have heq : (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) = monomial ℝ J := by
      funext u
      rw [monomial_apply, monomial_apply]
      congr 1
      rw [propext_iff]
      constructor
      · intro h j hj
        obtain ⟨i, hiT, rfl⟩ := mem_image.mp hj
        have htrue := h i hiT
        have hslot := hs i hiT
        rw [← pairEmbed_slot m' π u ⟨i.val / 4, by omega⟩, hslot]
        exact htrue
      · intro h i hiT
        have hslot := hs i hiT
        have hj : (⟨i.val / 4, by omega⟩ : Fin m') ∈ J := mem_image.mpr ⟨i, hiT, rfl⟩
        rw [← hslot, pairEmbed_slot]
        exact h _ hj
    rw [heq]
    exact monomial_mem_lowDegree hcard
  · have heq : (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) = 0 :=
      funext fun u => monomial_pairEmbed_eq_zero_of_not_survives hs u
    rw [heq]
    exact Submodule.zero_mem _

private theorem card_filter_pairSurvives_le (m' : ℕ) (T : Finset (Fin (4 * m'))) :
    (#(univ.filter fun π : BitString m' => pairSurvives m' π T) : ℝ) ≤
      (2 : ℝ) ^ m' * (1 / 2 : ℝ) ^ #T := by
  classical
  by_cases hex : ∃ π₀ : BitString m', pairSurvives m' π₀ T
  · obtain ⟨π₀, hπ₀⟩ := hex
    let proj : Fin (4 * m') → Fin m' := fun i => ⟨i.val / 4, by omega⟩
    let J : Finset (Fin m') := T.image proj
    have hinjOn : Set.InjOn proj (T : Set (Fin (4 * m'))) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 := hπ₀ i₁ hi₁
      have h2 := hπ₀ i₂ hi₂
      change pairSlot m' (proj i₁) (π₀ (proj i₁)) = i₁ at h1
      change pairSlot m' (proj i₂) (π₀ (proj i₂)) = i₂ at h2
      rw [← h1, ← h2, heq]
    have hJ_card : #J = #T := Finset.card_image_of_injOn hinjOn
    have hJ_le : #J ≤ m' := (Finset.card_le_univ J).trans_eq (Fintype.card_fin m')
    let S : Finset (BitString m') := univ.filter fun π : BitString m' => pairSurvives m' π T
    have hagree (π : BitString m') (hπ : π ∈ S) (j : Fin m') (hj : j ∈ J) : π j = π₀ j := by
      obtain ⟨i, hiT, rfl⟩ := mem_image.mp hj
      have h1 := (mem_filter.mp hπ).2 i hiT
      have h2 := hπ₀ i hiT
      exact (pairSlot_inj (h1.trans h2.symm)).2
    have hcard_le : #S ≤ 2 ^ (m' - #J) := by
      let rest : Finset (Fin m') := univ \ J
      have hrest_card : #rest = m' - #J := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let restrict : BitString m' → (rest → Bool) := fun π j => π j.val
      have hcard_inj : #S ≤ #(univ : Finset (rest → Bool)) := by
        refine Finset.card_le_card_of_injOn restrict (fun _ _ => mem_univ _) ?_
        intro π₁ hπ₁ π₂ hπ₂ heq
        funext j
        by_cases hj : j ∈ J
        · rw [hagree π₁ hπ₁ j hj, hagree π₂ hπ₂ j hj]
        · exact congrFun heq ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩
      simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        hrest_card] using hcard_inj
    have hnat : #S * 2 ^ #T ≤ 2 ^ m' := by
      calc #S * 2 ^ #T ≤ 2 ^ (m' - #J) * 2 ^ #J := by
            rw [← hJ_card]; exact Nat.mul_le_mul_right _ hcard_le
        _ = 2 ^ m' := by rw [← pow_add, Nat.sub_add_cancel hJ_le]
    have hreal : (#S : ℝ) * (2 : ℝ) ^ #T ≤ (2 : ℝ) ^ m' := by exact_mod_cast hnat
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ #T := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
    exact hreal
  · have hempty : (univ.filter fun π : BitString m' => pairSurvives m' π T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _ hsurv
      exact hex ⟨π, hsurv⟩
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

/-- Explicit block count `m = 8 * (t + 3) * (12 * (t + 5) ^ 2 + 1) = Θ(t^3)` for `DL-EQ`. -/
@[expose] def dlEqBlocks (t : ℕ) : ℕ :=
  8 * (t + 3) * (12 * (t + 5) ^ 2 + 1)

/-- Explicit Equality block width `k = t + Nat.clog 2 (dlEqBlocks t + 1) + 6 = Θ(t)` for `DL-EQ`. -/
@[expose] def dlEqWidth (t : ℕ) : ℕ :=
  t + Nat.clog 2 (dlEqBlocks t + 1) + 6

/-- Total flat input bit-length `2 * dlEqBlocks t * dlEqWidth t = Θ(t^4)` for `DL-EQ`. -/
@[expose] def dlEqTotalLen (t : ℕ) : ℕ :=
  dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t

/-- Core parameter-decoupled `2^t < signRank (dlEq (4 * m') k)` step avoiding `Fin` casts. -/
private theorem two_pow_lt_signRank_dlEq_of_params {t d r m' k : ℕ}
    (hd : d = t + 5) (hr : r = t + 3) (hm' : m' = 2 * r * (12 * d ^ 2 + 1))
    (hk : k = t + Nat.clog 2 (4 * m' + 1) + 6) :
    2 ^ t < signRank (dlEq (4 * m') k) := by
  classical
  have hk1 : 1 ≤ k := by omega
  by_contra hle
  push Not at hle
  let R : ℝ := (signRank (dlEq (4 * m') k) : ℝ)
  have hR_pos : 0 < R := by
    dsimp only [R]
    exact_mod_cast signRank_pos (dlEq (4 * m') k)
  have hinvR_ge : 1 / (2 : ℝ) ^ t ≤ 1 / R :=
    one_div_le_one_div_of_le hR_pos (by dsimp only [R]; exact_mod_cast hle)
  obtain ⟨q, c, hq_exp, hc_L1, hq_bounds, hq_zero⟩ :=
    exists_nor_averaged_poly (m := 4 * m') hk1
  have hq_abs (w : BitString (4 * m')) : |q w| ≤ 1 := by
    have h : |signVal (omb (4 * m') w) * q w| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hq_bounds w).1], (hq_bounds w).2⟩
    rwa [abs_mul, abs_signVal, one_mul] at h
  let Q : BitString (4 * m') → ℝ := fun w => ∑ T : Finset (Fin (4 * m')), c T * monomial ℝ T w
  have hqQ (w : BitString (4 * m')) : |q w - Q w| ≤ 1 / ((2 : ℝ) ^ k - 1) := by
    rw [hq_exp w]
    dsimp only [Q]
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun T _ => by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_norPhi_sub_monomial_le hk1 T w) (abs_nonneg _)).trans <|
      (Finset.sum_mul _ _ _).symm.trans_le <|
        (mul_le_mul_of_nonneg_right hc_L1
          (div_nonneg zero_le_one (two_pow_sub_one_pos hk1).le)).trans_eq
          (one_mul _)
  let tailW (π : BitString m') : ℝ :=
    ∑ T : Finset (Fin (4 * m')) with d < #T, if pairSurvives m' π T then |c T| else 0
  have htail_sum : (∑ π : BitString m', tailW π) ≤ (1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m' := by
    calc (∑ π : BitString m', tailW π)
        = ∑ T : Finset (Fin (4 * m')) with d < #T,
            (#(univ.filter fun π : BitString m' => pairSurvives m' π T) : ℝ) * |c T| := by
          dsimp only [tailW]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun T _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T : Finset (Fin (4 * m')) with d < #T,
            ((2 : ℝ) ^ m' * (1 / 2 : ℝ) ^ (d + 1)) * |c T| :=
          sum_le_sum fun T hT => mul_le_mul_of_nonneg_right
            ((card_filter_pairSurvives_le m' T).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hT).2)
              (by positivity))) (abs_nonneg _)
      _ = ((1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m') *
            ∑ T : Finset (Fin (4 * m')) with d < #T, |c T| := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ (1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m' :=
          (mul_le_mul_of_nonneg_left
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans hc_L1)
            (by positivity)).trans_eq (mul_one _)
  obtain ⟨π, -, hπ_tail⟩ := Finset.exists_le_of_sum_le (f := tailW)
    (g := fun _ => (1 / 2 : ℝ) ^ (d + 1)) univ_nonempty <| by
      refine htail_sum.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_comm]
  let P : BitString m' → ℝ := fun u =>
    ∑ T : Finset (Fin (4 * m')) with #T ≤ d, c T * monomial ℝ T (pairEmbed m' π u)
  have hP_deg : P ∈ lowDegree ℝ (Fin m') d := by
    rw [show P = ∑ T : Finset (Fin (4 * m')) with #T ≤ d,
        c T • (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) from
      funext fun u => by simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun T hT =>
      Submodule.smul_mem _ (c T) (monomial_pairEmbed_mem_lowDegree π (mem_filter.mp hT).2)
  have hQP (u : BitString m') : |Q (pairEmbed m' π u) - P u| ≤ (1 / 2 : ℝ) ^ (d + 1) := by
    dsimp only [Q, P]
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (4 * m'))))
      (fun T => #T ≤ d), add_sub_cancel_left]
    have hfilt : (univ.filter fun T : Finset (Fin (4 * m')) => ¬ #T ≤ d) =
        univ.filter fun T : Finset (Fin (4 * m')) => d < #T := by
      ext T
      simp only [mem_filter, mem_univ, true_and, not_le]
    rw [hfilt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun T _ => ?_).trans hπ_tail
    by_cases hs : pairSurvives m' π T
    · rw [ite_eq_left hs, abs_mul]
      have hmon : |monomial ℝ T (pairEmbed m' π u)| ≤ 1 := by
        rw [monomial_apply]
        split_ifs <;> norm_num
      nlinarith [abs_nonneg (c T)]
    · rw [ite_eq_right hs, monomial_pairEmbed_eq_zero_of_not_survives hs u, mul_zero, abs_zero]
  set ε : ℝ := 1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (d + 1)
  have hε_nn : 0 ≤ ε :=
    add_nonneg (div_nonneg zero_le_one (two_pow_sub_one_pos hk1).le) (by positivity)
  have hqP (u : BitString m') : |q (pairEmbed m' π u) - P u| ≤ ε :=
    (abs_sub_le _ (Q (pairEmbed m' π u)) _).trans (add_le_add (hqQ _) (hQP u))
  have hP_M (u : BitString m') : |P u| ≤ 1 + ε := by
    have := abs_sub_abs_le_abs_sub (P u) (q (pairEmbed m' π u))
    rw [abs_sub_comm] at this
    linarith [hq_abs (pairEmbed m' π u), hqP u]
  have hP_sign (u : BitString m') : -ε ≤ signVal (omb m' u) * P u := by
    have hq_nn : 0 ≤ signVal (omb m' u) * q (pairEmbed m' π u) :=
      omb_pairEmbed m' π u ▸ (hq_bounds (pairEmbed m' π u)).1
    have hdiff : |signVal (omb m' u) * (q (pairEmbed m' π u) - P u)| ≤ ε := by
      rw [abs_mul, abs_signVal, one_mul]
      exact hqP u
    linarith [(abs_le.mp hdiff).2]
  have hP_0 : 1 / R - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k - ε ≤ P 0 := by
    have h0 := hqP 0
    rw [pairEmbed_zero] at h0
    linarith [(abs_le.mp h0).2, hq_zero]
  have hbeigel := beigel_omb_noisy_bound hP_deg hε_nn hP_M hP_sign hP_0 hm'.ge
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hm_div : ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 1 / (64 * (2 : ℝ) ^ t) := by
    have hclog := Nat.le_pow_clog one_lt_two (4 * m' + 1)
    have hpow_nat : 64 * (4 * m') * 2 ^ t ≤ 2 ^ k := by
      rw [hk, pow_add, pow_add, show 2 ^ 6 = 64 by decide]
      nlinarith
    have hpow_real : 64 * ((4 * m' : ℕ) : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ k := by
      exact_mod_cast hpow_nat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hinv2k : 1 / ((2 : ℝ) ^ k - 1) ≤ 1 / (32 * (2 : ℝ) ^ t) := by
    have hpow_nat : 32 * 2 ^ t + 1 ≤ 2 ^ k := by
      have h1 : 2 ^ (t + 6) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_add, show 2 ^ 6 = 64 by decide] at h1
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [show 32 * (2 : ℝ) ^ t + 1 ≤ (2 : ℝ) ^ k by exact_mod_cast hpow_nat])
  have hinv2d : (1 / 2 : ℝ) ^ (d + 1) = 1 / (64 * (2 : ℝ) ^ t) := by
    rw [show d + 1 = t + 6 by omega, one_div, inv_pow, pow_add, show (2 : ℝ) ^ 6 = 64 by norm_num,
      mul_comm, one_div]
  have hε_le : ε ≤ 3 / (64 * (2 : ℝ) ^ t) := by
    dsimp only [ε]
    rw [hinv2d]
    have h1 : 1 / (32 * (2 : ℝ) ^ t) = 2 / (64 * (2 : ℝ) ^ t) := by ring
    have h2 : 2 / (64 * (2 : ℝ) ^ t) + 1 / (64 * (2 : ℝ) ^ t) = 3 / (64 * (2 : ℝ) ^ t) := by ring
    linarith
  have hε_le1 : ε ≤ 1 := hε_le.trans <| (div_le_one (by positivity)).mpr <| by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := t)]
  have h2r : (2 : ℝ) ^ r = 8 * (2 : ℝ) ^ t := by
    rw [hr, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num, mul_comm]
  have hmargin : 1 / (2 * (2 : ℝ) ^ t) ≤ 1 / R - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k - ε - 3 * ε := by
    have h1 : 1 / (2 * (2 : ℝ) ^ t) = 32 / (64 * (2 : ℝ) ^ t) := by ring
    have h2 : 1 / (2 : ℝ) ^ t = 64 / (64 * (2 : ℝ) ^ t) := by ring
    have h3 : (32 : ℝ) / (64 * (2 : ℝ) ^ t) ≤ 51 / (64 * (2 : ℝ) ^ t) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h4 : (64 : ℝ) / (64 * (2 : ℝ) ^ t) - 1 / (64 * (2 : ℝ) ^ t) -
        4 * (3 / (64 * (2 : ℝ) ^ t)) = 51 / (64 * (2 : ℝ) ^ t) := by ring
    linarith
  have hlhs : 4 ≤ (2 : ℝ) ^ r * (1 / R - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k - ε - 3 * ε) := by
    rw [h2r]
    exact (by field_simp [h2t_pos.ne']; ring :
      (4 : ℝ) = (8 * (2 : ℝ) ^ t) * (1 / (2 * (2 : ℝ) ^ t))).trans_le
        (mul_le_mul_of_nonneg_left hmargin (by positivity))
  linarith

/-- **Chattopadhyay–Mande (FOCS 2018) `2^{Ω(n^{1/4})}` sign-rank lower bound on `DL-EQ`**
[ChattopadhyayMande2018]: for every `t : ℕ`,
`2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t))` (on `dlEqTotalLen t = Θ(t^4)` input bits).
Combines robust Forster XOR duality (`exists_fourierL1_primal_of_signRank`), Krause–Pudlák
`NOR_k` fiber averaging (`exists_nor_averaged_poly`), conjunction-basis approximation
(`abs_norPhi_sub_monomial_le`), deterministic-`OMB` pair restriction (`omb_pairEmbed`,
`card_filter_pairSurvives_le`), and our noisy Beigel jump bound (`beigel_omb_noisy_bound`). -/
theorem two_pow_lt_signRank_dlEq (t : ℕ) :
    2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t)) := by
  have hm_eq : dlEqBlocks t = 4 * (2 * (t + 3) * (12 * (t + 5) ^ 2 + 1)) := by
    unfold dlEqBlocks; ring
  have hk_eq : dlEqWidth t =
      t + Nat.clog 2 (4 * (2 * (t + 3) * (12 * (t + 5) ^ 2 + 1)) + 1) + 6 := by
    unfold dlEqWidth; rw [hm_eq]
  rw [hm_eq]
  exact two_pow_lt_signRank_dlEq_of_params rfl rfl rfl hk_eq

/-! #### Language separation `ThrOfPolyThrClass ⊂ RealThrDepth 2` and unified hierarchy -/

private theorem dlEqBlocks_strictMono : StrictMono dlEqBlocks := by
  intro a b hab
  unfold dlEqBlocks
  have h1 : a + 3 < b + 3 := by omega
  have h2 : 12 * (a + 5) ^ 2 + 1 < 12 * (b + 5) ^ 2 + 1 := by nlinarith
  have h3 : 8 * (a + 3) < 8 * (b + 3) := by omega
  exact Nat.mul_lt_mul_of_lt_of_lt h3 h2

private theorem dlEqWidth_strictMono : StrictMono dlEqWidth := by
  intro a b hab
  unfold dlEqWidth
  have hclog : Nat.clog 2 (dlEqBlocks a + 1) ≤ Nat.clog 2 (dlEqBlocks b + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (dlEqBlocks_strictMono hab).le 1)
  omega

private theorem dlEqTotalLen_strictMono : StrictMono dlEqTotalLen := by
  intro a b hab
  unfold dlEqTotalLen
  have h1 : dlEqBlocks a < dlEqBlocks b := dlEqBlocks_strictMono hab
  have h2 : dlEqWidth a < dlEqWidth b := dlEqWidth_strictMono hab
  have h3 : dlEqBlocks a * dlEqWidth a < dlEqBlocks b * dlEqWidth b :=
    Nat.mul_lt_mul_of_lt_of_lt h1 h2
  omega

/-- Padded `DL-EQ` slice on length `n` (active at `n = dlEqTotalLen t`, else `false`). -/
@[expose] noncomputable def dlEqSlice (n : ℕ) (z : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ t : ℕ, dlEqTotalLen t = n then
    dlEqFlat (dlEqBlocks (Nat.find h)) (dlEqWidth (Nat.find h))
      (fun i => z (Fin.cast (Nat.find_spec h) i))
  else false

/-- The padded `DL-EQ` language on `List Bool`. -/
@[expose] noncomputable def dlEqLang : Language Bool :=
  Language.ofSlices dlEqSlice

private theorem dlEqSlice_at (t : ℕ) (z : BitString (dlEqTotalLen t)) :
    dlEqSlice (dlEqTotalLen t) z = dlEqFlat (dlEqBlocks t) (dlEqWidth t) z := by
  classical
  have hex : ∃ t' : ℕ, dlEqTotalLen t' = dlEqTotalLen t := ⟨t, rfl⟩
  simp only [dlEqSlice, hex, ↓reduceDIte]
  have heq : Nat.find hex = t := dlEqTotalLen_strictMono.injective (Nat.find_spec hex)
  generalize_proofs hspec
  revert hspec
  rw [heq]
  intro hspec
  rfl

/-- **`dlEqLang ∈ ConstDepthAt WeightedThreshold.interpretation 2`**: computed by linear-size
depth-2 real threshold circuits (`2 * m + 1 ≤ n + 1` gates). -/
theorem dlEqLang_mem_realThrDepth_two :
    (dlEqLang : Language Bool) ∈ ConstDepthAt WeightedThreshold.interpretation 2 := by
  classical
  refine ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩
  have hcomp (C : Circuit WeightedThreshold.signature n 1)
      (hC : ∀ x : BitString n, C.eval interpretation x 0 = dlEqSlice n x) :
      C.Computes interpretation (single (dlEqLang.slice n)) := fun x => funext fun o => by
    rw [Subsingleton.elim o 0, single_apply]
    change C.eval interpretation x 0 =
      decide (List.ofFn x ∈ (Language.ofSlices dlEqSlice : Language Bool))
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_ofSlices_ofFn, hC x]
  by_cases h : ∃ t : ℕ, dlEqTotalLen t = n
  · let t := Nat.find h
    have hspec : dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t = n := Nat.find_spec h
    obtain ⟨D, heval, hdepth, hsize⟩ := exists_depthTwo_dlEq (dlEqBlocks t) (dlEqWidth t)
    let inWire : Circuit WeightedThreshold.signature n
        (dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t) :=
      Circuit.wiring WeightedThreshold.signature fun i => Fin.cast hspec i
    let D' : Circuit WeightedThreshold.signature n 1 := D.comp inWire
    refine ⟨D', hcomp D' fun x => ?_, ?_, ?_⟩
    · simp only [dlEqSlice, h, ↓reduceDIte, D', inWire, Circuit.eval_comp, Circuit.eval_wiring,
        heval]
      rfl
    · refine (Circuit.depth_comp_le D inWire).trans ?_
      have hw : inWire.depth = 0 := Circuit.depth_wiring _
      omega
    · dsimp only [D', inWire]
      rw [Circuit.size_comp, Circuit.size_wiring, zero_add, hsize]
      have hk1 : 1 ≤ dlEqWidth t := by unfold dlEqWidth; omega
      have : dlEqBlocks t ≤ dlEqBlocks t * dlEqWidth t := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · let top0 : Op := ⟨0, Fin.elim0, 1⟩
    let D0 : Circuit WeightedThreshold.signature n 1 :=
      Circuit.oneGate (σ := WeightedThreshold.signature) top0 Fin.elim0
    refine ⟨D0, hcomp D0 fun x => ?_, by rw [Circuit.depth_oneGate]; omega,
      by rw [Circuit.size_oneGate]; exact Nat.le_add_left 1 n⟩
    simp only [dlEqSlice, h, ↓reduceDIte, D0, Circuit.eval_oneGate, interpretation_eq_ltfEval,
      ltfEval, top0, univ_eq_empty, sum_empty]
    norm_num

/-- **`dlEqLang ∉ ThrOfSymClass`** [ChattopadhyayMande2018]: any `THR_∞ ∘ SYM` family deciding
`dlEqLang` induces sign-rank at most `1 + gateCount * (maxBottomFanIn + 1)`, contradicting the
`2^{Ω(n^{1/4})}` sign-rank lower bound `two_pow_lt_signRank_dlEq`. -/
theorem dlEqLang_notMem_thrOfSymClass : (dlEqLang : Set (List Bool)) ∉ ThrOfSymClass := by
  rintro ⟨s, hs, hL⟩
  have hblocks_poly : PolynomiallyBounded dlEqBlocks := by
    unfold dlEqBlocks; fun_prop
  have hwidth_poly : PolynomiallyBounded dlEqWidth := by
    have hclog_le : ∀ t : ℕ, dlEqWidth t ≤ t + (dlEqBlocks t + 1) + 6 := fun t => by
      unfold dlEqWidth
      have hle : Nat.clog 2 (dlEqBlocks t + 1) ≤ dlEqBlocks t + 1 :=
        Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
      omega
    have hbound : PolynomiallyBounded (fun t => t + (dlEqBlocks t + 1) + 6) := by fun_prop
    exact hbound.mono (Filter.Eventually.of_forall hclog_le)
  have hlen_poly : PolynomiallyBounded dlEqTotalLen := by
    unfold dlEqTotalLen; fun_prop
  have hs_comp : PolynomiallyBounded (fun t => s (dlEqTotalLen t)) := hs.comp hlen_poly
  have hsr_poly : PolynomiallyBounded
      (fun t => 1 + s (dlEqTotalLen t) * (s (dlEqTotalLen t) + 1)) := by fun_prop
  obtain ⟨t, ht_lt⟩ := hsr_poly.eventually_lt_two_pow.exists
  obtain ⟨C, hg, hfan, heval⟩ := hL (dlEqTotalLen t)
  let m := dlEqBlocks t
  let k := dlEqWidth t
  have hcomp (x y : BitString (m * k)) :
      C.eval (Fin.append x y) = dlEqFlat m k (Fin.append x y) := by
    rw [Bool.eq_iff_iff, ← heval (Fin.append x y)]
    change List.ofFn (Fin.append x y) ∈ (Language.ofSlices dlEqSlice : Language Bool) ↔ _
    rw [mem_ofSlices_ofFn]
    change dlEqSlice (dlEqTotalLen t) (Fin.append x y) = true ↔ _
    rw [dlEqSlice_at t (Fin.append x y)]
  have hsr_ub : signRank (fun x y : BitString (m * k) => dlEqFlat m k (Fin.append x y)) ≤
      1 + C.gateCount * (C.maxBottomFanIn + 1) := by
    have hfun : (fun x y : BitString (m * k) => dlEqFlat m k (Fin.append x y)) =
        fun x y => C.eval (Fin.append x y) :=
      funext fun x => funext fun y => (hcomp x y).symm
    rw [hfun]
    refine (signRank_le_one_add_mul_thrOfSym C).trans ?_
    have hdiv : C.maxBottomFanIn / 2 ≤ C.maxBottomFanIn := Nat.div_le_self _ 2
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hdiv 1)) 1
  have hsr_eq : signRank (dlEq m k) ≤
      signRank (fun x y : BitString (m * k) => dlEqFlat m k (Fin.append x y)) := by
    let enc : (Fin m → BitString k) → BitString (m * k) :=
      fun x a => x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    have hcomap := signRank_comap_le
      (fun x y : BitString (m * k) => dlEqFlat m k (Fin.append x y)) enc enc
    have hfun : (fun x y : Fin m → BitString k =>
        dlEqFlat m k (Fin.append (enc x) (enc y))) = dlEq m k := by
      funext x y
      simp only [dlEqFlat, Fin.append_left, Fin.append_right, enc, Equiv.symm_apply_apply]
    rwa [hfun] at hcomap
  have hlb : 2 ^ t < signRank (dlEq m k) := two_pow_lt_signRank_dlEq t
  have hmono : 1 + C.gateCount * (C.maxBottomFanIn + 1) ≤
      1 + s (dlEqTotalLen t) * (s (dlEqTotalLen t) + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul hg (Nat.add_le_add_right hfan 1)) 1
  omega

/-- **`THR_∞ ∘ THR_∞ ⊄ THR_∞ ∘ SYM`** [ChattopadhyayMande2018]: `dlEqLang` lies in
`ConstDepthAt WeightedThreshold.interpretation 2` (linear size) but not in `ThrOfSymClass`. -/
theorem realThrDepth_two_not_subset_thrOfSymClass :
    ¬ (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) ⊆
        ThrOfSymClass :=
  fun h => dlEqLang_notMem_thrOfSymClass (h dlEqLang_mem_realThrDepth_two)

/-- **Strict inclusion `ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2`**
(`THR_∞ ∘ MAJ ⊊ THR_∞ ∘ THR_∞`) [ChattopadhyayMande2018]. -/
theorem thrOfPolyThrClass_ssubset_realThrDepth_two :
    ThrOfPolyThrClass ⊂
      (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) :=
  Set.ssubset_iff_subset_ne.mpr ⟨thrOfPolyThrClass_subset_realThrDepth_two, fun h =>
    dlEqLang_notMem_thrOfSymClass
      (thrOfPolyThrClass_subset_thrOfSymClass (h.symm ▸ dlEqLang_mem_realThrDepth_two))⟩

/-- **Complete unconditional depth-2 threshold weight hierarchy and `PP^{cc} ⊂ UPP^{cc}`**:
unifies the canonical depth-2 collapse (`MajDepth 2 = MajOfMajClass = MajOfThrClass`), the
Hansen–Podolskii exact-threshold collapse (`MajOfEthrClass = MajOfMajClass`,
`OrOfEmajClass ⊆ MajOfMajClass`), the Beigel / Buhrman–Vereshchagin–de Wolf / Sherstov strict
separation `MajOfThrClass ⊂ ThrOfPolyThrClass`, the Chattopadhyay–Mande strict separation
`ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2` (and
`¬ ConstDepthAt WeightedThreshold.interpretation 2 ⊆ ThrOfSymClass`), and the communication
separation `PP^{cc} ⊂ UPP^{cc}`
[BabaiFranklSimon1986], [GoldmannHastadRazborov1992], [Beigel1994], [Hofmeister1996],
[BuhrmanVereshchaginDeWolf2007], [Sherstov2007], [Sherstov2011PatternMatrix], [HansenPodolskii2010],
[ChattopadhyayMande2018]. -/
theorem depthTwoThresholdHierarchy :
    (MajDepth 2 : Set (Set (List Bool))) = MajOfMajClass ∧
    MajOfMajClass = MajOfThrClass ∧
    MajOfEthrClass = MajOfMajClass ∧
    OrOfEmajClass ⊆ MajOfMajClass ∧
    MajOfThrClass ⊂ ThrOfPolyThrClass ∧
    ThrOfPolyThrClass ⊆ ThrOfSymClass ∧
    ThrOfPolyThrClass ⊂
      (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) ∧
    ¬ (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) ⊆
        ThrOfSymClass ∧
    Communication.PPCC ⊂ Communication.UPPCC :=
  ⟨majDepth_two_eq_majOfMajClass,
   majOfThrClass_eq_majOfMajClass.symm,
   majOfEthrClass_eq_majOfMajClass,
   orOfEmajClass_subset_majOfMajClass,
   majOfThrClass_ssubset_thrOfPolyThrClass,
   thrOfPolyThrClass_subset_thrOfSymClass,
   thrOfPolyThrClass_ssubset_realThrDepth_two,
   realThrDepth_two_not_subset_thrOfSymClass,
   Communication.PPCC_ssubset_UPPCC⟩

end Cslib.Circuits.Boolean.WeightedThreshold

