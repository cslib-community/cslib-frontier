/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Computability.Circuit.Pointwise
import CslibFrontier.Foundations.Data.Finset.SumSubadd

/-!
# Gate-by-gate polynomial approximation of Boolean circuits

Shared pair-evaluation machinery for the approximation method of Razborov, Smolensky and Braverman
[Razborov1987], [Smolensky1987], [Braverman2010]. A program over an arbitrary signature `σ` is
evaluated on pairs `(BitString n → Bool) × (BitString n → R)` holding the true Boolean function
computed by each wire together with an `R`-valued approximant (`inputPair`,
`approxPairInterpretation`). Each gate's approximator `A op u` may depend on the true argument
functions `u` (for example, chosen by averaging against a distribution on `BitString n`), and is
applied to the incoming approximants.

## Main definitions

* `Cslib.Circuits.Boolean.inputPair`: circuit inputs as pairs of a bit and its `0`/`1` value in `R`.
* `Cslib.Circuits.Boolean.approxPairInterpretation`: pair interpretation running `I` on true
  functions and a gate approximator `A` on approximants.

## Main results

* `Cslib.Circuits.Boolean.fst_trace_approxPair`: the first component equals the true trace of `I`.
* `Cslib.Circuits.Boolean.snd_trace_approxPair_eq_of_forall_depth_le`: depth-filtered exactness of
  the approximant at any input where no gate of depth at most `D` errs on its true arguments.
* `Cslib.Circuits.Boolean.sum_snd_trace_approxPair_ne_le`: weighted error union bound over any
  nonnegative weight `μ : BitString n → W` (covering `ℕ` counting, `ℝ`, and `ℝ≥0∞` / `PMF`).
* `Cslib.Circuits.Boolean.card_snd_trace_approxPair_ne_mul_le`: counting specialization when every
  gate approximator satisfies `#err * M ≤ B`.
* `Cslib.Circuits.Boolean.snd_trace_approxPair_mem_lowDegree_with`,
  `Cslib.Circuits.Boolean.snd_trace_approxPair_mem_lowDegree`: per-level (with arbitrary gate
  costs) and uniform-factor degree bounds for the wire approximants.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
* [M. Braverman, *Polylogarithmic independence fools AC⁰ circuits*][Braverman2010]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString

variable {R : Type*} {σ : Signature} {n g : ℕ}

/-- The inputs as pairs: the input bit and its `0`/`1` value in `R`. -/
@[expose] def inputPair [Zero R] [One R] (i : Fin n) :
    (BitString n → Bool) × (BitString n → R) :=
  (fun x => x i, fun x => bitVal R (x i))

/-- The interpretation on pairs of a true function and an approximant: an operation applies `I` to
the true functions of its arguments, and the approximator `A op`, chosen according to these true
functions, to their approximants. -/
@[expose] def approxPairInterpretation (I : Interpretation σ Bool)
    (A : ∀ op : σ.Op, (BitString n → Fin (σ.Arity op) → Bool) → (Fin (σ.Arity op) → R) → R) :
    Interpretation σ ((BitString n → Bool) × (BitString n → R)) :=
  fun op args => (fun x => I op fun a => (args a).1 x,
    fun x => A op (fun x a => (args a).1 x) fun a => (args a).2 x)

section Exactness

variable [Zero R] [One R] (I : Interpretation σ Bool)
  (A : ∀ op : σ.Op, (BitString n → Fin (σ.Arity op) → Bool) → (Fin (σ.Arity op) → R) → R)

/-- The first component of the pair-evaluation trace is the true value computed by `P` under `I`. -/
theorem fst_trace_approxPair (P : Program σ n g) (w : Wire n g) (x : BitString n) :
    (P.trace (approxPairInterpretation I A) inputPair w).1 x = P.trace I x w :=
  (congrFun (congrFun (P.map_trace
    (⟨Prod.fst, fun _ _ => rfl⟩ :
      Homomorphism (approxPairInterpretation I A) (I.pointwise (BitString n)))
    inputPair) w) x).trans (P.trace_pointwise_apply _ _ w x)

/-- **Depth-filtered exactness**: if no gate of depth at most `D` errs on its true arguments at
`x`, then every wire of depth at most `D` has an exact approximant at `x`. -/
theorem snd_trace_approxPair_eq_of_forall_depth_le (P : Program σ n g) {D : ℕ} {x : BitString n}
    (hx : ∀ k : Fin g, P.depths k ≤ D →
      A (P.lines k).op (fun y a => P.trace I y ((P.lines k).wires a))
          (fun a => bitVal R (P.trace I x ((P.lines k).wires a))) =
        bitVal R (I (P.lines k).op fun a => P.trace I x ((P.lines k).wires a)))
    {w : Wire n g} (hw : P.wireDepths w ≤ D) :
    (P.trace (approxPairInterpretation I A) inputPair w).2 x = bitVal R (P.trace I x w) := by
  refine P.wire_induction (P := fun w => P.wireDepths w ≤ D →
    (P.trace (approxPairInterpretation I A) inputPair w).2 x = bitVal R (P.trace I x w))
    (fun _ _ => rfl) (fun k ih hk => ?_) w hw
  rw [Program.wireDepths_gateWire] at hk
  simp only [Program.trace_gate, approxPairInterpretation, fst_trace_approxPair]
  exact (congrArg _ (funext fun a =>
    ih a ((P.wireDepths_lines_lt k a).le.trans hk))).trans (hx k hk)

/-- **Weighted error union bound**: for any nonnegative weight `μ : BitString n → W`, the total
weight of inputs where a wire's approximant differs from its true value is at most the sum over all
gates of the weight of inputs where that gate's approximator errs on its true arguments. -/
theorem sum_snd_trace_approxPair_ne_le [DecidableEq R]
    {W : Type*} [AddCommMonoid W] [Preorder W] [AddLeftMono W]
    {μ : BitString n → W} (hμ : ∀ x, 0 ≤ μ x) (P : Program σ n g) (w : Wire n g) :
    ∑ x with (P.trace (approxPairInterpretation I A) inputPair w).2 x ≠
        bitVal R (P.trace I x w), μ x ≤
      ∑ k : Fin g, ∑ x with
        A (P.lines k).op (fun y a => P.trace I y ((P.lines k).wires a))
            (fun a => bitVal R (P.trace I x ((P.lines k).wires a))) ≠
          bitVal R (I (P.lines k).op fun a => P.trace I x ((P.lines k).wires a)), μ x := by
  let E (k : Fin g) : Finset (BitString n) :=
    {x | A (P.lines k).op (fun y a => P.trace I y ((P.lines k).wires a))
          (fun a => bitVal R (P.trace I x ((P.lines k).wires a))) ≠
        bitVal R (I (P.lines k).op fun a => P.trace I x ((P.lines k).wires a))}
  refine (sum_le_sum_of_subset_of_nonneg (t := univ.biUnion E) (fun x hx => ?_)
    fun x _ _ => hμ x).trans (sum_biUnion_le_of_nonneg univ E fun x _ => hμ x)
  by_contra hno
  simp only [mem_biUnion, mem_univ, true_and, not_exists, E, mem_filter, not_not] at hno
  exact (mem_filter.1 hx).2 (snd_trace_approxPair_eq_of_forall_depth_le I A P
    (fun k _ => hno k) le_rfl)

/-- **Counting error bound**: if each gate approximator errs on its true arguments on a set of size
at most `B / M` (written `#err * M ≤ B`), then the approximant of any wire in a `g`-gate program
satisfies `#err * M ≤ g * B`. -/
theorem card_snd_trace_approxPair_ne_mul_le [DecidableEq R] {M B : ℕ}
    (hA : ∀ op u, #{x | A op u (fun a => bitVal R (u x a)) ≠ bitVal R (I op (u x))} * M ≤ B)
    (P : Program σ n g) (w : Wire n g) :
    #{x | (P.trace (approxPairInterpretation I A) inputPair w).2 x ≠
        bitVal R (P.trace I x w)} * M ≤ g * B := by
  have h := sum_snd_trace_approxPair_ne_le I A (μ := fun _ => M) (fun _ => Nat.zero_le M) P w
  simp only [sum_const, smul_eq_mul] at h
  exact h.trans ((sum_le_sum fun _ _ => hA _ _).trans_eq (by simp))

end Exactness

section Degree

variable [CommRing R] (I : Interpretation σ Bool)
  (A : ∀ op : σ.Op, (BitString n → Fin (σ.Arity op) → Bool) → (Fin (σ.Arity op) → R) → R)

/-- **Per-level degree bound with gate costs**: for a monotone bound `B : ℕ → ℕ` with `1 ≤ B 0`,
if every gate `k` sends arguments of degree at most `B (P.depthsWith cost k - cost op)` to degree
at most `B (P.depthsWith cost k)`, then every wire `w` has approximant of degree at most
`B (P.wireDepthsWith cost w)`. -/
theorem snd_trace_approxPair_mem_lowDegree_with (P : Program σ n g) (cost : σ.Op → ℕ)
    {B : ℕ → ℕ} (hB0 : 1 ≤ B 0) (hB : Monotone B)
    (hstep : ∀ (k : Fin g) (v : Fin (σ.Arity (P.lines k).op) → BitString n → R),
      (∀ a, v a ∈ lowDegree R (Fin n) (B (P.depthsWith cost k - cost (P.lines k).op))) →
        (fun x => A (P.lines k).op (fun y a => P.trace I y ((P.lines k).wires a))
            fun a => v a x) ∈
          lowDegree R (Fin n) (B (P.depthsWith cost k)))
    (w : Wire n g) :
    (P.trace (approxPairInterpretation I A) inputPair w).2 ∈
      lowDegree R (Fin n) (B (P.wireDepthsWith cost w)) := by
  induction w using P.wire_induction with
  | input i =>
    rw [Program.wireDepthsWith_input]
    exact lowDegree_mono hB0 (bitVal_mem_lowDegree i)
  | gate k ih =>
    simp only [Program.trace_gate, Program.wireDepthsWith_gateWire, approxPairInterpretation,
      fst_trace_approxPair]
    exact hstep k _ fun a => lowDegree_mono
      (hB (Nat.le_sub_of_add_le (P.wireDepthsWith_lines_add_le cost k a))) (ih a)

/-- **Uniform-factor degree bound**: if every gate approximator multiplies degrees by at most `c`,
then the approximant of every wire `w` has degree at most `c ^ P.wireDepths w`. -/
theorem snd_trace_approxPair_mem_lowDegree {c : ℕ}
    (hA : ∀ (op : σ.Op) (u : BitString n → Fin (σ.Arity op) → Bool) (D : ℕ)
      (v : Fin (σ.Arity op) → BitString n → R),
      (∀ a, v a ∈ lowDegree R (Fin n) D) →
        (fun x => A op u fun a => v a x) ∈ lowDegree R (Fin n) (c * D))
    (P : Program σ n g) (w : Wire n g) :
    (P.trace (approxPairInterpretation I A) inputPair w).2 ∈
      lowDegree R (Fin n) (c ^ P.wireDepths w) := by
  rcases eq_or_ne c 0 with rfl | hc
  · induction w using P.wire_induction with
    | input i =>
      rw [Program.wireDepths_input, pow_zero]
      exact bitVal_mem_lowDegree i
    | gate k ih =>
      simp only [Program.trace_gate, Program.wireDepths_gateWire, approxPairInterpretation,
        zero_pow (P.depths_pos k).ne']
      simpa only [zero_mul] using hA (P.lines k).op _ 1 _ fun a =>
        lowDegree_mono (by cases P.wireDepths ((P.lines k).wires a) <;> simp) (ih a)
  · rw [← P.wireDepthsWith_one]
    refine snd_trace_approxPair_mem_lowDegree_with I A P 1 (by simp)
      (fun _ _ h => Nat.pow_le_pow_right (Nat.pos_of_ne_zero hc) h) (fun k v hv => ?_) w
    rw [P.depthsWith_one] at hv ⊢
    have h := hA (P.lines k).op (fun y a => P.trace I y ((P.lines k).wires a)) _ v hv
    rwa [Pi.one_apply, ← pow_succ', Nat.sub_one_add_one (P.depths_pos k).ne'] at h

end Degree

end Cslib.Circuits.Boolean
