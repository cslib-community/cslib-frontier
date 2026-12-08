/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.ModGates
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Approximation
import CslibFrontier.Foundations.BooleanAnalysis.MajorityApproximation
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Majority against oracle AC⁰[2] circuits with fan-in bounds level by level

The approximation method of Razborov and Smolensky also applies to AC⁰[2] circuits with oracle
gates, if the fan-in of the oracle gates is bounded: an instance of the *locality barrier* of
[Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam, Section 5.1.1]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]. Levels are measured by any cost of the
operations which charges every operation with arguments other than negation
(`ModOracleOp.IsLevelCost`), so negations may count as a level or not. Oracle gates, negations and
constants are computed exactly: over `ZMod 2` every function of `q` bits has degree at most `q`
(for an oracle gate, the multilinear extension of the oracle), so these operations multiply degrees
by their fan-in. The other gates take the approximators of `Smolensky.exists_gate_approx`, which
multiply degrees by `ℓ` and err on at most `2 ^ n / 2 ^ ℓ` inputs. So a circuit whose oracle gates
on level `i` have at most `O i` arguments agrees with a function over `ZMod 2` of degree at most
the product of `max ℓ (O i)` over its levels `i`, on all but `size · 2 ^ n / 2 ^ ℓ` inputs
(`exists_lowDegree_approx_modOracle`, Lemma 41, p. 70:27). Functions of low degree do not
approximate majority (Lemma 40), so for every oracle, polynomial size circuits of depth at most `d`
whose level bounds `O i ≥ 1` satisfy `O 1 ⋯ O d · (log n) ^ d = o(√n)` do not compute majority at
large input lengths (`eventually_not_computes_majority_of_oracleFanInByLevel`, Proposition 39
(A3O), p. 70:26).

## Main results

* `Cslib.Circuits.Boolean.Smolensky.exists_lowDegree_approx_modOracle`: low degree approximation
  of oracle AC⁰[2] circuits.
* `Cslib.Circuits.Boolean.Smolensky.eventually_not_computes_majority_of_oracleFanInByLevel`:
  majority against these circuits.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset BitString Asymptotics Filter

/-- The factor by which the approximator of an operation multiplies degrees: the fan-in for the
operations computed exactly, which are the oracle gates, negation and the constants, and `ℓ` for
every other gate. -/
private def degreeFactor (ℓ : ℕ) : ModOracleOp → ℕ
  | .base op => if op.arity = 0 ∨ op = .ac .not then op.arity else ℓ
  | .query q => q

/-- An operation can be computed exactly on bits with degrees multiplied by its fan-in `k`: over
`ZMod 2` every function of `k` bits has degree at most `k`. -/
private theorem exists_modOracle_exact {n ℓ : ℕ} (A : Language Bool) (op : ModOracleOp)
    (u : BitString n → Fin op.arity → Bool) :
    ∃ F : (Fin op.arity → ZMod 2) → ZMod 2,
      (∀ (D : ℕ) (v : Fin op.arity → BitString n → ZMod 2),
        (∀ k, v k ∈ lowDegree (ZMod 2) (Fin n) D) →
          (fun x => F fun k => v k x) ∈ lowDegree (ZMod 2) (Fin n) (op.arity * D)) ∧
        #{x | F (fun k => bitVal (ZMod 2) (u x k)) ≠
          bitVal (ZMod 2) (modOracleInterpretation 2 A op (u x))} * 2 ^ ℓ ≤ 2 ^ n := by
  let f (w : Fin op.arity → Bool) : ZMod 2 := bitVal (ZMod 2) (modOracleInterpretation 2 A op w)
  refine ⟨fun v => f fun k => bitEquiv (v k), fun D v hv => ?_, ?_⟩
  · have h := comp_mem_lowDegree_mul (φ := fun x k => bitEquiv (v k x))
      (fun k => by simpa only [← bitEquiv_symm_apply, RingEquiv.symm_apply_apply] using hv k)
      (mem_lowDegree_self f)
    rwa [Fintype.card_fin] at h
  · rw [filter_false_of_mem, card_empty, Nat.zero_mul]
    · exact Nat.zero_le _
    · exact fun x _ => not_not.2 <| congrArg f <| funext fun k =>
        (congrArg bitEquiv (bitEquiv_symm_apply _).symm).trans (bitEquiv.apply_symm_apply _)

/-- Every operation has an approximator over `ZMod 2`, for arguments depending on the input as
`u`, which multiplies degrees by `degreeFactor` and errs on at most `2 ^ n / 2 ^ ℓ` inputs. -/
private theorem exists_modOracle_gate_approx {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (A : Language Bool)
    (op : ModOracleOp) (u : BitString n → Fin op.arity → Bool) :
    ∃ F : (Fin op.arity → ZMod 2) → ZMod 2,
      (∀ (D : ℕ) (v : Fin op.arity → BitString n → ZMod 2),
        (∀ k, v k ∈ lowDegree (ZMod 2) (Fin n) D) →
          (fun x => F fun k => v k x) ∈ lowDegree (ZMod 2) (Fin n) (degreeFactor ℓ op * D)) ∧
        #{x | F (fun k => bitVal (ZMod 2) (u x k)) ≠
          bitVal (ZMod 2) (modOracleInterpretation 2 A op (u x))} * 2 ^ ℓ ≤ 2 ^ n := by
  cases op with
  | base op =>
    by_cases hop : op.arity = 0 ∨ op = .ac .not
    · rw [show degreeFactor ℓ (.base op) = op.arity from ite_eq_left hop]
      exact exists_modOracle_exact A (.base op) u
    obtain ⟨F, hdeg, herr⟩ := exists_gate_approx (R := ZMod 2) (p := 2) hℓ op u
    rw [show degreeFactor ℓ (.base op) = (2 - 1) * ℓ from (ite_eq_right hop).trans (by omega)]
    exact ⟨F, hdeg, herr⟩
  | query q => exact exists_modOracle_exact A (.query q) u

/-- The degree bound is preserved at a gate on level `j`: its approximator multiplies the bound at
the level of its arguments, at most `j - cost op`, into at most the bound at level `j`. -/
private theorem degreeFactor_mul_prod_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (O : ℕ → ℕ)
    {cost : ModOracleOp → ℕ} (hcost : ModOracleOp.IsLevelCost cost) {op : ModOracleOp} {j : ℕ}
    (hj : cost op ≤ j) (hq : ∀ q, op = .query q → q ≤ O j) :
    degreeFactor ℓ op * ∏ i ∈ Icc 1 (j - cost op), max ℓ (O i) ≤ ∏ i ∈ Icc 1 j, max ℓ (O i) := by
  have hmono {a b : ℕ} (hab : a ≤ b) :
      ∏ i ∈ Icc 1 a, max ℓ (O i) ≤ ∏ i ∈ Icc 1 b, max ℓ (O i) :=
    prod_le_prod_of_subset_of_one_le (Icc_subset_Icc_right hab)
      fun _ _ _ => hℓ.trans (le_max_left _ _)
  by_cases h0 : op.arity = 0
  · have h : degreeFactor ℓ op = 0 := by
      rcases op with (op | q)
      · exact (ite_eq_left (Or.inl h0)).trans h0
      · exact h0
    rw [h, Nat.zero_mul]
    exact Nat.zero_le _
  by_cases hop : op = .base (.ac .not)
  · subst hop
    rw [show degreeFactor ℓ (.base (.ac .not)) = 1 from rfl, Nat.one_mul]
    exact hmono (Nat.sub_le _ _)
  have h1 : 1 ≤ cost op := hcost op hop h0
  have hfactor : degreeFactor ℓ op ≤ max ℓ (O j) := by
    rcases op with (op | q)
    · have hex : ¬ (op.arity = 0 ∨ op = .ac .not) := not_or.2 ⟨h0, fun h => hop (h ▸ rfl)⟩
      exact (ite_eq_right hex).trans_le (le_max_left _ _)
    · exact (hq q rfl).trans (le_max_right _ _)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [prod_Icc_succ_top (by omega), Nat.mul_comm]
  exact Nat.mul_le_mul (hmono (by omega)) hfactor

/-- **Low degree approximation of oracle AC⁰[2] circuits**
[Chen et al., Lemma 41][ChenHiraharaOliveiraPichRajgopalSanthanam2020]. Measure levels by a cost
`cost` charging every operation with arguments other than negation. If the oracle gates on level
`i` of a circuit with `n` inputs have at most `O i` arguments, then for every `ℓ ≥ 1` the circuit
agrees, on all but `size · 2 ^ n / 2 ^ ℓ` inputs and whatever the oracle, with a function over
`ZMod 2` of degree at most the product of `max ℓ (O i)` over the levels `i` up to its depth. For
polynomial size, depth at most a constant `d` and `O i ≥ 1`, an `ℓ` of order `log n` gives the
source's form: degree `O(log n) ^ d · ∏ O i` and error less than a quarter. -/
theorem exists_lowDegree_approx_modOracle {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (A : Language Bool)
    {cost : ModOracleOp → ℕ} (hcost : ModOracleOp.IsLevelCost cost) (O : ℕ → ℕ)
    (C : Circuit modOracleSignature n 1) (hC : OracleFanInByLevel C.program cost O) :
    ∃ Q ∈ lowDegree (ZMod 2) (Fin n) (∏ i ∈ Finset.Icc 1 (C.depthWith cost), max ℓ (O i)),
      #{x | Q x ≠ bitVal (ZMod 2) (C.eval (modOracleInterpretation 2 A) x 0)} * 2 ^ ℓ ≤
        C.size * 2 ^ n := by
  choose F hdeg herr using fun (op : ModOracleOp) (u : BitString n → Fin op.arity → Bool) =>
    exists_modOracle_gate_approx hℓ A op u
  let tr := C.program.trace (approxPairInterpretation (modOracleInterpretation 2 A) F) inputPair
  let B (j : ℕ) : ℕ := ∏ i ∈ Icc 1 j, max ℓ (O i)
  have hB : Monotone B := fun i j hij => prod_le_prod_of_subset_of_one_le
    (Icc_subset_Icc_right hij) fun _ _ _ => hℓ.trans (le_max_left _ _)
  have hwire (w) : (tr w).2 ∈ lowDegree (ZMod 2) (Fin n) (B (C.program.wireDepthsWith cost w)) := by
    induction w using C.program.wire_induction with
    | input i =>
      have h : B 0 = 1 := by simp [B]
      rw [Program.wireDepthsWith_input, h]
      exact bitVal_mem_lowDegree i
    | gate k ih =>
      have hstep : degreeFactor ℓ (C.program.lines k).op *
          B (C.program.depthsWith cost k - cost (C.program.lines k).op) ≤
          B (C.program.depthsWith cost k) :=
        degreeFactor_mul_prod_le hℓ O hcost (C.program.cost_le_depthsWith cost k) (hC k)
      simp only [tr, Program.trace_gate, Program.wireDepthsWith_gateWire]
      refine lowDegree_mono hstep (hdeg (C.program.lines k).op
        (fun x a => (tr ((C.program.lines k).wires a)).1 x) _
        (fun a => (tr ((C.program.lines k).wires a)).2) fun a => lowDegree_mono (hB ?_) (ih a))
      have := C.program.wireDepthsWith_lines_add_le cost k a
      omega
  have hout : B (C.program.wireDepthsWith cost (C.outputs 0)) ≤ B (C.depthWith cost) :=
    hB (C.wireDepthsWith_outputs_le_depthWith cost 0)
  exact ⟨(tr (C.outputs 0)).2, lowDegree_mono hout (hwire _),
    card_snd_trace_approxPair_ne_mul_le (modOracleInterpretation 2 A) F herr C.program
      (C.outputs 0)⟩

/-- If the product of the level bounds times `(log n) ^ d` is `o(√n)`, then at the error parameter
`log₂ (n ^ c + c) + 3` the degree of Lemma 41 is eventually below `√n / 4`. -/
private theorem eventually_sixteen_mul_sq_lt (d c : ℕ) (O : ℕ → ℕ → ℕ)
    (hO : ∀ n, ∀ i ∈ Finset.Icc 1 d, 1 ≤ O n i)
    (hprod : (fun n : ℕ => (∏ i ∈ Finset.Icc 1 d, (O n i : ℝ)) * Real.log n ^ d)
      =o[atTop] fun n : ℕ => Real.sqrt n) :
    ∀ᶠ n : ℕ in atTop,
      16 * (∏ i ∈ Icc 1 d, max (Nat.log 2 (n ^ c + c) + 3) (O n i)) ^ 2 < n := by
  let K : ℝ := (c + 1) / Real.log 2 + 3
  have hK : 0 < K := by positivity
  have hℓ : ∀ᶠ n : ℕ in atTop, ((Nat.log 2 (n ^ c + c) + 3 : ℕ) : ℝ) ≤ K * Real.log n := by
    filter_upwards [eventually_ge_atTop (max 3 c)] with n hn
    have hn3 : 3 ≤ n := (le_max_left 3 c).trans hn
    have hlog : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (Nat.cast_pos.2 (by omega))]
      exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hn3)
    have hpoly : n ^ c + c ≤ n ^ (c + 1) := by
      have hc : c ≤ n ^ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · omega
        · exact ((le_max_right 3 c).trans hn).trans (Nat.le_self_pow h.ne' n)
      rw [pow_succ]
      exact le_trans (by omega : n ^ c + c ≤ n ^ c * 2) (Nat.mul_le_mul_left _ (by omega))
    have h : (Nat.log 2 (n ^ c + c) : ℝ) ≤ (c + 1) / Real.log 2 * Real.log n := by
      have hpos : 0 < n ^ c + c := Nat.add_pos_left (pow_pos (by omega) c) c
      refine (Real.natLog_le_logb _ 2).trans ?_
      rw [Real.logb, div_mul_eq_mul_div, Nat.cast_ofNat]
      refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
      refine (Real.log_le_log (Nat.cast_pos.2 hpos) (Nat.cast_le.2 hpoly)).trans_eq ?_
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_add_one]
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact (add_le_add h (by linarith : 3 ≤ 3 * Real.log n)).trans_eq (add_mul _ _ _).symm
  filter_upwards [hℓ, hprod.def (show 0 < 1 / (8 * K ^ d) by positivity), eventually_gt_atTop 0]
    with n h1 h2 h3
  have hnat : ∏ i ∈ Icc 1 d, max (Nat.log 2 (n ^ c + c) + 3) (O n i) ≤
      (Nat.log 2 (n ^ c + c) + 3) ^ d * ∏ i ∈ Icc 1 d, O n i := by
    refine (prod_le_prod fun i hi => max_le (Nat.le_mul_of_pos_right _ (hO n i hi))
      (Nat.le_mul_of_pos_left _ (by omega))).trans_eq ?_
    rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (Real.log_natCast_nonneg n) d)),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h2
  have hreal : ((∏ i ∈ Icc 1 d, max (Nat.log 2 (n ^ c + c) + 3) (O n i) : ℕ) : ℝ) ≤ √n / 8 := by
    refine (Nat.cast_le.2 hnat).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    calc _ ≤ (K * Real.log n) ^ d * ∏ i ∈ Icc 1 d, (O n i : ℝ) := by gcongr
      _ = K ^ d * ((∏ i ∈ Icc 1 d, (O n i : ℝ)) * Real.log n ^ d) := by rw [mul_pow]; ring
      _ ≤ K ^ d * (1 / (8 * K ^ d) * √n) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = √n / 8 := by field_simp
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 2
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h3
  exact (Nat.cast_lt (α := ℝ)).1 (by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; linarith)

/-- **Majority and oracle AC⁰[2] circuits**: the extension of the Razborov–Smolensky lower bound
[Chen et al., Proposition 39 (A3O)][ChenHiraharaOliveiraPichRajgopalSanthanam2020]. Measure levels
by a cost `cost` charging every operation with arguments other than negation, and let bounds
`O n i ≥ 1` on the levels `1 ≤ i ≤ d` satisfy `O n 1 ⋯ O n d · (log n) ^ d = o(√n)`, which is the
source's condition `∏ Oᵢ ≤ √n / ω(log n) ^ d`. Then at all large input lengths `n`, for every
oracle, no circuit of depth at most `d` in these levels, with at most `n ^ c + c` gates and whose
oracle gates on level `i` have at most `O n i` arguments, computes the majority of `n` bits. The
bounds `O n i ≥ 1` cannot be dropped: when every gate counts a level, `d = 2` and `O n 1 = 0`, the
product vanishes, and an oracle gate on level two may read every input. -/
theorem eventually_not_computes_majority_of_oracleFanInByLevel {cost : ModOracleOp → ℕ}
    (hcost : ModOracleOp.IsLevelCost cost) (d c : ℕ) (O : ℕ → ℕ → ℕ)
    (hO : ∀ n, ∀ i ∈ Finset.Icc 1 d, 1 ≤ O n i)
    (hprod : (fun n : ℕ => (∏ i ∈ Finset.Icc 1 d, (O n i : ℝ)) * Real.log n ^ d)
      =o[atTop] fun n : ℕ => Real.sqrt n) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Language Bool) (C : Circuit modOracleSignature n 1),
      C.depthWith cost ≤ d → C.size ≤ n ^ c + c → OracleFanInByLevel C.program cost (O n) →
      ¬ C.Computes (modOracleInterpretation 2 A) (single (majority n)) := by
  filter_upwards [eventually_sixteen_mul_sq_lt d c O hO hprod, eventually_ne_atTop 0]
    with n hn hn0 A C hdepth hsize hfan hcomp
  set ℓ := Nat.log 2 (n ^ c + c) + 3 with hℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨Q, hQ, herr⟩ := exists_lowDegree_approx_modOracle hℓ1 A hcost (O n) C hfan
  have hval (x : BitString n) : C.eval (modOracleInterpretation 2 A) x 0 = majority n x :=
    congrFun (hcomp x) 0
  simp only [hval] at herr
  have hmaj := two_pow_le_four_mul_card_ne_majority hn0 hn.le (lowDegree_mono
    (prod_le_prod_of_subset_of_one_le (Icc_subset_Icc_right hdepth)
      fun _ _ _ => hℓ1.trans (le_max_left _ _)) hQ)
  -- the error bound is smaller than a quarter, since `4 · size < 2 ^ ℓ`
  have hlt : 4 * C.size < 2 ^ ℓ := by
    have h := Nat.lt_pow_succ_log_self Nat.one_lt_two (n ^ c + c)
    have h2 : 2 ^ ℓ = 4 * 2 ^ (Nat.log 2 (n ^ c + c)).succ := by
      rw [hℓ, Nat.succ_eq_add_one, pow_add, pow_add]
      ring
    omega
  have hle : 2 ^ ℓ * 2 ^ n ≤ 4 * C.size * 2 ^ n := by
    rw [Nat.mul_comm, Nat.mul_assoc 4]
    refine (Nat.mul_le_mul_right _ hmaj).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ herr
  exact absurd (Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos n)) (Nat.not_le.2 hlt)

end Cslib.Circuits.Boolean.Smolensky
