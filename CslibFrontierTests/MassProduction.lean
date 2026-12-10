/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Lookup
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Commuting
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.ConstantCopies
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Fine
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.FineParameters
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Padding
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Uhlig
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Tactic.GCongr

/-! # Circuit replication, commuting, constant-copy, fine, and Uhlig mass-production tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.MassProduction

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MassProduction

private def sharedNot : Circuit signature 1 2 :=
  ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun _ => .gate 0⟩

private def unusedNot : Circuit signature 1 0 :=
  ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, Fin.elim0⟩

private def constantTrue : Circuit signature 0 1 :=
  Circuit.oneGate (.const true) Fin.elim0

private def scalarNot : Circuit signature 1 1 := Circuit.oneGate .not (fun _ => 0)

-- Shared outputs, weighted gate cost, zero replication, unused gates, constant gates, and
-- `takeDirectProductPrefix` on `sharedNot`, `unusedNot`, `constantTrue`, and `scalarNot`.
example (k : ℕ) :
    (sharedNot.replicate 3).size = 3 ∧
    (sharedNot.replicate 3).program.cost nonconstantCost = 3 ∧
    (sharedNot.replicate 3).program.cost (fun _ => 7) = 21 ∧
    (sharedNot.replicate 3).eval interpretation ![false, true, false] =
      ![true, true, false, false, true, true] ∧
    (sharedNot.replicate 0).size = 0 ∧
    (sharedNot.replicate 0).program.cost nonconstantCost = 0 ∧
    (unusedNot.replicate 4).size = 4 ∧
    (unusedNot.replicate 4).program.cost nonconstantCost = 4 ∧
    (constantTrue.replicateScalar 4).size = 4 ∧
    (constantTrue.replicateScalar 4).program.cost nonconstantCost = 0 ∧
    massComplexity (fun _ : Fin 0 → Bool => true) k = 0 ∧
    ((scalarNot.replicateScalar 3).takeDirectProductPrefix 1 (by decide) (by decide)).size = 3 ∧
    ((scalarNot.replicateScalar 3).takeDirectProductPrefix 1 (by decide)
      (by decide)).program.cost nonconstantCost = 3 ∧
    ((scalarNot.replicateScalar 3).takeDirectProductPrefix 1 (by decide)
      (by decide)).Computes interpretation (directProduct (fun x : Fin 1 → Bool => !x 0) 1) := by
  refine ⟨by simp [sharedNot],
    by rw [Circuit.cost_program_replicate]; rfl,
    by rw [Circuit.cost_program_replicate]; rfl,
    by decide,
    by simp [Circuit.size_replicate],
    by simp [Circuit.cost_program_replicate],
    by simp [unusedNot],
    by rw [Circuit.cost_program_replicate]; rfl,
    by simp [constantTrue],
    by rw [Circuit.cost_program_replicateScalar]; rfl,
    ?_, rfl,
    by rw [Circuit.cost_program_takeDirectProductPrefix, Circuit.cost_program_replicateScalar]; rfl,
    (Circuit.Computes.replicateScalar (c := scalarNot) (fun _ => rfl) 3).takeDirectProductPrefix
      (by decide) (by decide)⟩
  apply nonpos_iff_eq_zero.mp
  apply massComplexity_le_iff.mpr
  refine ⟨constantTrue.replicateScalar k, Circuit.Computes.replicateScalar (fun _ => rfl) k, ?_⟩
  rw [Circuit.cost_program_replicateScalar]
  simp only [constantTrue, Circuit.cost_program_oneGate, nonconstantCost_const, Nat.mul_zero,
    le_refl]

private abbrev noOps : Signature where
  Op := Empty
  Arity := Empty.elim

private def noOpsI : Interpretation noOps Unit := fun op => op.elim

-- Unrepresentable positive batches vs zero copies over `noOps`, input wiring, ignored tail
-- coordinates, optimal-cost realization, and `rationalCopyBudget`.
example (f : (Fin 3 → Bool) → Bool) (k : ℕ) :
    ecomplexityFrom noOpsI Empty.elim
      (directProduct (fun _ : Fin 0 → Unit => ()) 1) id = ⊤ ∧
    ecomplexityFrom noOpsI Empty.elim
      (directProduct (fun _ : Fin 0 → Unit => ()) 0) id = 0 ∧
    ecomplexityFrom noOpsI Empty.elim
      (directProduct (fun _ : Fin 0 → Unit => ()) 0) id ≤
        (0 : ℕ∞) * ecomplexityFrom noOpsI Empty.elim (single fun _ : Fin 0 → Unit => ()) id ∧
    massComplexity (fun x : Fin 2 → Bool => f (x ∘ ![1, 0, 1])) k ≤ massComplexity f k ∧
    massComplexity (fun x : Fin 5 → Bool => !x 0) k =
      massComplexity (fun x : Fin 1 → Bool => !x 0) k ∧
    (∃ c : Circuit signature 6 3,
      c.Computes interpretation (directProduct (fun x : Fin 2 → Bool => x 0 && x 1) 3) ∧
      (c.program.cost nonconstantCost : ℕ∞) =
        massComplexity (fun x : Fin 2 → Bool => x 0 && x 1) 3) ∧
    rationalCopyBudget 1 2 5 = 4 ∧
    rationalCopyBudget 0 7 5 = 1 := by
  refine ⟨?_, ecomplexityFrom_directProduct_zero, ecomplexityFrom_directProduct_le 0,
    massComplexity_comp_wiring_le _ k,
    massComplexity_comp_castLE (n := 1) (p := 5) (by decide) (by decide) (fun x => !x 0) k,
    exists_computes_cost_eq_massComplexity (f := fun x : Fin 2 → Bool => x 0 && x 1) (k := 3),
    by decide, by decide⟩
  rw [ecomplexityFrom_eq_top_iff]
  rintro ⟨⟨p, outputs⟩, _⟩
  cases p with
  | empty => cases outputs 0 with
    | input i => exact i.elim0
    | gate i => exact i.elim0
  | gate p line => exact line.op.elim

-- Every unary Boolean function has a circuit of nonconstant cost at most one.
private def unaryImpl (f : (Fin 1 → Bool) → Bool) : Circuit signature 1 1 :=
  if f ![false] then
    if f ![true] then Circuit.oneGate (.const true) Fin.elim0
    else Circuit.oneGate .not (fun _ => 0)
  else
    if f ![true] then Circuit.wiring signature id
    else Circuit.oneGate (.const false) Fin.elim0

private theorem unaryImpl_spec (f : (Fin 1 → Bool) → Bool) :
    (unaryImpl f).Computes interpretation (single f) ∧
      (unaryImpl f).program.cost nonconstantCost ≤ 1 := by
  constructor
  · intro x
    have hx : x = ![x 0] := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [hx]
    funext i
    cases h0 : f ![false] <;> cases h1 : f ![true] <;> cases h : x 0 <;>
      simp [unaryImpl, h0, h1, Circuit.eval_oneGate, Cslib.Circuits.single, interpretation]
  · unfold unaryImpl
    cases f ![false] <;> cases f ![true] <;> decide

-- A concrete positive-length instance exercises the quantified bound contract.
example : MassProductionBound 0 1 1 1 := by
  refine ⟨by decide, fun f k hk hbound => ?_⟩
  have hk' : k = 1 := by
    change k ≤ 1 at hbound
    lia
  subst k
  apply massComplexity_le_iff.mpr
  refine ⟨(unaryImpl f).replicateScalar 1, (unaryImpl_spec f).1.replicateScalar 1, ?_⟩
  rw [Circuit.cost_program_replicateScalar]
  have h := (unaryImpl_spec f).2
  simpa using h.trans (by decide : 1 ≤ 1 * (2 ^ 1 / 1))

-- Denominator zero is rejected rather than collapsing `rationalCopyBudget` via `x / 0 = 0`.
example : ¬ MassProductionBound 1 0 1 1 ∧ ¬ MassProducesAt 1 0 ∧ ¬ MassProducesAtAllLengths 1 0 :=
  ⟨fun h => Nat.not_lt_zero 0 h.1, fun h => Nat.not_lt_zero 0 h.1, fun h => Nat.not_lt_zero 0 h.1⟩

-- The all-length conversion keeps the exponent and quantifies the constant before the functions.
example (h : MassProducesAt 1 3) : ∃ c, ∀ n, 0 < n →
    ∀ (f : (Fin n → Bool) → Bool) k, 0 < k → k ≤ 2 ^ (n / 3) →
      massComplexity f k ≤ (c * (2 ^ n / n) : ℕ) := by
  obtain ⟨-, c, hc⟩ := h.allLengths
  exact ⟨c, fun n hn => by
    simpa only [MassProductionBound, rationalCopyBudget, one_mul] using (hc n hn).2⟩

end CslibFrontierTests.MassProduction

namespace CslibFrontierTests.MassProduction.Commuting

open Cslib Cslib.Circuits.Boolean.MassProduction

private def toggle (b : Bool) (x : BitString 2) : BitString 2 :=
  if b then ![x 0, !x 1] else ![!x 0, x 1]

private def andTable (x : BitString 2) : Bool :=
  x 0 && x 1

-- The premise holds globally, including states that a particular trajectory never visits.
example : Function.Commute (toggle false) (toggle true) := by
  intro x
  rfl

-- The same nonlinear table gives zero true answers on one input and one on the others.
-- That true answer can occur before or after the first false answer.
example :
    (List.range 4).map (fun t =>
      andTable ((oracleStep andTable id toggle)^[t] ![false, false])) =
        [false, false, false, false] ∧
    (List.range 4).map (fun t =>
      andTable ((oracleStep andTable id toggle)^[t] ![false, true])) =
        [false, true, false, false] ∧
    (List.range 4).map (fun t =>
      andTable ((oracleStep andTable id toggle)^[t] ![true, true])) =
        [true, false, false, false] := by
  decide

-- Check actual states, not only the answer count: both updates must be routed correctly.
example :
    (oracleStep andTable id toggle)^[4] ![false, true] = ![true, false] ∧
    (oracleStep andTable id toggle)^[4] ![true, true] = ![false, false] ∧
    (oracleStep andTable id toggle)^[4] ![false, false] = ![false, false] := by
  decide

private def setOpposite (b : Bool) (_ : BitString 1) : BitString 1 :=
  ![!b]

-- The actual replies are false then true. Reordering those same updates changes the endpoint.
example :
    (oracleStep (fun x : BitString 1 => x 0) id setOpposite)^[2] ![false] = ![false] ∧
    setOpposite false (setOpposite true ![false]) = ![true] ∧
    ¬ Function.Commute (setOpposite false) (setOpposite true) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hCommute
  have h := congrFun (hCommute ![false]) 0
  simp [setOpposite] at h

end CslibFrontierTests.MassProduction.Commuting

namespace CslibFrontierTests.MassProduction.ConstantCopies

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MassProduction Filter Finset

/-- The exclusive or of the last three of `n + 3` inputs. -/
private def xor3 {n : ℕ} (y : Fin (n + 3) → Bool) : Fin 1 → Bool := fun _ =>
  y (Fin.natAdd n 0) ^^ y (Fin.natAdd n 1) ^^ y (Fin.natAdd n 2)

-- Three table reads and their exclusive or: the identity addresses cost nothing, and the
-- exclusive or of three inputs costs at most `73` gates.
example (P : ℕ) :
    ∀ᶠ L in atTop, ∀ F : BooleanFunction L,
      P * L * complexity interpretation
          (fun x => xor3 (Fin.append x (directProduct F 3 (x ∘ id)))) ≤
        (P + 1) * 2 ^ L + P * L * 73 := by
  filter_upwards [eventually_mul_complexity_table_le P 3] with L hL F
  have h0 : complexity interpretation (fun x : Fin (3 * L) → Bool => x ∘ id) = 0 :=
    complexity_wiring id
  have h3 : complexity interpretation (xor3 (n := 3 * L)) ≤ 73 :=
    complexity_le_mul_of_forall_dependsOn (t := 3) _ fun _ =>
      ⟨{Fin.natAdd _ 0, Fin.natAdd _ 1, Fin.natAdd _ 2}, card_le_three, fun x y h => by
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        simp only [xor3, h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))]⟩
  refine (hL F (fun x => x ∘ id) xor3).trans ?_
  rw [h0, zero_add]
  gcongr

end CslibFrontierTests.MassProduction.ConstantCopies

namespace CslibFrontierTests.MassProduction.Fine

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MassProduction
open Cslib.Circuits.Boolean.MassProduction.Fine Filter

/-! ### Parameters at rate `1 / 2` with slack `X = 32`, budget, and slack -/

example :
    -- Prefix fraction (den + num X) / ((X + 1) den) = 34 / 66.
    prefixWidth 1 2 32 1000 = 515 ∧
    suffixWidth 1 2 32 1000 = 485 ∧
    -- The suffix keeps 32 / 33 of the half of the input not taken by the copies.
    32 * (2 - 1) * 1000 ≤ (32 + 1) * 2 * suffixWidth 1 2 32 1000 ∧
    -- Dimension 4 (den + num X) + 3 = 139, and 139 ≤ 2 ^ 8.
    dimension 1 2 32 = 139 ∧ blockWidth 1 2 32 = 8 ∧
    -- At n = 1000 there are no complete blocks yet: the parameters are eventual.
    blocks 1 2 32 1000 = 0 ∧ fieldWidth 1 2 32 1000 = 0 ∧
    -- The batch exponent rounds γ n down and adds one.
    depth 1 2 1000 = 501 ∧ depth 1 2 1001 = 501 ∧ depth 0 7 1000 = 1 ∧
    rationalCopyBudget 2 3 5 = 8 ∧
    rationalCopyBudget 2 3 5 ≤ 2 ^ (2 * 5 / 3 + 1) ∧
    2 * 1 * ((16 * (1 + 1) + 1) ^ 2 * (16 * (1 + 1) + 2)) ≤
      (2 * 1 + 1) * (16 * (1 + 1)) ^ 3 ∧
    -- Rate zero, precision one, all four inputs in the suffix, single-copy cost 1, no overhead.
    1 * (1 - 0) * 4 * (1 * 1 + 0) ≤ (1 + 1) * 1 * 2 ^ 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    rationalCopyBudget_le_two_pow 5,
    two_mul_slack_le 1,
    mul_add_le_of_slack (P := 1) (p := 0) (w := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide)⟩

-- Zero copies: the core budget always allows at least two copies, the floor budget one.
example (n : ℕ) : 2 ≤ 2 ^ (0 * n / 1 + 1) ∧ rationalCopyBudget 0 1 n = 1 := by
  simp [rationalCopyBudget]

-- Non-vacuous positive witnesses for the guarded fine predicates.
example : FineMassProducesThrough 1 2 ∧ FineMassProducesAt 1 2 :=
  ⟨fineMassProducesThrough (by decide), fineMassProducesAt (by decide)⟩

-- Boundary rejection: improper rates (`den ≤ num`) and zero denominator cannot hold vacuously via
-- truncated `ℕ` subtraction `den - num = 0` or `x / 0 = 0`.
example : ¬ FineMassProducesThrough 1 1 ∧ ¬ FineMassProducesAt 1 1 ∧
    ¬ FineMassProducesAt 2 1 ∧ ¬ FineMassProducesAt 1 0 :=
  ⟨fun h => Nat.lt_irrefl 1 h.1, fun h => Nat.lt_irrefl 1 h.1,
    fun h => absurd h.1 (by decide), fun h => Nat.not_lt_zero 1 h.1⟩

end CslibFrontierTests.MassProduction.Fine

namespace CslibFrontierTests.MassProduction.Uhlig

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MassProduction
open Cslib.Circuits.Boolean.MassProduction.Uhlig Cslib.BitString.Uhlig Filter

/-! ### The recovery code -/

/-- The sequence `true, false, true` followed by zeros. -/
private def bits (i : ℕ) : Bool := i == 0 || i == 2

-- Adjacent sums, equal and reversed requests, recovery sums, non-overlapping requests, and the
-- vanishing boundary position.
example :
    (List.range 4).map (code bits) = [true, true, true, true] ∧
    (List.range 4).map (first 1 1) = [true, true, false, false] ∧
    (List.range 4).map (second 1 1) = [false, false, true, true] ∧
    (List.range 4).map (first 2 0) = [false, false, false, true] ∧
    (List.range 4).map (second 2 0) = [true, false, false, false] ∧
    ∑ j ∈ Finset.range 4, (first 2 0 j && code bits j) = bits 2 ∧
    ∑ j ∈ Finset.range 4, (second 2 0 j && code bits j) = bits 0 ∧
    second 1 1 0 = false ∧
    ∑ j ∈ Finset.Ico 1 3, code (fun _ => true) j ≠ true ∧
    restriction (0 : BooleanFunction (2 + 3)) 0 4 = false :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    sum_first_code (by decide) (by decide) 0,
    sum_second_code (by decide) (by decide) 2,
    second_eq_false_of_first (by decide : first 1 1 0 = true),
    by decide,
    restriction_two_pow 0 0⟩

/-! ### Circuit families -/

private def notGate : Circuit signature 1 1 := Circuit.oneGate .not (fun _ => 0)
private def andGate : Circuit signature 1 1 := ⟨.gate (.gate .empty
  ⟨.const true, Fin.elim0⟩) ⟨.and, fun i => if i = 0 then .input 0 else .gate 0⟩, fun _ => .gate 1⟩

-- Different members keep their own costs; the constant is charged by size but not by
-- nonconstant cost; the empty family has no gates.
example :
    (Circuit.parallelFamily ![notGate, andGate]).size = 3 ∧
    (Circuit.parallelFamily ![notGate, andGate]).program.cost nonconstantCost = 2 ∧
    (Circuit.parallelFamily ![notGate, andGate]).eval interpretation ![false, true] =
      ![true, true] ∧
    (Circuit.parallelFamily (Fin.elim0 : Fin 0 → Circuit signature 3 2)).size = 0 :=
  ⟨by simp [notGate, andGate, Fin.sum_univ_two],
    by rw [Circuit.cost_program_parallelFamily]; rfl,
    by decide,
    by simp⟩

/-! ### One layer -/

/-- A function of no inputs is a constant, which has one copy of size one. -/
private theorem complexity_directProduct_zero_inputs (g : BooleanFunction 0) :
    complexity interpretation (directProduct g 1) ≤ 1 :=
  complexity_directProduct_one_le.trans
    (Synthesis.of_forall_eq_const (s := inputs 0) (g ![])
      fun _ => congrArg g (Subsingleton.elim _ _)).complexity_le

-- Two copies of negation on one input, and four copies of conjunction on two inputs.
example : complexity interpretation (directProduct (fun x : BitString 1 => !x 0) (2 * 1)) ≤
    (2 ^ 1 + 1) * 1 + 1 * layerOverhead 1 0 :=
  complexity_directProduct_two_mul_le complexity_directProduct_zero_inputs _

example : complexity interpretation (directProduct (fun x : BitString 2 => x 0 && x 1) (2 ^ 2)) ≤
    (2 ^ 1 + 1) ^ 2 * (1 + 2 * 2 ^ 2 * layerOverhead 1 1) :=
  complexity_directProduct_two_pow_le (p := 1) (m := 0) (L := 1) (H := layerOverhead 1 1)
    complexity_directProduct_zero_inputs 2 _ rfl
    (fun e he => layerOverhead_mono (by omega)) _

/-! ### Copy depths -/

-- Single copies: Lupanov's coefficient one.
example : IsUhligDepth fun _ => 0 := fun _ => Eventually.of_forall fun _ => by simp

/-- `n / log₂² n` layers satisfy the depth condition, so `2 ^ (n / log₂² n)` copies of any
function, a superpolynomial number, fit within the asymptotic single-copy ceiling `2 ^ n / n`. -/
theorem isUhligDepth_div_log_sq : IsUhligDepth fun n => n / Nat.log 2 n ^ 2 := by
  intro c
  filter_upwards [eventually_ge_atTop (2 ^ (c + 1))] with n hn
  have hlog : c + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  set L := Nat.log 2 n
  calc c * (n / L ^ 2) * L ≤ L * (n / L ^ 2) * L := by gcongr; omega
    _ = n / L ^ 2 * L ^ 2 := by ring
    _ ≤ n := Nat.div_mul_le_self n _

/-- With `n / log₂ n` layers the depth condition fails: the multiplier two is never met. -/
theorem not_isUhligDepth_div_log : ¬ IsUhligDepth fun n => n / Nat.log 2 n := by
  intro h
  obtain ⟨n, hn, h4⟩ := ((h 2).and (eventually_ge_atTop 4)).exists
  simp only at hn
  have hL : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
  have hlt : n < n / Nat.log 2 n * Nat.log 2 n + Nat.log 2 n := Nat.lt_div_mul_add hL
  have hsmall : 2 * Nat.log 2 n ≤ n :=
    (Nat.mul_le_pow (by decide : 2 ≠ 1) _).trans (Nat.pow_log_le_self 2 (by omega))
  have e : 2 * (n / Nat.log 2 n) * Nat.log 2 n = 2 * (n / Nat.log 2 n * Nat.log 2 n) := by ring
  omega

-- A fixed parity family at the full superpolynomial copy budget, with scale factor two.
example : ∀ᶠ (n : ℕ) in atTop,
    ((2 * n : ℕ) : ℕ∞) * massComplexity (parity n) (2 ^ (n / Nat.log 2 n ^ 2)) ≤
      ((2 + 1) * 2 ^ n : ℕ) := by
  filter_upwards [eventually_mul_massComplexity_le isUhligDepth_div_log_sq 2] with n hn
  exact hn (parity n) _ le_rfl

-- Zero copies cost nothing even for the nonconstant parity function.
example : massComplexity (parity 5) 0 = 0 := massComplexity_zero

end CslibFrontierTests.MassProduction.Uhlig
