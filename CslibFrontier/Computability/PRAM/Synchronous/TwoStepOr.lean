/-
Copyright (c) 2027 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Synchronous.Random
public import Mathlib.Probability.UniformOn
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.IntervalCases

/-!
# OR in two synchronous CREW steps

Six processors suffice for thirteen bits with error at most one third on each input.
Cell zero starts with the first bit. Pair the other twelve positions, padding with
false. Sample one position in each pair independently and uniformly. Pick one of
the six sampled bits uniformly to set cell zero if true. The other five compete
on a ring.

On one outcome of an independent uniform trit the direct processor sets cell
zero unconditionally in step one. Every tape uses the same input and output
conventions. The final value in cell zero is the answer.

With fixed addresses and no automatic acceptance the same program distinguishes
zero from every singleton on seven bits. It may err on denser inputs, but its writes
remain legal. Both thresholds are exact by the block sensitivity bounds.

## Main results

* `TwoStepOr.exists_execution` gives the six-processor construction with bit cells.
* `two_step_randomized_or_iff` proves the exact threshold for a public random tape.
* `two_step_detector_iff` proves the exact threshold for singleton detection.

## References

These finite thresholds are independent formulations. We use the general lower bounds
in `Sensitivity` and `Random` for the converse directions.
-/

public section

namespace Cslib.PRAM.Synchronous

open BitString QueryComplexity Finset MeasureTheory ProbabilityTheory

namespace TwoStepOr

/-! ## The five-way contest

On the ring a set bit wins if the next two bits are clear. Of any two distinct
positions one lies in the other's next two, so at most one processor wins.
-/

private def wins (x : BitString 5) (i : Fin 5) : Bool :=
  x i && !(x (i + 1) || x (i + 1 + 1))

private theorem winner_unique (x : BitString 5) (i j : Fin 5)
    (hi : wins x i) (hj : wins x j) : i = j := by
  have cover (a b : Fin 5) :
      a = b ∨ a = b + 1 ∨ a = b + 1 + 1 ∨ b = a + 1 ∨ b = a + 1 + 1 := by
    decide +revert
  simp [wins] at hi hj
  grind

/-- Position `b` writes directly. The other slots follow it in cyclic order. -/
private def test (x : BitString 6) (b : Fin 6) : Bool :=
  x b || decide (∃ j, wins (fun i => x (b + i.succ)) j)

private theorem test_zero (b : Fin 6) : test (fun _ => false) b = false := by
  simp [test, wins]

private theorem test_single (a b : Fin 6) : test (fun i => decide (i = a)) b = true := by
  decide +revert +kernel

/-- With one or two set bits, every choice of direct writer succeeds. With
three or more, at least three choices succeed directly. Check the 64 masks. -/
private theorem test_half (x : BitString 6) (hx : ∃ i, x i = true) :
    3 ≤ weight (test x) := by
  decide +revert +kernel

/-! ## A two-step execution

An embedding selects six distinct addresses, shifted by one to leave cell zero
free. In step one, each active ring processor writes `true` to its predecessor.
The processor retains its own bit. In step two it reads its successor's cell,
which now holds the OR of the two following bits. Only a winner writes.
-/

variable {n : ℕ}

/-- The initial contents when both input symbols and cells are bits. -/
private def initial (x : BitString n) (j : ℕ) : Bool :=
  zeroExtend x (Fin.last j)

section Program

-- Processor `none` handles slot `b`. Processor `some i` handles ring position `i`.
variable (slots : Fin 6 ↪ ℕ) (b : Fin 6)

private def site (i : Fin 5) : ℕ := slots (b + i.succ) + 1

private def source : Option (Fin 5) → ℕ
  | none => slots b + 1
  | some i => site slots b i

private def route : Option (Fin 5) → ℕ
  | none => 0
  | some i => site slots b (i - 1)

private theorem route_injective : Function.Injective (route slots b) := by
  rintro (_ | i) (_ | j) eq
  · rfl
  · simp [route, site] at eq
  · simp [route, site] at eq
  · simpa [route, site] using eq

variable (bonus : Bool)

private def machine : Machine (Option (Fin 5)) (Clocked Bool) Bool where
  init _ := ⟨0, false⟩
  read i q :=
    if q.time = 0 then source slots b i else i.elim 0 fun j => site slots b (j + 1)
  update i q word :=
    ⟨q.time + 1, if q.time = 0 then (i.isNone && bonus) || word
      else i.isSome && q.value && !word⟩
  target i q := if q.value then some (if q.time = 1 then route slots b i else 0) else none
  emit _ _ := true
  input := id
  blank := false
  out := id

variable (x : BitString n)

private def live (i : Option (Fin 5)) : Bool :=
  (i.isNone && bonus) || initial x (source slots b i)

private def ringBits (i : Fin 5) : Bool := initial x (site slots b i)

private def middle (a : ℕ) : Bool :=
  initial x a || decide (∃ i, route slots b i = a ∧ live slots b bonus x i = true)

private theorem middle_route (i : Option (Fin 5)) :
    middle slots b bonus x (route slots b i) =
      (initial x (route slots b i) || live slots b bonus x i) := by
  simp [middle, (route_injective slots b).eq_iff]

private theorem middle_site (i : Fin 5) :
    middle slots b bonus x (site slots b i) =
      (ringBits slots b x i || ringBits slots b x (i + 1)) := by
  have h := middle_route slots b bonus x (some (i + 1))
  simp only [route, add_sub_cancel_right] at h
  exact h

private def last : Option (Fin 5) → Bool
  | none => false
  | some i => wins (ringBits slots b x) i

private def state : ℕ → Option (Fin 5) → Clocked Bool
  | 0, _ => ⟨0, false⟩
  | 1, i => ⟨1, live slots b bonus x i⟩
  | t + 2, i => ⟨t + 2, last slots b x i⟩

private def cell : ℕ → ℕ → Bool
  | 0, a => initial x a
  | 1, a => middle slots b bonus x a
  | _ + 2, a => middle slots b bonus x a || decide (a = 0 ∧ ∃ i, wins (ringBits slots b x) i)

private theorem first_write (i : Option (Fin 5)) (a : ℕ) :
    (machine slots b bonus).target i (state slots b bonus x 1 i) = some a ↔
      live slots b bonus x i ∧ route slots b i = a := by
  simp [machine, state]

private theorem second_write (i : Option (Fin 5)) (a : ℕ) :
    (machine slots b bonus).target i (state slots b bonus x 2 i) = some a ↔
      last slots b x i ∧ 0 = a := by
  simp [machine, state]

private def run (n : ℕ) : Execution (machine slots b bonus) n 2 where
  state t i x := state slots b bonus x t i
  cell t j x := cell slots b bonus x t j
  legal x := {
    start _ := rfl
    load _ := rfl
    read t ht i := by
      interval_cases t
      · rfl
      · cases i with
        | none => rfl
        | some i =>
          simp [machine, state, cell, last, middle_site, wins, ringBits, live, source]
    exclusive t ht i j a hi hj := by
      interval_cases t <;> simp only [Nat.reduceAdd, first_write, second_write] at hi hj
      · exact route_injective slots b (hi.2.trans hj.2.symm)
      · cases i <;> cases j <;>
          simp only [last, Bool.false_eq_true, false_and, Option.some.injEq] at hi hj ⊢
        exact winner_unique _ _ _ hi.1 hj.1
    write t ht i a hi := by
      interval_cases t <;> simp only [Nat.reduceAdd, first_write, second_write] at hi
      · simp [← hi.2, cell, middle_route, hi.1, machine]
      · obtain ⟨h, rfl⟩ := hi
        cases i with
        | none => contradiction
        | some i =>
          have win : ∃ j, wins (ringBits slots b x) j := ⟨i, h⟩
          simp [machine, cell, win]
    keep t ht a miss := by
      interval_cases t
      · have quiet : ¬∃ i, route slots b i = a ∧ live slots b bonus x i = true := by
          rintro ⟨i, rfl, on⟩
          exact miss i (by simp [first_write, on])
        simp [cell, middle, quiet]
      · have quiet : ¬(a = 0 ∧ ∃ i, wins (ringBits slots b x) i) := by
          rintro ⟨rfl, i, win⟩
          exact miss (some i) (by simp [second_write, last, win])
        simp [cell, quiet]
  }

private theorem answer :
    (run slots b bonus n).output x =
      (bonus || (initial x 0 || test (fun i => initial x (slots i + 1)) b)) := by
  have h : middle slots b bonus x 0 = (initial x 0 || (bonus || initial x (slots b + 1))) :=
    middle_route slots b bonus x none
  simp only [Execution.output, machine, run, cell, h, true_and, id_eq, Bool.or_assoc]
  rw [Bool.or_left_comm (initial x 0) bonus]
  rfl

end Program

/-! ## Singleton detection

Use the first six nonzero addresses in order, with no randomization. -/

private theorem singleton (fits : n ≤ 7) (i : Fin n) :
    (run Fin.valEmbedding 0 false n).output (fun j => decide (j = i)) = true := by
  rw [answer]
  by_cases root : i.val = 0
  · have pos : 0 < n := by omega
    have first : initial (fun j => decide (j = i)) 0 = true := by
      rw [initial, last_zeroExtend_succ pos, decide_eq_true_eq]
      exact Fin.ext root.symm
    rw [first, Bool.true_or, Bool.false_or]
  · let a : Fin 6 := ⟨i.val - 1, by omega⟩
    have sample : (fun j : Fin 6 => initial (fun k : Fin n => decide (k = i)) (j.val + 1)) =
        (fun j => decide (j = a)) := by
      funext j
      simp only [initial, zeroExtend, Fin.val_last, Fin.ext_iff, a]
      split
      · rw [decide_eq_decide]
        omega
      · rw [eq_comm, decide_eq_false_iff_not]
        omega
    simp only [Fin.valEmbedding_apply, sample, test_single, Bool.or_true]

-- Three set bits can block each other on the ring, so this detector can miss a positive input.
private example :
    ∃ x : BitString 7, threshold 7 1 x = true ∧
      (run Fin.valEmbedding 0 false 7).output x = false := by
  refine ⟨fun i => decide (i = 3 ∨ i = 5 ∨ i = 6), ?_, ?_⟩
  · rw [threshold_one_right, decide_eq_true_eq]
    exact ⟨3, by decide⟩
  · rw [answer]
    decide +kernel

end TwoStepOr

open TwoStepOr in
/-- A deterministic two-step computation can reject zero and accept every singleton
exactly up to seven bits. On heavier inputs only legality is required. -/
theorem two_step_detector_iff {n : ℕ} :
    (∃ f : BooleanFunction n, Computes 2 f ∧ f (fun _ => false) = false ∧
      ∀ i : Fin n, f (fun j => decide (j = i)) = true) ↔ n ≤ 7 := by
  constructor
  · rintro ⟨f, computes, zero, single⟩
    have sensitive (i : Fin n) (_ : i ∈ univ) : IsSensitiveCoord f (fun _ => false) i := by
      have eq : Function.update (fun _ => false) i true = fun j => decide (j = i) := by
        funext j
        by_cases h : j = i <;> simp [h]
      simp [IsSensitiveCoord, eq, zero, single]
    have bound := (card_le_sensitivity_of_forall_isSensitiveCoord sensitive).trans
      ((sensitivity_le_blockSensitivity _).trans computes.blockSensitivity_le)
    rw [card_univ, Fintype.card_fin] at bound
    exact bound
  · intro fits
    refine ⟨_, ⟨_, _, _, _, run Fin.valEmbedding 0 false n, rfl⟩, ?_, singleton fits⟩
    rw [answer]
    simp [initial, zeroExtend, test_zero]

namespace TwoStepOr

variable {n : ℕ}

/-! ## Pairing the samples

Each of the six choices selects one member of a pair. Fix a pair containing
a set bit. Toggle just that choice. If another slot is set, both masks win
on at least three placements. Otherwise one mask is a singleton and wins on
all six. This argument does not require the test to be monotone.
-/

@[simps] private def picks (d : BitString 6) : Fin 6 ↪ ℕ where
  toFun i := 2 * i.val + (d i).toNat
  inj' := by
    intro i j h
    dsimp only at h
    have := (d i).toNat_le
    have := (d j).toNat_le
    apply Fin.ext
    omega

private def sample (x : BitString n) (d : BitString 6) : BitString 6 :=
  fun i => initial x (picks d i + 1)

private def trial (x : BitString n) : BitString 6 × Fin 6 → Bool
  | (d, b) => initial x 0 || test (sample x d) b

private theorem pair_hits (x y : BitString 6) (i : Fin 6)
    (agree : ∀ j, j ≠ i → x j = y j) (on : x i ∨ y i) :
    6 ≤ weight (test x) + weight (test y) := by
  by_cases other : ∃ j, j ≠ i ∧ x j = true
  · obtain ⟨j, ne, hj⟩ := other
    exact Nat.add_le_add (test_half x ⟨j, hj⟩) (test_half y ⟨j, (agree j ne).symm.trans hj⟩)
  push Not at other
  have full (z : BitString 6) (hit : z i) (off : ∀ j, j ≠ i → z j ≠ true) :
      weight (test z) = 6 := by
    have single : z = fun j => decide (j = i) := by
      funext j
      by_cases h : j = i
      · simp [h, hit]
      · simp [h, Bool.eq_false_iff.mpr (off j h)]
    simp [single, weight, test_single]
  rcases on with a | a
  · exact (full x a other).ge.trans (Nat.le_add_right _ _)
  · exact (full y a fun j ne => (agree j ne) ▸ other j ne).ge.trans (Nat.le_add_left _ _)

private theorem coverage (x : BitString n) (fits : n ≤ 13) (h : threshold n 1 x = true) :
    Fintype.card (BitString 6 × Fin 6) ≤ 2 * weight (trial x) := by
  cases first : initial x 0 with
  | true => simp [weight, trial, first]
  | false =>
    rw [threshold_one_right, decide_eq_true_eq] at h
    obtain ⟨j, hj⟩ := h
    have active : initial x j.val = true := by simp [initial, zeroExtend, hj]
    have pos : 0 < j.val := Nat.pos_of_ne_zero fun e => by
      simp [e, first] at active
    let i : Fin 6 := ⟨(j.val - 1) / 2, by omega⟩
    let score (d : BitString 6) := weight (test (sample x d))
    have paired (d : BitString 6) : 6 ≤ score d + score (flipBlock {i} d) := by
      apply pair_hits _ _ i
      · intro k ne
        simp [sample, ne]
      · have hit : picks d i + 1 = j.val ∨ picks (flipBlock {i} d) i + 1 = j.val := by
          simp only [picks_apply, flipBlock_apply_of_mem (mem_singleton_self i)]
          cases d i <;> simp [i] <;> omega
        unfold sample
        rcases hit with hit | hit
        · exact Or.inl (hit.symm ▸ active)
        · exact Or.inr (hit.symm ▸ active)
    have reindex : ∑ d, score (flipBlock {i} d) = ∑ d, score d :=
      Fintype.sum_equiv (flipBlock_involutive {i}).toPerm _ _ fun _ => rfl
    have total := sum_le_sum (s := univ) fun d _ => paired d
    rw [sum_add_distrib, reindex, ← two_mul, sum_const, card_univ, smul_eq_mul] at total
    rw [weight_eq_sum_toNat, Fintype.sum_prod_type]
    simpa only [trial, first, Bool.false_or, Fintype.card_prod, Fintype.card_fin,
      score, weight_eq_sum_toNat] using total

/-! ## A one-third error budget

With probability one third, accept unconditionally. Otherwise use the trial.
On zero only the first branch errs. On a positive input at most half the trials
miss, so the total probability of error is at most two thirds times one half.
-/

private theorem trial_error (x : BitString n) (fits : n ≤ 13) :
    (uniformOn Set.univ).real {w : Fin 3 × BitString 6 × Fin 6 |
      (decide (w.1 = 0) || trial x w.2) ≠ threshold n 1 x} ≤ 1 / 3 := by
  let bad (w : Fin 3 × BitString 6 × Fin 6) :=
    (decide (w.1 = 0) || trial x w.2) != threshold n 1 x
  have count : 3 * weight bad ≤ Fintype.card (Fin 3 × BitString 6 × Fin 6) := by
    rw [weight_eq_sum_toNat, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.card_prod, Fintype.card_fin]
    cases h : threshold n 1 x with
    | false =>
      have off : ∀ w, trial x w = false := by
        intro w
        simp only [threshold_one_right, decide_eq_false_iff_not, not_exists] at h
        rw [show x = fun _ => false from funext fun i => Bool.eq_false_iff.mpr (h i)]
        unfold trial sample
        simp [initial, zeroExtend, test_zero]
      simp [bad, h, off]
    | true =>
      have hits := coverage x fits h
      have misses := weight_not_add (trial x)
      have few : 2 * weight (fun w => !trial x w) ≤ Fintype.card (BitString 6 × Fin 6) := by
        omega
      simpa [bad, h, weight_eq_sum_toNat, two_mul] using Nat.mul_le_mul_left 3 few
  have event : {w : Fin 3 × BitString 6 × Fin 6 |
      (decide (w.1 = 0) || trial x w.2) ≠ threshold n 1 x} =
      ↑(univ.filter fun w => bad w = true) := by
    ext w
    simp [bad]
  rw [event, measureReal_def, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by norm_num), one_mul, mul_comm]
  exact_mod_cast count

/-- A uniform tape of 1,152 outcomes suffices. One processor writes directly,
the other five form the ring. Every tape uses bit cells with false padding
and reports the value in cell zero without any decoding. -/
theorem exists_execution (fits : n ≤ 13) :
    ∃ r : RandomExecution (uniformOn (Set.univ : Set (Fin 3 × BitString 6 × Fin 6)))
        (Option (Fin 5)) (Clocked Bool) Bool n 2,
      (∀ w, (r.machine w).input = id ∧ (r.machine w).blank = false ∧ (r.machine w).out = id) ∧
      r.ErrorAtMost (threshold n 1) (1 / 3) := by
  let r : RandomExecution (uniformOn (Set.univ : Set (Fin 3 × BitString 6 × Fin 6)))
      (Option (Fin 5)) (Clocked Bool) Bool n 2 := {
    machine := fun (a, d, b) => machine (picks d) b (decide (a = 0))
    trace := fun (a, d, b) => (run (picks d) b (decide (a = 0)) n).toTrace
    legal x := Filter.Eventually.of_forall fun (a, d, b) =>
      (run (picks d) b (decide (a = 0)) n).legal x
    measurable _ := measurable_of_finite _
  }
  refine ⟨r, fun _ => ⟨rfl, rfl, rfl⟩, fun x => ?_⟩
  have law (w : Fin 3 × BitString 6 × Fin 6) :
      r.table w x = (decide (w.1 = 0) || trial x w.2) := by
    obtain ⟨a, d, b⟩ := w
    exact answer (picks d) b (decide (a = 0)) x
  simp only [law]
  exact trial_error x fits

end TwoStepOr

/-- At error at most one third on each input, the exact two-step OR capacity is
thirteen bits. The converse allows any tape law and unrestricted hardware. -/
theorem two_step_randomized_or_iff {n : ℕ} :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (I Q W : Type) (r : RandomExecution μ I Q W n 2),
      r.ErrorAtMost (threshold n 1) (1 / 3)) ↔ n ≤ 13 := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, r, h⟩
    have bound := r.or_lower h
    change n + 1 ≤ 2 * 7 at bound
    omega
  · intro fits
    obtain ⟨r, _, h⟩ := TwoStepOr.exists_execution fits
    exact ⟨_, _, _, _, _, _, _, r, h⟩

end Cslib.PRAM.Synchronous
