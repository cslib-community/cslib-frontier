/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Inversion.LowerBound
public import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.BitString.Weight.ZeroExtend
import Mathlib.Tactic.Linarith

/-!
# Signed monotone decompositions of circuits with few negations

A circuit with at most q NOT gates has an exact pointwise expression as the sum of
2^q monotone tests minus the sum of 2^q - 1 such tests. Each test is a native DAG
with at most the original size plus q + 1 gates, including constants. Thus a separator
forces a weighted two-sided distinguishing inequality, even for incomparable inputs.

This uses the rank cuts in [Nunley2026, §11, p. 18] for the Boolean NOT case and the
freezing argument of [Sheshadri2026Sunflowers, §10, Theorem 17, p. 30]. We charge a
constant for each frozen NOT and an additional constant for the rank-only comparisons.
The signed identity and the two-sided application here are our derivation. Unlike
`exists_monotone_boundary_cover_of_notCount`, the identity holds on every input and
does not assert a depth or binary-cost bound.

## Main results

* `exists_signed_decomposition` supplies the positive and negative families.
* `margin_of_separator` tests a separator against arbitrary laws on two finite supports.

## References

* [J. Nunley, *Monotone clique circuits, oracle wires and limited negations*][Nunley2026]
* [K. Sheshadri, *Derandomized sunflowers with sharp independence and a square-root
  exponent for monotone circuits*][Sheshadri2026Sunflowers]
-/

namespace Cslib.Circuits.Boolean.Signed
open Cslib.BitString Finset Convexity Cslib.Circuits
variable {n g m s t q : ℕ}

/-- A Boolean function computed by a zero-NOT De Morgan circuit of total size at most s. -/
@[expose] public def IsTest (s : ℕ) (f : BitString n → Bool) : Prop :=
  ∃ c : Circuit signature n 1, c.size ≤ s ∧ c.program.cost notCost = 0 ∧
    ∀ x, c.eval interpretation x 0 = f x

/-- Tests are indexed by their functions, identifying all equivalent implementations. -/
public abbrev Test (n s : ℕ) := {f : BitString n → Bool // IsTest s f}

public theorem IsTest.mono {f : BitString n → Bool} (h : IsTest s f) (le : s ≤ t) :
    IsTest t f := by
  obtain ⟨c, bound, zero, eq⟩ := h
  exact ⟨c, bound.trans le, zero, eq⟩

public theorem IsTest.monotone {f : BitString n → Bool} (h : IsTest s f) : Monotone f := by
  obtain ⟨c, _, zero, eq⟩ := h
  obtain ⟨rank, hr, lt⟩ := exists_descentRank_lt_two_pow_negationCost c
  simp only [negationCost_eq_notCost, zero, pow_zero] at lt
  intro x y le
  rw [← eq, ← eq]
  exact hr.preserves_eq le (by have := lt x; have := lt y; omega) 0

private theorem rank_lt (p : Program signature n g) (x : BitString n) :
    transcriptRank p x < 2 ^ p.cost notCost := by
  rw [← negationCost_eq_notCost]
  exact (transcriptRank_spec p).2 x

abbrev Prog (n g : ℕ) := Program signature n g
abbrev val (p : Prog n g) (x : BitString n) := p.trace interpretation x

def frozen : {g : ℕ} → Prog n g → ℕ → Prog n g
  | _, .empty, _ => .empty
  | _, .gate p l, t => if l.op = .not then
    (frozen p (t / 2)).gate ⟨.const (decide (t % 2 = 0)), Fin.elim0⟩
    else (frozen p t).gate l

def Contains (b : Prog n m) (p : Prog n g) :=
  ∀ i, ∃ j, ∀ x, val b x j = val p x i

theorem frozen_cost (p : Prog n g) (t : ℕ) : (frozen p t).cost notCost = 0 := by
  induction p generalizing t with
  | empty => rfl
  | gate p l ih =>
    obtain ⟨op, v⟩ := l
    cases op <;> simp [frozen, Program.cost_gate, ih, notCost]

theorem rank_not (p : Prog n g) (v : Fin (signature.Arity .not) → Wire n g) (x : BitString n) :
    transcriptRank (p.gate ⟨.not, v⟩) x = 2 * transcriptRank p x + (val p x (v 0)).toNat := by
  rw [transcriptRank, dite_eq_left rfl]
  rfl

theorem frozen_exact (p : Prog n g) (x : BitString n) (w : Wire n g) :
    val (frozen p (transcriptRank p x)) x w = val p x w := by
  induction p with
  | empty => rfl
  | @gate g p l ih =>
    by_cases hn : l.op = .not
    · obtain ⟨op, v⟩ := l
      change op = .not at hn
      subst op
      rw [rank_not, frozen, ite_eq_left rfl]
      have := Bool.toNat_le (val p x (v 0))
      rw [show (2 * transcriptRank p x + (val p x (v 0)).toNat) / 2 = transcriptRank p x by omega]
      induction w using Wire.lastCases with
      | castSucc w =>
        unfold val
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact ih w
      | last =>
        unfold val
        rw [Program.trace_gate_last, Program.trace_gate_last]
        change decide ((2 * transcriptRank p x + (val p x (v 0)).toNat) % 2 = 0) = !(val p x (v 0))
        cases val p x (v 0) <;> simp
    · rw [transcriptRank, dite_eq_right hn, frozen, ite_eq_right hn]
      induction w using Wire.lastCases with
      | castSucc w =>
        unfold val
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact ih w
      | last =>
        unfold val
        rw [Program.trace_gate_last, Program.trace_gate_last]
        exact congrArg (interpretation l.op) (funext fun i => ih _)

def cutAt (r t : ℕ) (b : Bool) : Bool := decide (t < r + b.toNat)

def insertBit (t : ℕ) (b w : Bool) :=
  if t % 2 = 0 then b || w else b && w

theorem peel (r t : ℕ) (b w : Bool) :
    cutAt (2 * r + b.toNat) t w = cutAt r (t / 2) (insertBit t b w) := by
  unfold cutAt insertBit
  cases b <;> cases w <;> split <;> simp <;> omega

theorem Contains.drop {b : Prog n m} {p : Prog n g} {l : Line signature n g}
    (h : Contains b (p.gate l)) : Contains b p := by
  intro i
  obtain ⟨j, e⟩ := h i.castSucc
  refine ⟨j, fun x => ?_⟩
  rw [e]
  exact Program.trace_gate_castSucc _ _ _ _ _

theorem Contains.extend {b : Prog n m} {p : Prog n g}
    (h : Contains b p) (l : Line signature n m) : Contains (b.gate l) p := by
  intro i
  obtain ⟨j, e⟩ := h i
  refine ⟨j.castSucc, fun x => ?_⟩
  unfold val
  rw [Program.trace_gate_castSucc]
  exact e x

def combineLine (t : ℕ) (i j : Wire n m) : Line signature n m :=
  if t % 2 = 0 then ⟨.or, fun a => if a.val = 0 then i else j⟩
  else ⟨.and, fun a => if a.val = 0 then i else j⟩

theorem combined (b : Prog n m) (t : ℕ) (i j : Wire n m) (x : BitString n) :
    val (b.gate (combineLine t i j)) x (.gate (Fin.last m)) =
    insertBit t (val b x i) (val b x j) := by
  unfold val insertBit combineLine
  by_cases e : t % 2 = 0
  · rw [ite_eq_left e, ite_eq_left e, Program.trace_gate_last]; rfl
  · rw [ite_eq_right e, ite_eq_right e, Program.trace_gate_last]; rfl

/-- Prepend the decisions of a prefix to an arbitrary tail wire in the
same frozen network. Only a single operation is appended per decision. -/
theorem lift_test (p : Prog n g) (t : ℕ) (valid : t < 2 ^ p.cost notCost) (b : Prog n m)
    (clean : b.cost notCost = 0) (has : Contains b (frozen p t)) (w : Wire n m) :
    IsTest (m + p.cost notCost) (fun x => cutAt (transcriptRank p x) t (val b x w)) := by
  induction p generalizing m b t with
  | empty =>
    cases t with
    | zero =>
      refine ⟨⟨b, fun _ => w⟩, le_rfl, clean, fun x => ?_⟩
      change val b x w = cutAt 0 0 (val b x w)
      cases val b x w <;> rfl
    | succ t =>
      simp [Program.cost_empty] at valid
  | gate p l ih =>
    rw [Program.cost_gate]
    by_cases hn : l.op = .not
    · obtain ⟨op, v⟩ := l
      change op = .not at hn
      subst op
      rw [frozen, ite_eq_left rfl] at has
      obtain ⟨i, ei⟩ := has.drop (v 0)
      let l := combineLine t i w
      have cl : (b.gate l).cost notCost = 0 := by
        rw [Program.cost_gate, clean, zero_add]
        unfold l combineLine
        split <;> rfl
      have lim : t / 2 < 2 ^ p.cost notCost := by
        simp only [Program.cost_gate, notCost, pow_succ] at valid
        omega
      have h := ih (t / 2) lim (b.gate l) cl (has.drop.extend l) (.gate (Fin.last m))
      have e : (fun x => cutAt (transcriptRank (p.gate ⟨.not, v⟩) x) t (val b x w)) =
          fun x => cutAt (transcriptRank p x) (t / 2) (val (b.gate l) x (.gate (Fin.last m))) := by
        funext x
        unfold l
        rw [rank_not, peel, combined, ei]
        by_cases same : transcriptRank p x = t / 2
        · rw [← same, frozen_exact]
        · unfold cutAt
          have := Bool.toNat_le (insertBit t (val p x (v 0)) (val b x w))
          have := Bool.toNat_le (insertBit t (val (frozen p (t / 2)) x (v 0)) (val b x w))
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          omega
      rw [e]
      exact h.mono (by change m + 1 + p.cost notCost ≤ m + (p.cost notCost + 1); omega)
    · rw [frozen, ite_eq_right hn] at has
      have e (x) : transcriptRank (p.gate l) x = transcriptRank p x := by
        rw [transcriptRank, dite_eq_right hn]
      simp only [e]
      have zero : notCost l.op = 0 := by cases h : l.op <;> simp_all [notCost]
      rw [Program.cost_gate, zero, add_zero] at valid
      exact (ih t valid b clean has.drop w).mono (by omega)

/-- Constant outputs need a single counted gate and no negations. -/
public theorem IsTest.const (b : Bool) (hs : 1 ≤ s) : IsTest s (fun _ : BitString n => b) := by
  refine ⟨Circuit.oneGate (σ := signature) (.const b) Fin.elim0, by simpa using hs, ?_, ?_⟩
  · rw [Circuit.cost_program_oneGate]; rfl
  · intro x; rw [Circuit.eval_oneGate]; rfl

private theorem output_cut (c : Circuit signature n 1) (t : ℕ)
    (bound : c.size + c.program.cost notCost + 1 ≤ s) :
    IsTest s (fun x => cutAt (transcriptRank c.program x) t (c.eval interpretation x 0)) := by
  by_cases ht : t < 2 ^ c.program.cost notCost
  · have sm := lift_test c.program t ht _ (frozen_cost c.program t)
      (fun i => ⟨i, fun _ => rfl⟩) (c.outputs 0)
    have e (x : BitString n) :
        cutAt (transcriptRank c.program x) t (val (frozen c.program t) x (c.outputs 0)) =
          cutAt (transcriptRank c.program x) t (c.eval interpretation x 0) := by
      by_cases same : t = transcriptRank c.program x
      · rw [same, frozen_exact]; rfl
      have := Bool.toNat_le (val (frozen c.program t) x (c.outputs 0))
      have := Bool.toNat_le (c.eval interpretation x 0)
      unfold cutAt
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      omega
    simp only [e] at sm
    exact sm.mono (by omega)
  · have off (x : BitString n) :
        cutAt (transcriptRank c.program x) t (c.eval interpretation x 0) = false := by
      have := rank_lt c.program x
      have := Bool.toNat_le (c.eval interpretation x 0)
      exact decide_eq_false (by omega)
    simp only [off]
    exact IsTest.const false (by omega)

private theorem rank_cut (c : Circuit signature n 1) (t : ℕ)
    (bound : c.size + c.program.cost notCost + 1 ≤ s) :
    IsTest s (fun x => decide (t < transcriptRank c.program x)) := by
  by_cases ht : t < 2 ^ c.program.cost notCost
  · let line : Line signature n c.size := ⟨.const false, Fin.elim0⟩
    let p := (frozen c.program t).gate line
    have clean : p.cost notCost = 0 := by
      unfold p
      rw [Program.cost_gate, frozen_cost, zero_add]
      rfl
    have hp : Contains p (frozen c.program t) :=
      Contains.extend (fun i => ⟨i, fun _ => rfl⟩) line
    have out (x : BitString n) : val p x (.gate (Fin.last c.size)) = false := by
      unfold val p
      rw [Program.trace_gate_last]
      rfl
    have sm := lift_test c.program t ht p clean hp (.gate (Fin.last c.size))
    simp only [out, cutAt, Bool.toNat_false, add_zero] at sm
    exact sm.mono (by omega)
  · have off (x : BitString n) : decide (t < transcriptRank c.program x) = false :=
      decide_eq_false (by have := rank_lt c.program x; omega)
    simp only [off]
    exact IsTest.const false (by omega)

/-- Exact signed decomposition. The negative family is empty when q is zero.
The bound counts gates separately in each test. -/
public theorem exists_signed_decomposition (c : Circuit signature n 1)
    (hq : c.program.cost notCost ≤ q) (hs : c.size + q + 1 ≤ s) :
    ∃ (G : Fin (2 ^ q) → Test n s) (T : Fin (2 ^ q - 1) → Test n s),
      ∀ x, weight (fun i => (G i).val x) =
        weight (fun i => (T i).val x) + (c.eval interpretation x 0).toNat := by
  have bound : c.size + c.program.cost notCost + 1 ≤ s := by omega
  refine ⟨fun i => ⟨_, output_cut c i.val bound⟩, fun i => ⟨_, rank_cut c i.val bound⟩, ?_⟩
  intro x
  have cap := (rank_lt c.program x).trans_le (Nat.pow_le_pow_right (by decide) hq)
  have := Bool.toNat_le (c.eval interpretation x 0)
  unfold cutAt
  rw [weight_decide_lt (by omega), weight_decide_lt (by omega)]


/-- Acceptance probability of a test under a distribution on a finite sample space. -/
@[expose] public noncomputable def acceptance {Y : Finset (BitString n)}
    (p : StdSimplex ℝ ↥Y) (h : Test n s) : ℝ :=
  ∑ x : Y, p.weights x * ((h.val x.val).toNat : ℝ)

/-- The weighted two-sided test criterion. The laws need not arise from
comparable pairs. The bounds a and b may be optimized independently. -/
@[expose] public def HasMargin (Y Z : Finset (BitString n)) (s q : ℕ) : Prop :=
  ∀ (p : StdSimplex ℝ ↥Y) (r : StdSimplex ℝ ↥Z) (a b : ℝ),
    (∀ h : Test n s, acceptance p h - acceptance r h ≤ a) →
    (∀ h : Test n s, acceptance r h - acceptance p h ≤ b) →
    1 ≤ (2 ^ q : ℝ) * a + ((2 ^ q : ℝ) - 1) * b

private theorem total {Y : Finset (BitString n)} {l : ℕ}
    (p : StdSimplex ℝ ↥Y) (G : Fin m → Test n s) (T : Fin l → Test n s)
    (b : Bool) (eq : ∀ x : Y, weight (fun i => (G i).val x.val) =
      weight (fun i => (T i).val x.val) + b.toNat) :
    ∑ i, acceptance p (G i) = (∑ i, acceptance p (T i)) + b.toNat := by
  unfold acceptance
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin l)))]
  have e (x : Y) : ∑ i, p.weights x * ((G i).val x.val).toNat =
      (∑ i, p.weights x * ((T i).val x.val).toNat) + p.weights x * b.toNat := by
    have a := eq x
    rw [weight_eq_sum_toNat, weight_eq_sum_toNat] at a
    rw [← mul_sum, ← mul_sum, ← mul_add]
    exact congrArg (p.weights x * ·) (by exact_mod_cast a)
  simp only [e, sum_add_distrib, ← sum_mul, p.total_of_fintype, one_mul]

/-- Every single-output separator passes the signed test at the same
NOT budget, allowing q+1 additional gates per monotone test. -/
public theorem margin_of_separator {Y Z : Finset (BitString n)} (c : Circuit signature n 1)
    (yes : ∀ x ∈ Y, c.eval interpretation x 0 = true)
    (no : ∀ x ∈ Z, c.eval interpretation x 0 = false)
    (hq : c.program.cost notCost ≤ q) (hs : c.size + q + 1 ≤ s) :
    HasMargin Y Z s q := by
  obtain ⟨G, T, eq⟩ := exists_signed_decomposition c hq hs
  intro p r a b fwd rev
  have pos := total p G T true fun x => (eq x.val).trans (by rw [yes x.val x.property])
  have neg := total r G T false fun x => (eq x.val).trans (by rw [no x.val x.property])
  have f := sum_le_sum (s := univ) (fun i _ => fwd (G i))
  have g := sum_le_sum (s := univ) (fun i _ => rev (T i))
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_two_pow (n := q)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at f g
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at pos neg
  linarith

-- A downward transition uses the negative family. With no NOT gate
-- the all-zero input cannot be accepted and the all-one input rejected.
example : HasMargin {(fun _ : Fin 1 => false)} {(fun _ : Fin 1 => true)} 3 1 := by
  let c : Circuit signature 1 1 := Circuit.oneGate (σ := signature) .not id
  apply margin_of_separator c
  · intro x hx
    rw [Finset.mem_singleton.mp hx, Circuit.eval_oneGate]
    rfl
  · intro x hx
    rw [Finset.mem_singleton.mp hx, Circuit.eval_oneGate]
    rfl
  · rw [Circuit.cost_program_oneGate]
    exact le_rfl
  · simp [c]

end Cslib.Circuits.Boolean.Signed
