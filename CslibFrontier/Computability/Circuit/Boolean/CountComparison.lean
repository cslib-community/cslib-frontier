/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
import CslibFrontier.Computability.Circuit.Boolean.TC0Wires
import CslibFrontier.Computability.Circuit.CompositionLines
import CslibFrontier.Computability.Circuit.FanIn.Cost
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.BitString.WordOps

/-!
# Comparing two counts in constant depth

Libkin's majority gate asks whether the first of two equally long, nonempty rows has at
least as many ones as the second. Flip the second row and take ordinary majority:
a tie now gives exactly half ones.
Conversely, to test whether `m` bits contain at least `j` ones, append a zero and compare
with a row of `m + 1` constants, the first `min j (m + 1)` true. Without the extra place,
`m` ones would pass even when `j = m + 1`.

The difference between a wire list and a graph matters here. A list can count a vote
twice. Deleting the second copy can change the answer. Instead, start from the
polynomial-wire characterization of TC⁰ and give each vote its own unary AND gate.

## Main definitions

* `Cslib.Circuits.Boolean.CountComparison.signature`: ordinary unbounded Boolean gates
  and a gate comparing two positive-length rows.
* `Cslib.Circuits.Boolean.CountComparison.interpretation`: ties count as true.
* `Cslib.Circuits.Boolean.CountComparison.edgeCost`: charge edges, not source vertices.

## Main results

* `Cslib.Circuits.Boolean.mem_TC0_iff_countComparison`: Libkin's definition and the
  library's nonuniform TC⁰ give the same languages.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Definitions 6.2–6.3,
  pp. 89–90, and Definition 8.20, p. 155. We read `k` and `n` in the gate description
  as the same positive row length. The proof of equivalence is a direct argument.
-/

public section

namespace Cslib.Circuits.Boolean

namespace CountComparison

/-- Boolean operations and the comparison of two rows of `m + 1` bits each. -/
inductive Op where
  /-- NOT, AND and OR, including the two constants. -/
  | ac (op : Unbounded.Op)
  /-- The first row has at least as many ones as the second. -/
  | compare (m : ℕ)

/-- The two rows occupy consecutive blocks of argument positions. -/
abbrev Op.arity : Op → ℕ
  | .ac op => op.arity
  | .compare m => (m + 1) + (m + 1)

/-- The basis of [Libkin2004, Definition 8.20]. -/
abbrev signature : Signature := ⟨Op, Op.arity⟩

/-- The comparison accepts equality, not just a strict majority. -/
@[expose] def interpretation : Interpretation signature Bool
  | .ac op, x => Unbounded.interpretation op x
  | .compare m, x =>
    decide (BitString.weight (x ∘ Fin.natAdd (m + 1)) ≤
      BitString.weight (x ∘ Fin.castAdd (m + 1)))

/-- Paths start at depth zero at a constant as well as at an input. -/
@[expose] def edgeCost (op : Op) : ℕ := if op.arity = 0 then 0 else 1

private example :
    interpretation (.compare 1) ![true, false, false, true] = true ∧
    interpretation (.compare 1) ![true, false, true, true] = false := by
  decide +kernel

-- The rows may read the same bit from two vertices, but not twice from one vertex.
private example :
    let two : Circuit signature 2 1 := Circuit.oneGate (.compare 0) id
    let one : Circuit signature 1 1 := Circuit.oneGate (.compare 0) (fun _ => 0)
    (∀ b : Bool, two.eval interpretation (fun _ => b) 0 = true) ∧
      (∀ i, Function.Injective (two.program.lines i).wires) ∧
      ¬ ∀ i, Function.Injective (one.program.lines i).wires := by
  decide +kernel

-- A new vertex for every position, including the constants.
private def pins (m j : ℕ) : Fin ((m + 1) + (m + 1)) → Circuit signature m 1 :=
  Fin.append
    (Fin.snoc (fun i : Fin m => Circuit.oneGate (σ := signature) (.ac (.and 1)) fun _ => i)
      (Circuit.oneGate (σ := signature) (.ac (.or 0)) Fin.elim0))
    (fun i : Fin (m + 1) =>
      if i.val < j then Circuit.oneGate (σ := signature) (.ac (.and 0)) Fin.elim0
      else Circuit.oneGate (σ := signature) (.ac (.or 0)) Fin.elim0)

private def ofThreshold : (op : Threshold.Op) → Circuit signature op.arity 1
  | .not => Circuit.oneGate (.ac .not) id
  | .threshold m j =>
    (Circuit.oneGate (σ := signature) (.compare m) id).comp (Circuit.pi (pins m j))

private theorem eval_pins (m j : ℕ) (x : BitString m) :
    (Circuit.pi (pins m j)).eval interpretation x =
      Fin.append (Fin.snoc x false) (fun i : Fin (m + 1) => decide (i.val < j)) := by
  rw [Circuit.eval_pi, funext_iff, Fin.forall_fin_add, Fin.forall_fin_succ']
  constructor
  · simp [pins, interpretation]
  · intro i
    rw [pins, Fin.append_right, Fin.append_right]
    split <;> simp_all [interpretation]

private theorem computes_ofThreshold (op : Threshold.Op) :
    (ofThreshold op).Computes interpretation (single (Threshold.interpretation op)) := by
  intro x
  funext o
  cases op with
  | not => rfl
  | threshold m j =>
    rw [ofThreshold, Circuit.eval_comp, eval_pins, Circuit.eval_oneGate]
    simp only [interpretation, id_eq, Function.comp_def, Fin.append_left, Fin.append_right,
      single_apply, Threshold.interpretation_threshold, threshold_apply, decide_eq_decide]
    have hx := BitString.weight_le_length x
    have hcut : BitString.weight (fun i : Fin (m + 1) => decide (i.val < j)) =
        min j (m + 1) := by
      simp [BitString.weight, Fin.card_filter_val_lt, min_comm]
    rw [hcut, BitString.weight_snoc]
    simp only [Bool.toNat_false, Nat.add_zero]
    omega

private example :
    (ofThreshold (.threshold 0 0)).eval interpretation Fin.elim0 0 = true ∧
    (ofThreshold (.threshold 0 1)).eval interpretation Fin.elim0 0 = false ∧
    (ofThreshold (.threshold 3 4)).eval interpretation ![true, true, true] 0 = false := by
  simp only [computes_ofThreshold _ _, single_apply, Threshold.interpretation_threshold]
  decide +kernel

private theorem pin_spec (m j : ℕ) :
    (∀ a, (pins m j a).size = 1) ∧ (∀ a, (pins m j a).depth = 1) ∧
    (∀ a, (pins m j a).FanInAtMost 1) ∧ (∀ a, ∃ g, (pins m j a).outputs 0 = .gate g) := by
  simp only [← forall_and]
  rw [Fin.forall_fin_add, Fin.forall_fin_succ']
  refine ⟨⟨fun _ => ?_, ?_⟩, fun i => ?_⟩
  · rw [pins, Fin.append_left, Fin.snoc_castSucc]
    exact ⟨rfl, Circuit.depth_oneGate _ _, (Circuit.fanInAtMost_oneGate ..).2 le_rfl,
      Fin.last 0, rfl⟩
  · rw [pins, Fin.append_left, Fin.snoc_last]
    exact ⟨rfl, Circuit.depth_oneGate _ _, (Circuit.fanInAtMost_oneGate ..).2 (Nat.zero_le _),
      Fin.last 0, rfl⟩
  · rw [pins, Fin.append_right]
    split <;> exact ⟨rfl, Circuit.depth_oneGate _ _, (Circuit.fanInAtMost_oneGate ..).2
      (Nat.zero_le _), Fin.last 0, rfl⟩

private theorem bounds_ofThreshold (op : Threshold.Op) :
    (ofThreshold op).size ≤ 2 * op.arity + 3 ∧ (ofThreshold op).depth ≤ 2 := by
  cases op with
  | not => simp [ofThreshold, Threshold.Op.arity]
  | threshold m j =>
    obtain ⟨hs, hd, -⟩ := pin_spec m j
    constructor
    · simp only [ofThreshold, Circuit.size_comp, Circuit.size_pi, hs, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, Circuit.size_oneGate, Threshold.Op.arity]
      omega
    · exact (Circuit.depth_comp_le _ _).trans
        (Nat.add_le_add (Circuit.depth_oneGate _ _).le (Circuit.depth_pi_le _ fun a => (hd a).le))

-- The wires feeding the replacement may coincide. Only its *internal gates* must
-- stay distinct when the replacement is inserted in the surrounding program.
private theorem injective_ofThreshold {n g : ℕ} (op : Threshold.Op)
    (feed : Fin op.arity → Wire n g) (k : Fin (ofThreshold op).size) :
    Function.Injective
      (Program.appendedWire feed ∘ ((ofThreshold op).program.lines k).wires) := by
  cases op with
  | not =>
    obtain rfl : k = Fin.last 0 := Fin.fin_one_eq_zero k
    exact fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  | threshold m j =>
    let P := Circuit.pi (pins m j)
    let top := Circuit.oneGate (σ := signature) (.compare m) id
    obtain ⟨-, -, hfan, hgate⟩ := pin_spec m j
    change Function.Injective
      (Program.appendedWire feed ∘ ((P.program.append P.outputs top.program).lines k).wires)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Program.lines_append_castAdd]
      have hone := Fin.subsingleton_iff_le_one.mpr
        (Program.fanInAtMost_iff.mp (Circuit.fanInAtMost_pi hfan) i)
      exact fun a b _ => @Subsingleton.elim _ hone a b
    · obtain rfl : i = Fin.last 0 := Fin.fin_one_eq_zero i
      obtain ⟨ws, hinj, hws⟩ := Circuit.outputs_pi_eq_gate (pins m j) hgate
      rw [Program.lines_append_natAdd]
      change Function.Injective fun a : Fin ((m + 1) + (m + 1)) =>
        Program.appendedWire feed ((P.outputs a).castAdd 1)
      intro a b hab
      simp only [P, hws, Wire.castAdd_gate, Program.appendedWire_gate, Wire.gate.injEq,
        Fin.natAdd_inj, Fin.castAdd_inj] at hab
      exact hinj hab

private theorem injective_simulate {n g : ℕ} (p : Program Threshold.signature n g) :
    ∀ k, Function.Injective ((p.simulateProgram ofThreshold).lines k).wires := by
  induction p with
  | empty => exact fun k => k.elim0
  | gate p line ih =>
    let feed := p.simulateRenaming ofThreshold ∘ line.wires
    change ∀ k, Function.Injective
      (((p.simulateProgram ofThreshold).append feed (ofThreshold line.op).program).lines k).wires
    intro k
    induction k using Fin.addCases with
    | left i =>
      rw [Program.lines_append_castAdd]
      apply Function.Injective.comp _ (ih i)
      intro a b hab
      cases a <;> cases b <;> simp_all [Wire.castAdd]
    | right i =>
      rw [Program.lines_append_natAdd]
      exact injective_ofThreshold line.op feed i

private def toMajority : (op : Op) → Circuit Unbounded.extSignature op.arity 1
  | .ac op => Circuit.oneGate (σ := Unbounded.extSignature) (.ac op) id
  | .compare m =>
    let k := m + 1
    let top := Circuit.wiring Unbounded.extSignature (Fin.castAdd k : Fin k → Fin (k + k))
    let flipped := Circuit.pi fun i : Fin k =>
      Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ => Fin.natAdd k i
    (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (k + k)) id).comp
      (top.append flipped)

private theorem computes_toMajority (op : Op) :
    (toMajority op).Computes (Unbounded.extInterpretation majority)
      (single (interpretation op)) := by
  intro x
  funext o
  cases op with
  | ac op => rfl
  | compare m =>
    let k := m + 1
    let a := x ∘ Fin.castAdd k
    let b := x ∘ Fin.natAdd k
    rw [toMajority, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_pi,
      Circuit.eval_wiring, Circuit.eval_oneGate]
    change majority (k + k) (Fin.append a fun i => !b i) =
      decide (BitString.weight b ≤ BitString.weight a)
    rw [Bool.eq_iff_iff, majority_eq_true_iff, BitString.weight_append, decide_eq_true_iff]
    have h := BitString.weight_not_add b
    rw [Fintype.card_fin] at h
    omega

private theorem bounds_toMajority (op : Op) :
    (toMajority op).size ≤ op.arity + 1 ∧ (toMajority op).depth ≤ 2 := by
  cases op with
  | ac op => simp [toMajority]
  | compare m =>
    constructor
    · simp only [toMajority, circuit_simps, Op.arity]
      omega
    · circuit_bound [toMajority]

-- A path can begin with a nullary gate, but can never encounter another one.
private theorem depth_le {v : ℕ} (C : Circuit signature v 1) :
    C.depth ≤ C.depthWith edgeCost + 1 := by
  rw [← C.depthWith_one]
  refine (C.depthWith_le_iff 1).mpr fun i => le_trans ?_
    (Nat.add_le_add_right (C.wireDepthsWith_outputs_le_depthWith edgeCost i) 1)
  refine C.program.trace_rel (I := depthInterpretation 1) (J := depthInterpretation edgeCost)
    (x := fun _ => 0) (y := fun _ => 0) (fun a b => a ≤ b + 1) (fun _ => Nat.zero_le _)
    ?_ (C.outputs i)
  intro j a b h
  simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply, edgeCost]
  apply Nat.add_le_add_right
  refine Finset.sup_le fun i _ => ?_
  rw [ite_eq_right (Nat.ne_of_gt i.pos)]
  exact (h i).trans (Nat.add_le_add_right (Finset.le_sup (f := b) (Finset.mem_univ i)) 1)

end CountComparison

open CountComparison in
/-- **TC⁰ by comparing two counts** [Libkin2004, Definition 8.20]. The vertices of the
acyclic graph are listed in topological order: `v` input vertices (labels may repeat),
then the program gates. No two incoming edges of a gate have the same supplier, even
across rows. Size counts all vertices and depth counts edges to the designated output.
No algorithm for choosing the circuits is required. -/
theorem mem_TC0_iff_countComparison {L : Language Bool} :
    L ∈ TC0 ↔ ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ (v : ℕ) (label : Fin v → Fin n) (C : Circuit CountComparison.signature v 1),
        (∀ i, Function.Injective (C.program.lines i).wires) ∧
        (∀ x : BitString n, C.eval CountComparison.interpretation (x ∘ label) 0 =
          L.slice n x) ∧
        C.depthWith CountComparison.edgeCost ≤ d ∧ v + C.size ≤ s n := by
  constructor
  · rw [TC0_eq_TC0Wires, TC0Wires_eq_constDepthWires_threshold]
    rintro ⟨d, s, hs, hC⟩
    refine ⟨2 * d, fun n => n + 5 * s n, by fun_prop, fun n => ?_⟩
    obtain ⟨C, h, hd, hg, hw⟩ := hC n
    refine ⟨n, id, C.simulate ofThreshold, injective_simulate C.program, fun x => ?_, ?_, ?_⟩
    · rw [C.eval_simulate ofThreshold computes_ofThreshold]
      exact congrFun (h x) 0
    · refine (Circuit.depthWith_le_depth (fun op => ?_) _).trans
        ((C.depth_simulate_le ofThreshold).trans
          ((C.depthWith_le_mul_depth fun _ => (bounds_ofThreshold _).2).trans
            (Nat.mul_le_mul_left 2 hd)))
      unfold edgeCost
      split <;> decide
    · have hsize : (C.simulate ofThreshold).size ≤ 3 * C.size + 2 * C.totalFanIn := by
        rw [Circuit.size_simulate]
        exact C.cost_le_linear _ 3 2 fun op =>
          (bounds_ofThreshold op).1.trans_eq (Nat.add_comm _ _)
      omega
  · rintro ⟨d, s, hs, hC⟩
    refine ConstDepth.mem_iff.mpr ⟨2 * (d + 1), fun n => s n * (s n + 1), by fun_prop,
      fun n => ?_⟩
    obtain ⟨v, label, C, hi, h, hd, hg⟩ := hC n
    have hfan : C.FanInAtMost (s n) := by
      refine Program.fanInAtMost_iff.mpr fun i => le_trans ?_ hg
      simpa only [Fintype.card_fin, Wire.card] using Fintype.card_le_of_injective _ (hi i)
    obtain ⟨D, he, hsize, hdepth⟩ := C.exists_simulation_of_fanInAtMost hfan
      toMajority computes_toMajority (S := s n + 1) (D := 2)
      (fun op ha _ => (bounds_toMajority op).1.trans (Nat.succ_le_succ ha))
      (fun op _ => (bounds_toMajority op).2)
    refine ⟨D.comp (Circuit.wiring _ label), fun x => ?_, ?_, ?_⟩
    · funext o
      rw [Circuit.eval_comp, Circuit.eval_wiring, he, Subsingleton.elim o 0]
      exact h x
    · refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_wiring, Nat.add_zero]
      exact hdepth.trans (Nat.mul_le_mul_left _ ((depth_le C).trans (Nat.succ_le_succ hd)))
    · rw [Circuit.size_comp, Circuit.size_wiring, Nat.zero_add]
      exact hsize.trans (Nat.mul_le_mul_right _ (by omega))

end Cslib.Circuits.Boolean
