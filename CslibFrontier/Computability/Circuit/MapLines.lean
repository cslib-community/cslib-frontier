/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Circuit/{Program,Simulation,Depth}.lean`)

public import CslibFrontier.Computability.Circuit.Depth
public import Cslib.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.SimulationDepth

/-!
# Transforming circuits line by line

`Program.mapLines f` replaces every line of a program by its image under `f`, a map of lines over
one signature to lines over another that keeps the number of earlier gates, so the program keeps
its shape and its size. If `f` keeps the value of every line, the transformed program computes the
same gate values (`Program.eval_mapLines`), and if `f` never makes a line deeper, no gate becomes
deeper (`Program.depths_mapLines_le`); if it keeps the depth of every line, it keeps the depth of
every gate (`Program.depths_mapLines`). Translating the operations along a map of signatures
(`Program.mapOp`) is the special case changing only the operations; removing repeated arguments
of idempotent gates is another.

## Main definitions

* `Cslib.Circuits.Program.mapLines`, `Cslib.Circuits.Circuit.mapLines`: the program or circuit with
  every line transformed.
* `Cslib.Circuits.Line.dedupWith`, `Cslib.Circuits.Circuit.dedupWith`: deduplicating the wires of a
  line or circuit while rebuilding each operation on its distinct wires.

## Main results

* `Cslib.Circuits.Program.eval_mapLines`, `Cslib.Circuits.Circuit.eval_mapLines`: transforming
  lines that keep their values keeps the function computed. Their `_at` variants need the
  line condition only at the given input, permitting interpretations with fixed context.
* `Cslib.Circuits.Program.cost_mapLines`: transforming lines with matching operation costs
  preserves total program cost.
* `Cslib.Circuits.Program.arity_lines_mapLines_le`: transforming lines of bounded arity bounds the
  arity of every gate.
* `Cslib.Circuits.Program.depths_mapLines_le`, `Cslib.Circuits.Circuit.depth_mapLines_le`:
  transforming lines that get no deeper keeps the depth bounded.
* `Cslib.Circuits.Program.depths_mapLines`, `Cslib.Circuits.Circuit.depth_mapLines`: transforming
  lines that keep their depth keeps the depth.
* `Cslib.Circuits.Line.depth_le_of_wires_subset`, `Cslib.Circuits.Line.length_dedup_ofFn_wires_le`:
  wire-subset depth monotonicity and the `n + g` distinct-wire bound.
* `Cslib.Circuits.Circuit.eval_dedupWith`, `Cslib.Circuits.Circuit.depth_dedupWith_le`,
  `Cslib.Circuits.Circuit.fanInAtMost_dedupWith`: generic size-preserving, depth-preserving
  fan-in reduction via wire deduplication.
* `Cslib.Circuits.Line.sum_mul_dedupWith`: weighted linear combinations aggregate cleanly over
  deduplicated wires.
* `Cslib.Circuits.Program.cost_le_mul_of_fanInAtMost`,
  `Cslib.Circuits.Circuit.exists_simulation_mapLines`: fan-in-bounded program cost and
  line-transformed (in particular deduplicate-then-simulate) compilation.
-/

@[expose] public section

namespace Cslib.Circuits

universe v w z u

variable {σ : Signature.{v}} {τ : Signature.{w}} {n g m : ℕ} {U : Type u}

/-- The program with every line `line` replaced by `f line`. -/
def Program.mapLines (f : ∀ {g : ℕ}, Line σ n g → Line τ n g) :
    {g : ℕ} → Program σ n g → Program τ n g
  | _, .empty => .empty
  | _, .gate p line => (p.mapLines f).gate (f line)

/-- The circuit with every line `line` of its program replaced by `f line`. -/
def Circuit.mapLines (f : ∀ {g : ℕ}, Line σ n g → Line τ n g) (c : Circuit σ n m) :
    Circuit τ n m :=
  ⟨c.program.mapLines f, c.outputs⟩

variable {f : ∀ {g : ℕ}, Line σ n g → Line τ n g}

/-- Transforming the lines of the empty program gives the empty program. -/
@[simp] theorem Program.mapLines_empty : (Program.empty : Program σ n 0).mapLines f = .empty :=
  rfl

/-- Transforming the lines of a program transforms its last line and the lines before it. -/
@[simp] theorem Program.mapLines_gate (p : Program σ n g) (line : Line σ n g) :
    (p.gate line).mapLines f = (p.mapLines f).gate (f line) :=
  rfl

/-- The program of the transformed circuit is the transformed program. -/
@[simp] theorem Circuit.mapLines_program (c : Circuit σ n m) :
    (c.mapLines f).program = c.program.mapLines f :=
  rfl

/-- Transforming the lines keeps the outputs. -/
@[simp] theorem Circuit.mapLines_outputs (c : Circuit σ n m) :
    (c.mapLines f).outputs = c.outputs :=
  rfl

/-- Transforming the lines keeps the size. -/
@[simp] theorem Circuit.size_mapLines (c : Circuit σ n m) : (c.mapLines f).size = c.size :=
  rfl

/-- Transforming lines with matching operation costs preserves total cost. -/
theorem Program.cost_mapLines {cost : σ.Op → ℕ} {cost' : τ.Op → ℕ}
    (hf : ∀ {g : ℕ} (line : Line σ n g), cost' (f line).op = cost line.op)
    (p : Program σ n g) : (p.mapLines f).cost cost' = p.cost cost := by
  induction p with
  | empty => rfl
  | gate p line ih => rw [mapLines_gate, cost_gate, cost_gate, ih, hf]

/-- Transforming lines whose arity is at most `B (n + g)` on `n` inputs and `g` earlier gates, for a
monotone `B`, gives gates of arity at most `B (n + g)`. -/
theorem Program.arity_lines_mapLines_le {B : ℕ → ℕ} (hB : Monotone B)
    (hf : ∀ {g : ℕ} (line : Line σ n g), τ.Arity (f line).op ≤ B (n + g))
    (p : Program σ n g) (k : Fin g) : τ.Arity ((p.mapLines f).lines k).op ≤ B (n + g) := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [mapLines_gate, lines_gate_last, Line.mapWires_op]
      exact (hf line).trans (hB (Nat.le_succ _))
    | cast k =>
      rw [mapLines_gate, lines_gate_castSucc, Line.mapWires_op]
      exact (ih k).trans (hB (Nat.le_succ _))

section eval

variable {I : Interpretation σ U} {J : Interpretation τ U}

/-- At a fixed input, preserving every line value preserves every gate value. -/
theorem Program.eval_mapLines_at (x : Fin n → U)
    (hf : ∀ {g : ℕ} (line : Line σ n g) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (p : Program σ n g) : (p.mapLines f).eval J x = p.eval I x := by
  induction p with
  | empty => funext k; exact k.elim0
  | gate p line ih =>
    funext k
    induction k using Fin.lastCases with
    | last => rw [mapLines_gate, eval_gate_last, eval_gate_last, ih, hf]
    | cast k => rw [mapLines_gate, eval_gate_castSucc, eval_gate_castSucc, ih]

/-- Transforming lines that keep their values keeps the value of every gate. -/
theorem Program.eval_mapLines
    (hf : ∀ {g : ℕ} (line : Line σ n g) (x : Fin n → U) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (p : Program σ n g) (x : Fin n → U) : (p.mapLines f).eval J x = p.eval I x :=
  p.eval_mapLines_at x (fun line gates => hf line x gates)

/-- At a fixed input, preserving every line value preserves every output value. -/
theorem Circuit.eval_mapLines_at (x : Fin n → U)
    (hf : ∀ {g : ℕ} (line : Line σ n g) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (c : Circuit σ n m) : (c.mapLines f).eval J x = c.eval I x :=
  congrArg (fun gates => Wire.elim x gates ∘ c.outputs) (c.program.eval_mapLines_at x hf)

/-- **Transforming lines that keep their values keeps the function computed.** -/
theorem Circuit.eval_mapLines
    (hf : ∀ {g : ℕ} (line : Line σ n g) (x : Fin n → U) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (c : Circuit σ n m) : (c.mapLines f).eval J = c.eval I :=
  funext fun x => congrArg (fun gates => Wire.elim x gates ∘ c.outputs)
    (c.program.eval_mapLines hf x)

end eval

section depth

variable (hf : ∀ {g : ℕ} (line : Line σ n g) (depths : Wire n g → ℕ),
  (f line).depth depths ≤ line.depth depths)
include hf

/-- Transforming lines that get no deeper makes no gate deeper. -/
theorem Program.depths_mapLines_le (p : Program σ n g) (k : Fin g) :
    (p.mapLines f).depths k ≤ p.depths k := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    have hw (w : Wire n g) : (p.mapLines f).wireDepths w ≤ p.wireDepths w := by
      cases w with
      | input i => exact le_rfl
      | gate j => exact ih j
    induction k using Fin.lastCases with
    | last =>
      rw [mapLines_gate, depths_gate_last, depths_gate_last]
      refine le_trans ?_ (hf line p.wireDepths)
      simpa using (f line).depthWith_mono (cost := 1) (cost' := 1) (fun _ => le_rfl) hw
    | cast k => simpa using ih k

/-- Transforming lines that get no deeper makes no wire deeper. -/
theorem Program.wireDepths_mapLines_le (p : Program σ n g) (w : Wire n g) :
    (p.mapLines f).wireDepths w ≤ p.wireDepths w := by
  cases w with
  | input i => exact le_rfl
  | gate j => exact p.depths_mapLines_le hf j

/-- **Transforming lines that get no deeper keeps the depth bounded.** -/
theorem Circuit.depth_mapLines_le (c : Circuit σ n m) : (c.mapLines f).depth ≤ c.depth :=
  (Circuit.depth_le_iff _).2 fun j =>
    (c.program.wireDepths_mapLines_le hf (c.outputs j)).trans (c.outputDepths_le_depth j)

end depth

section depth_eq

variable (hf : ∀ {g : ℕ} (line : Line σ n g) (depths : Wire n g → ℕ),
  (f line).depth depths = line.depth depths)
include hf

/-- Transforming lines that keep their depth keeps the depth of every gate. -/
theorem Program.depths_mapLines (p : Program σ n g) : (p.mapLines f).depths = p.depths := by
  induction p with
  | empty => funext k; exact k.elim0
  | gate p line ih =>
    funext k
    induction k using Fin.lastCases with
    | last => simp only [mapLines_gate, depths_gate_last, wireDepths, ih, hf]
    | cast k => simp only [mapLines_gate, depths_gate_castSucc, ih]

/-- Transforming lines that keep their depth keeps the depth of every wire. -/
theorem Program.wireDepths_mapLines (p : Program σ n g) :
    (p.mapLines f).wireDepths = p.wireDepths := by
  simp only [wireDepths, p.depths_mapLines hf]

/-- Transforming lines that keep their depth keeps the depth of every output. -/
theorem Circuit.outputDepths_mapLines (c : Circuit σ n m) :
    (c.mapLines f).outputDepths = c.outputDepths :=
  funext fun j => congrFun (c.program.wireDepths_mapLines hf) (c.outputs j)

/-- **Transforming lines that keep their depth keeps the depth.** -/
theorem Circuit.depth_mapLines (c : Circuit σ n m) : (c.mapLines f).depth = c.depth := by
  rw [Circuit.depth, Circuit.depth, c.outputDepths_mapLines hf]

end depth_eq

/-! ### Wire-subset depth bounds and wire deduplication -/

section dedup

/-- If every wire read by `line'` is also read by `line`, then `line'` is no deeper than `line`
under any wire-depth assignment. -/
theorem Line.depth_le_of_wires_subset {line : Line σ n g} {line' : Line τ n g}
    (depths : Wire n g → ℕ) (hw : ∀ a, ∃ b, line'.wires a = line.wires b) :
    line'.depth depths ≤ line.depth depths := by
  rw [← Line.depthWith_one, ← Line.depthWith_one, Line.depthWith_eq_sup, Line.depthWith_eq_sup]
  exact Nat.add_le_add_right (Finset.sup_le fun a _ =>
    let ⟨b, hb⟩ := hw a
    hb ▸ Finset.le_sup (f := fun b => depths (line.wires b)) (Finset.mem_univ b)) _

/-- A line reads at most `n + g` distinct wires. -/
theorem Line.length_dedup_ofFn_wires_le (line : Line σ n g) :
    (List.ofFn line.wires).dedup.length ≤ n + g :=
  (List.nodup_dedup _).length_le_card.trans_eq Wire.card

/-- The line over `τ` applying `op` to the deduplicated wire list `(List.ofFn line.wires).dedup`. -/
def Line.dedupWith (line : Line σ n g) (op : τ.Op)
    (hop : τ.Arity op = (List.ofFn line.wires).dedup.length) : Line τ n g :=
  ⟨op, fun i => (List.ofFn line.wires).dedup[i.val]'(hop ▸ i.isLt)⟩

/-- The operation of `line.dedupWith op hop` is `op`. -/
@[simp] theorem Line.dedupWith_op (line : Line σ n g) (op : τ.Op)
    (hop : τ.Arity op = (List.ofFn line.wires).dedup.length) :
    (line.dedupWith op hop).op = op :=
  rfl

/-- The `i`-th wire of `line.dedupWith op hop` is the `i`-th distinct wire of `line`. -/
@[simp] theorem Line.dedupWith_wires (line : Line σ n g) (op : τ.Op)
    (hop : τ.Arity op = (List.ofFn line.wires).dedup.length) (i : Fin (τ.Arity op)) :
    (line.dedupWith op hop).wires i = (List.ofFn line.wires).dedup[i.val]'(hop ▸ i.isLt) :=
  rfl

/-- A deduplicated line reads every wire at most once. -/
theorem Line.injective_wires_dedupWith (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} :
    Function.Injective (line.dedupWith op hop).wires := fun i j h =>
  Fin.ext <| Fin.mk.inj <| (List.nodup_iff_injective_getElem.1 (List.nodup_dedup _))
    (a₁ := ⟨i.val, hop ▸ i.isLt⟩) (a₂ := ⟨j.val, hop ▸ j.isLt⟩) h

/-- A predicate holds on every wire of `line.dedupWith op hop` iff it holds on every wire of
`line`. -/
theorem Line.forall_wires_dedupWith_iff (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} (P : Wire n g → Prop) :
    (∀ i, P ((line.dedupWith op hop).wires i)) ↔ ∀ a, P (line.wires a) := by
  change (∀ i : Fin (τ.Arity op), P ((List.ofFn line.wires).dedup[i.val]'(hop ▸ i.isLt))) ↔ _
  simp only [Fin.forall_iff, hop, ← List.forall_mem_iff_getElem, List.mem_dedup,
    List.forall_mem_ofFn_iff]

/-- A predicate holds on some wire of `line.dedupWith op hop` iff it holds on some wire of
`line`. -/
theorem Line.exists_wires_dedupWith_iff (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} (P : Wire n g → Prop) :
    (∃ i, P ((line.dedupWith op hop).wires i)) ↔ ∃ a, P (line.wires a) := by
  rw [← not_forall_not, ← not_forall_not, line.forall_wires_dedupWith_iff (fun w => ¬P w)]

/-- Aggregating weights over repeated wires preserves any `R`-weighted linear combination of wire
values. -/
theorem Line.sum_mul_dedupWith {R : Type*} [Semiring R] (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length}
    (w : Fin (σ.Arity line.op) → R) (v : Wire n g → R) :
    ∑ i, (∑ a with line.wires a = (line.dedupWith op hop).wires i, w a) *
        v ((line.dedupWith op hop).wires i) =
      ∑ a, w a * v (line.wires a) := by
  rw [← Finset.sum_image (f := fun wire => (∑ a with line.wires a = wire, w a) * v wire)
    fun _ _ _ _ h => line.injective_wires_dedupWith h,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image (line.dedupWith op hop).wires)
      (g := line.wires) (fun a _ =>
        let ⟨i, hi⟩ := (line.exists_wires_dedupWith_iff (op := op) (hop := hop)
          (· = line.wires a)).2 ⟨a, rfl⟩
        Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)]
  exact Finset.sum_congr rfl fun wire _ => (Finset.sum_mul ..).trans <|
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

/-- Deduplicating a line's wires never increases its depth. -/
theorem Line.depth_dedupWith_le (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} (depths : Wire n g → ℕ) :
    (line.dedupWith op hop).depth depths ≤ line.depth depths :=
  Line.depth_le_of_wires_subset depths fun i =>
    (line.exists_wires_dedupWith_iff (op := op) (hop := hop) (_ = ·)).1 ⟨i, rfl⟩

/-- A deduplicated line reads at most all `n + g` wires. -/
theorem Line.arity_dedupWith_le (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} :
    τ.Arity (line.dedupWith op hop).op ≤ n + g :=
  hop.trans_le line.length_dedup_ofFn_wires_le

/-- The circuit obtained by deduplicating every line's wires via `Line.dedupWith`. -/
def Circuit.dedupWith (op : ∀ {g : ℕ}, Line σ n g → τ.Op)
    (hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length)
    (c : Circuit σ n m) : Circuit τ n m :=
  c.mapLines fun line => line.dedupWith (op line) (hop line)

/-- Deduplicating every line keeps the size of a circuit. -/
@[simp] theorem Circuit.size_dedupWith {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (c : Circuit σ n m) : (c.dedupWith op hop).size = c.size :=
  rfl

/-- Deduplicating every line with meaning-preserving operations keeps the function computed. -/
theorem Circuit.eval_dedupWith {I : Interpretation σ U} {J : Interpretation τ U}
    {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (heval : ∀ {g : ℕ} (line : Line σ n g) (x : Fin n → U) (gates : Fin g → U),
      (line.dedupWith (op line) (hop line)).eval J x gates = line.eval I x gates)
    (c : Circuit σ n m) : (c.dedupWith op hop).eval J = c.eval I :=
  c.eval_mapLines heval

/-- Deduplicating every line never increases circuit depth. -/
theorem Circuit.depth_dedupWith_le {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (c : Circuit σ n m) : (c.dedupWith op hop).depth ≤ c.depth :=
  c.depth_mapLines_le fun line => line.depth_dedupWith_le

/-- Every gate of `c.dedupWith op hop` reads at most all `n + c.size` wires. -/
theorem Circuit.arity_lines_dedupWith_le {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (c : Circuit σ n m) (k : Fin c.size) :
    τ.Arity ((c.dedupWith op hop).program.lines k).op ≤ n + c.size :=
  Program.arity_lines_mapLines_le (B := id) monotone_id
    (fun line => line.arity_dedupWith_le) c.program k

/-- **Generic fan-in reduction**: every gate of `c.dedupWith op hop` has fan-in at most
`n + c.size`. -/
theorem Circuit.fanInAtMost_dedupWith {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (c : Circuit σ n m) : (c.dedupWith op hop).FanInAtMost (n + c.size) :=
  Program.fanInAtMost_iff.2 c.arity_lines_dedupWith_le

/-- If every operation of arity at most `r` costs at most `b`, a program with fan-in at most `r`
costs at most `g * b`. -/
theorem Program.cost_le_mul_of_fanInAtMost {p : Program σ n g} {r b : ℕ} {cost : σ.Op → ℕ}
    (hp : p.FanInAtMost r) (h : ∀ op, σ.Arity op ≤ r → cost op ≤ b) :
    p.cost cost ≤ g * b := by
  induction p with
  | empty => exact Nat.zero_le _
  | gate p line ih => exact (Nat.add_le_add (ih hp.1) (h _ hp.2)).trans_eq (Nat.succ_mul _ _).symm

/-- **Line-transform-and-simulate**: if `f` maps each line of `c` to a line over `τ` preserving
evaluation under `J`, without increasing depth, and with arity at most `n + g`, and every operation
of `τ` of arity at most `n + c.size` is simulated under `K` by a circuit of size at most `S` (when
`0 < c.size`) and depth at most `D`, then `c` has an equivalent circuit over `υ` of size at most
`c.size * S` and depth at most `D * c.depth`. -/
theorem Circuit.exists_simulation_mapLines {υ : Signature.{z}}
    {I : Interpretation σ U} {J : Interpretation τ U} {K : Interpretation υ U}
    (c : Circuit σ n m) (f : ∀ {g : ℕ}, Line σ n g → Line τ n g)
    (heval : ∀ {g : ℕ} (line : Line σ n g) (x : Fin n → U) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (hdepth_line : ∀ {g : ℕ} (line : Line σ n g) (depths : Wire n g → ℕ),
      (f line).depth depths ≤ line.depth depths)
    (harity : ∀ {g : ℕ} (line : Line σ n g), τ.Arity (f line).op ≤ n + g)
    (impl : ∀ o : τ.Op, Circuit υ (τ.Arity o) 1)
    (himpl : ∀ o, (impl o).Computes K (single (J o)))
    {S D : ℕ}
    (hsize : ∀ o, τ.Arity o ≤ n + c.size → 0 < c.size → (impl o).size ≤ S)
    (hdepth : ∀ o, τ.Arity o ≤ n + c.size → (impl o).depth ≤ D) :
    ∃ d : Circuit υ n m, d.eval K = c.eval I ∧ d.size ≤ c.size * S ∧ d.depth ≤ D * c.depth := by
  have har : ∀ k, τ.Arity ((c.mapLines f).program.lines k).op ≤ n + c.size :=
    Program.arity_lines_mapLines_le (B := id) monotone_id harity c.program
  refine ⟨(c.mapLines f).simulate impl,
    ((c.mapLines f).eval_simulate impl himpl).trans (c.eval_mapLines heval), ?_, ?_⟩
  · obtain ⟨prog, outs⟩ := c
    cases prog with
    | empty => exact Nat.zero_le _
    | gate p line =>
      exact Program.cost_le_mul_of_fanInAtMost (Program.fanInAtMost_iff.2 har)
        fun o ho => hsize o ho (Nat.succ_pos _)
  · exact ((c.mapLines f).depth_simulate_le impl).trans
      (((c.mapLines f).depthWith_le_mul_depth fun k => hdepth _ (har k)).trans
        (Nat.mul_le_mul_left D (c.depth_mapLines_le hdepth_line)))

end dedup

end Cslib.Circuits
