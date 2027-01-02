/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# NOR lowering with fixed ports

The last two input wires are fixed to zero, not candidate coordinates. The prefix reads each
primary input once, in a NOR with a fixed port, then recovers that input with a second NOR.
The body uses only recovered wires, earlier gates, and the fixed ports.
-/

namespace Cslib.Circuits.Boolean.FixedPortNOR

public section

/-- A single binary NOR operation. -/
abbrev signature : Signature where
  Op := Unit
  Arity _ := 2

open Turing.MultiTapeTM in
/-- Encode the framed list of predecessor pairs followed by the framed list of output
addresses. Each wire number is encoded in binary. -/
abbrev encCode : List (ℕ × ℕ) × List ℕ ↪ List Bool :=
  encProd (encList (encProd encNat encNat)) (encList encNat)

/-- The truth function at each NOR gate. -/
def interpretation : Interpretation signature Bool :=
  fun _ a => !(a 0 || a 1)

/-- Extend the primary assignment by two fixed zero ports. -/
def pin {n : ℕ} (x : Fin n → Bool) : Fin (n + 2) → Bool :=
  Fin.addCases x (fun _ => false)

/-- Extending an assignment preserves its value on each primary input. -/
theorem pin_primary {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    pin x (i.castAdd 2) = x i := by
  simp only [pin, Fin.addCases_left]

/-- Both fixed ports of an extended assignment are false. -/
theorem pin_fixed {n : ℕ} (x : Fin n → Bool) (j : Fin 2) :
    pin x (Fin.natAdd n j) = false := by
  simp only [pin, Fin.addCases_right]

private abbrev P (n k : ℕ) := Program signature (n + 2) k

private def raw {n k : ℕ} (i : Fin n) : Wire (n + 2) k := .input (i.castAdd 2)

private def zero {n k : ℕ} (i : Fin 2) : Wire (n + 2) k := .input (Fin.natAdd n i)

private def row {n k : ℕ} (a b : Wire (n + 2) k) : Line signature (n + 2) k :=
  ⟨(), fun i => if i = 0 then a else b⟩

private def readPrimary {n k : ℕ} : Wire (n + 2) k → List (Fin n)
  | .gate _ => []
  | .input i => if h : i.val < n then [⟨i.val, h⟩] else []

private theorem readPrimary_raw {n k : ℕ} (i : Fin n) :
    readPrimary (raw (k := k) i) = [i] := by
  simp only [raw, readPrimary, Fin.val_castAdd, dite_eq_left i.isLt]

private theorem readPrimary_zero {n k : ℕ} (i : Fin 2) :
    readPrimary (zero (n := n) (k := k) i) = [] := by
  change (if h : n + i.val < n then [⟨n + i.val, h⟩] else [] : List (Fin n)) = []
  have h : ¬ n + i.val < n := by omega
  rw [dite_eq_right h]

/-- All primary occurrences in execution order, retaining repeated occurrences if any. -/
def primaryReads {n k : ℕ} (p : Program signature (n + 2) k) : List (Fin n) :=
  p.foldl (fun seen l => seen ++ (readPrimary (l.wires 0) ++ readPrimary (l.wires 1))) []

private theorem readPrimary_map {n k : ℕ} (w : Wire (n + 2) k) :
    (readPrimary w).map Fin.val = [w.toNat].filter (· < n) := by
  cases w with
  | input i =>
    change (readPrimary (k := k) (.input i)).map Fin.val = [i.val].filter (· < n)
    by_cases h : i.val < n <;> simp [readPrimary, h]
  | gate j =>
    change [] = [n + 2 + j.val].filter (· < n)
    have h : ¬ n + 2 + j.val < n := by omega
    simp [h]

/-- The typed primary reads are precisely the raw predecessor addresses below `n`,
with their order and multiplicities unchanged. -/
theorem primaryReads_eq_code {n k : ℕ} (p : Program signature (n + 2) k) :
    (primaryReads p).map Fin.val = p.code.flatMap (fun r => r.2.filter (· < n)) := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    change ((primaryReads p ++
      (readPrimary (l.wires 0) ++ readPrimary (l.wires 1))).map Fin.val) =
        (Program.gate p l).code.flatMap (fun r => r.2.filter (· < n))
    rw [Program.code_gate, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.map_append, ih, readPrimary_map, readPrimary_map]
    congr 1
    change _ = (List.ofFn fun i : Fin 2 => (l.wires i).toNat).filter (· < n)
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one]
    exact (List.filter_append ..).symm

/-- Each NOR reads two physically distinct wires. -/
def DistinctPorts {n k : ℕ} (p : Program signature (n + 2) k) : Prop :=
  p.foldl (fun ok l => ok ∧ l.wires 0 ≠ l.wires 1) True

private structure Extension {n k : ℕ} (p : P n k) where
  {size : ℕ}
  program : P n size
  lift : Fin k → Fin size
  result : Fin size
  eval_lift : ∀ x i,
    program.eval interpretation (pin x) (lift i) = p.eval interpretation (pin x) i
  reads : List (Fin n)
  primaryReads_eq : primaryReads program = primaryReads p ++ reads
  distinct : DistinctPorts p → DistinctPorts program

private def Extension.then' {n k : ℕ} {p : P n k} (e : Extension p)
    (f : Extension e.program) : Extension p where
  program := f.program
  lift := f.lift ∘ e.lift
  result := f.result
  eval_lift x i := (f.eval_lift x (e.lift i)).trans (e.eval_lift x i)
  reads := e.reads ++ f.reads
  primaryReads_eq := by rw [f.primaryReads_eq, e.primaryReads_eq, List.append_assoc]
  distinct h := f.distinct (e.distinct h)

private def emit {n k : ℕ} (p : P n k) (a b : Wire (n + 2) k) (h : a ≠ b) :
    Extension p where
  program := p.gate (row a b)
  lift := Fin.castSucc
  result := Fin.last k
  eval_lift x i := Program.eval_gate_castSucc p (row a b) interpretation (pin x) i
  reads := readPrimary a ++ readPrimary b
  primaryReads_eq := rfl
  distinct hp := ⟨hp, h⟩

private theorem eval_emit {n k : ℕ} (p : P n k) (a b : Wire (n + 2) k) (h : a ≠ b)
    (x : Fin n → Bool) :
    (emit p a b h).program.eval interpretation (pin x) (emit p a b h).result =
      !(p.trace interpretation (pin x) a || p.trace interpretation (pin x) b) := by
  change (p.gate (row a b)).eval interpretation (pin x) (Fin.last k) = _
  rw [Program.eval_gate_last]
  rfl

private def inv {n k : ℕ} (p : P n k) (a : Fin k) : Extension p :=
  emit p (.gate a) (zero 0) (by intro h; cases h)

private theorem eval_inv {n k : ℕ} (p : P n k) (a : Fin k) (x : Fin n → Bool) :
    (inv p a).program.eval interpretation (pin x) (inv p a).result =
      !p.eval interpretation (pin x) a := by
  unfold inv
  rw [eval_emit]
  change (!(p.eval interpretation (pin x) a || pin x (Fin.natAdd n 0))) = _
  simp only [pin, Fin.addCases_right, Bool.or_false]

private theorem reads_inv {n k : ℕ} (p : P n k) (a : Fin k) : (inv p a).reads = [] := by
  change [] ++ readPrimary (zero (n := n) (k := k) 0) = []
  rw [readPrimary_zero, List.nil_append]

private def safeNor {n k : ℕ} (p : P n k) (a b : Fin k) : Extension p :=
  emit p (.gate a) (if a = b then zero 0 else .gate b) (by
    split
    · intro h
      cases h
    · exact fun he => ‹a ≠ b› (Wire.gate.inj he))

private theorem eval_safeNor {n k : ℕ} (p : P n k) (a b : Fin k) (x : Fin n → Bool) :
    (safeNor p a b).program.eval interpretation (pin x) (safeNor p a b).result =
      !(p.eval interpretation (pin x) a || p.eval interpretation (pin x) b) := by
  by_cases h : a = b
  · subst b
    have hs : safeNor p a a = inv p a := by simp only [safeNor, inv, ite_true]
    rw [hs, eval_inv]
    cases p.eval interpretation (pin x) a <;> rfl
  · simp only [safeNor, ite_eq_right h, eval_emit]
    rfl

private theorem reads_safeNor {n k : ℕ} (p : P n k) (a b : Fin k) :
    (safeNor p a b).reads = [] := by
  by_cases h : a = b
  · change readPrimary (.gate a : Wire (n + 2) k) ++
      readPrimary (if a = b then zero 0 else .gate b) = []
    simp only [ite_eq_left h, readPrimary_zero]
    rfl
  · simp only [safeNor, ite_eq_right h, emit, readPrimary, List.nil_append]

private theorem raw_ne_zero {n k : ℕ} (i : Fin n) :
    raw (k := k) i ≠ zero 0 := by
  intro h
  have he := congrArg (Wire.elim (fun i => i.val) (fun _ => 0)) h
  change i.val = n + 0 at he
  omega

private theorem zero_ne_zero (n k : ℕ) :
    zero (n := n) (k := k) 0 ≠ zero 1 := by
  intro h
  have he := congrArg (Wire.elim (fun i => i.val) (fun _ => 0)) h
  change n + 0 = n + 1 at he
  omega

private def recover {n k : ℕ} (p : P n k) (i : Fin n) : Extension p :=
  let e := emit p (raw i) (zero 0) (raw_ne_zero i)
  e.then' (inv e.program e.result)

private theorem eval_recover {n k : ℕ} (p : P n k) (i : Fin n) (x : Fin n → Bool) :
    (recover p i).program.eval interpretation (pin x) (recover p i).result = x i := by
  let e := emit p (raw i) (zero 0) (raw_ne_zero i)
  change (inv e.program e.result).program.eval interpretation (pin x)
    (inv e.program e.result).result = _
  rw [eval_inv]
  have he := eval_emit p (raw i) (zero 0) (raw_ne_zero i) x
  change e.program.eval interpretation (pin x) e.result = _ at he
  rw [he]
  simp only [raw, zero, Program.trace_input, pin, Fin.addCases_left, Fin.addCases_right,
    Bool.or_false, Bool.not_not]

private theorem reads_recover {n k : ℕ} (p : P n k) (i : Fin n) :
    (recover p i).reads = [i] := by
  simp only [recover, Extension.then', reads_inv, emit, readPrimary_raw, readPrimary_zero,
    List.append_nil]

private def lowerOp {n k : ℕ} (p : P n k) (op : Op) (a : Fin (Boolean.signature.Arity op) → Fin k) :
    Extension p :=
  match op with
  | .const b =>
    let e := emit p (zero 0) (zero 1) (zero_ne_zero n k)
    if b then e else e.then' (inv e.program e.result)
  | .not => inv p (a 0)
  | .or =>
    let e := safeNor p (a 0) (a 1)
    e.then' (inv e.program e.result)
  | .and =>
    let e := inv p (a 0)
    let f := inv e.program (e.lift (a 1))
    (e.then' f).then' (safeNor f.program (f.lift e.result) f.result)

private theorem eval_lowerOp {n k : ℕ} (p : P n k) (op : Op)
    (a : Fin (Boolean.signature.Arity op) → Fin k) (x : Fin n → Bool) :
    (lowerOp p op a).program.eval interpretation (pin x) (lowerOp p op a).result =
      Boolean.interpretation op (fun i => p.eval interpretation (pin x) (a i)) := by
  cases op with
  | const b =>
    let e := emit p (zero 0) (zero 1) (zero_ne_zero n k)
    have he : e.program.eval interpretation (pin x) e.result = true := by
      change (emit p (zero 0) (zero 1) (zero_ne_zero n k)).program.eval interpretation (pin x)
        (emit p (zero 0) (zero 1) (zero_ne_zero n k)).result = true
      rw [eval_emit]
      simp only [zero, Program.trace_input, pin, Fin.addCases_right]
      rfl
    cases b
    · change (inv e.program e.result).program.eval interpretation (pin x)
        (inv e.program e.result).result = false
      rw [eval_inv, he]
      rfl
    · exact he
  | not => exact eval_inv p (a 0) x
  | or => simp only [lowerOp, Extension.then', eval_inv, eval_safeNor, Bool.not_not,
      Boolean.interpretation]
  | and =>
    let e := inv p (a 0)
    let f := inv e.program (e.lift (a 1))
    let g := safeNor f.program (f.lift e.result) f.result
    change g.program.eval interpretation (pin x) g.result = _
    dsimp only [g]
    rw [eval_safeNor, f.eval_lift]
    have hf := eval_inv e.program (e.lift (a 1)) x
    change f.program.eval interpretation (pin x) f.result = _ at hf
    rw [hf, e.eval_lift]
    have he := eval_inv p (a 0) x
    change e.program.eval interpretation (pin x) e.result = _ at he
    rw [he]
    simp only [Bool.not_or, Bool.not_not, Boolean.interpretation]

private theorem reads_lowerOp {n k : ℕ} (p : P n k) (op : Op)
    (a : Fin (Boolean.signature.Arity op) → Fin k) : (lowerOp p op a).reads = [] := by
  cases op with
  | const b =>
    cases b <;>
      simp only [lowerOp, Bool.false_eq_true, ↓reduceIte, Extension.then', emit,
        readPrimary_zero, reads_inv, List.nil_append]
  | not => exact reads_inv p (a 0)
  | or => simp only [lowerOp, Extension.then', reads_safeNor, reads_inv, List.nil_append]
  | and => simp only [lowerOp, Extension.then', reads_safeNor, reads_inv, List.nil_append]

private structure Registers (n : ℕ) (α : Type) where
  {size : ℕ}
  program : P n size
  wire : α → Fin size

private def recoverPrefix (n : ℕ) : (k : ℕ) → k ≤ n → Registers n (Fin k)
  | 0, _ => ⟨.empty, Fin.elim0⟩
  | k + 1, hk =>
    let s := recoverPrefix n k (Nat.le_of_succ_le hk)
    let e := recover s.program ⟨k, hk⟩
    ⟨e.program, Fin.lastCases e.result (fun i => e.lift (s.wire i))⟩

private def recoverBlock (n i : ℕ) : List (ℕ × ℕ) :=
  [(i, n), (n + 2 + 2 * i, n)]

private def recoverPairs (n k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap (recoverBlock n)

private theorem recoverPrefix_size (n k : ℕ) (hk : k ≤ n) :
    (recoverPrefix n k hk).size = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (recoverPrefix n k (Nat.le_of_succ_le hk)).size + 1 + 1 = 2 * (k + 1)
    rw [ih (Nat.le_of_succ_le hk)]
    omega

private theorem recoverPrefix_code (n k : ℕ) (hk : k ≤ n) :
    (recoverPrefix n k hk).program.code =
      (recoverPairs n k).map (fun r => ((), [r.1, r.2])) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let h := Nat.le_of_succ_le hk
    let s := recoverPrefix n k h
    let e := emit s.program (raw ⟨k, hk⟩) (zero 0) (raw_ne_zero ⟨k, hk⟩)
    change (inv e.program e.result).program.code = _
    change s.program.code ++ [((), [k, n])] ++ [((), [n + 2 + s.size, n])] = _
    rw [ih h, recoverPrefix_size n k h]
    simp only [recoverPairs, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, recoverBlock, List.map_cons,
      List.map_nil, List.append_assoc, List.singleton_append]

open Turing.MultiTapeTM ComputableInPolyTime in
private theorem recoverPairs_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => recoverPairs p.1 p.2)
      (encProd encUnary encUnary) (encList (encProd encNat encNat)) := by
  let e := encProd encUnary encUnary
  have hn : ComputableInPolyTime Prod.fst e encNat := unary_to_binary.comp (fst encUnary encUnary)
  have hi : ComputableInPolyTime Prod.snd e encNat := unary_to_binary.comp (snd encUnary encUnary)
  have hblock : ComputableInPolyTime (fun p : ℕ × ℕ => recoverBlock p.1 p.2)
      e (encList (encProd encNat encNat)) := by
    polytime [recoverBlock]
  exact flatMapWith hblock (fst encUnary encUnary) (range.comp (snd encUnary encUnary))

private theorem recoverPrefix_spec (n k : ℕ) (hk : k ≤ n) :
    let s := recoverPrefix n k hk
    (∀ x i, s.program.eval interpretation (pin x) (s.wire i) = x ⟨i.val, i.isLt.trans_le hk⟩) ∧
    primaryReads s.program = List.ofFn (fun i : Fin k => ⟨i.val, i.isLt.trans_le hk⟩) ∧
    DistinctPorts s.program := by
  induction k with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i, rfl, trivial⟩
  | succ k ih =>
    let h := Nat.le_of_succ_le hk
    let s := recoverPrefix n k h
    let e := recover s.program ⟨k, hk⟩
    obtain ⟨heval, hreads, hdistinct⟩ := ih h
    change
      (∀ x i, e.program.eval interpretation (pin x)
        (Fin.lastCases e.result (fun j => e.lift (s.wire j)) i) =
          x ⟨i.val, i.isLt.trans_le hk⟩) ∧
      primaryReads e.program = List.ofFn (fun i : Fin (k + 1) => ⟨i.val, i.isLt.trans_le hk⟩) ∧
      DistinctPorts e.program
    refine ⟨?_, ?_, e.distinct hdistinct⟩
    · intro x i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.lastCases_last]
        exact eval_recover s.program ⟨k, hk⟩ x
      · rw [Fin.lastCases_castSucc, e.eval_lift]
        exact heval x j
    · rw [e.primaryReads_eq, List.ofFn_succ_last]
      have hr : e.reads = [⟨k, hk⟩] := reads_recover s.program ⟨k, hk⟩
      change primaryReads s.program = _ at hreads
      rw [hreads, hr]
      rfl

private def lowerProgram {n : ℕ} (s : Registers n (Fin n)) :
    {k : ℕ} → Program Boolean.signature n k → Registers n (Wire n k)
  | _, .empty => ⟨s.program, Wire.elim s.wire Fin.elim0⟩
  | _, .gate p l =>
    let t := lowerProgram s p
    let e := lowerOp t.program l.op (fun a => t.wire (l.wires a))
    ⟨e.program, Wire.lastCases e.result (fun w => e.lift (t.wire w))⟩

private theorem lowerProgram_spec {n k : ℕ} (s : Registers n (Fin n))
    (hs : ∀ x i, s.program.eval interpretation (pin x) (s.wire i) = x i)
    (hd : DistinctPorts s.program) (p : Program Boolean.signature n k) :
    let t := lowerProgram s p
    (∀ x w, t.program.eval interpretation (pin x) (t.wire w) =
      p.trace Boolean.interpretation x w) ∧
    primaryReads t.program = primaryReads s.program ∧ DistinctPorts t.program := by
  induction p with
  | empty =>
    refine ⟨?_, rfl, hd⟩
    intro x w
    cases w with
    | input i => exact hs x i
    | gate i => exact Fin.elim0 i
  | @gate k p l ih =>
    let t := lowerProgram s p
    let a := fun i => t.wire (l.wires i)
    let e := lowerOp t.program l.op a
    obtain ⟨heval, hreads, hdistinct⟩ := ih
    change
      (∀ x w, e.program.eval interpretation (pin x)
        (Wire.lastCases e.result (fun v => e.lift (t.wire v)) w) =
          (p.gate l).trace Boolean.interpretation x w) ∧
      primaryReads e.program = primaryReads s.program ∧ DistinctPorts e.program
    refine ⟨?_, ?_, e.distinct hdistinct⟩
    · intro x w
      refine Wire.lastCases ?_ (fun v => ?_) w
      · simp only [Wire.lastCases, Fin.lastCases_last]
        change e.program.eval interpretation (pin x) e.result =
          (p.gate l).eval Boolean.interpretation x (Fin.last k)
        have he := eval_lowerOp t.program l.op a x
        change e.program.eval interpretation (pin x) e.result = _ at he
        rw [he, Program.eval_gate_last]
        unfold Line.eval
        apply congrArg (Boolean.interpretation l.op)
        funext i
        exact heval x (l.wires i)
      · have hwire : Wire.lastCases e.result (fun u => e.lift (t.wire u)) v.castSucc =
            e.lift (t.wire v) := by
          cases v <;> simp only [Wire.lastCases, Wire.castSucc_input, Wire.castSucc_gate,
            Fin.lastCases_castSucc]
        rw [hwire, e.eval_lift, Program.trace_gate_castSucc]
        exact heval x v
    · have hr : e.reads = [] := reads_lowerOp t.program l.op a
      change primaryReads t.program = _ at hreads
      rw [e.primaryReads_eq, hr, List.append_nil, hreads]

/-- Lower an arbitrary De Morgan circuit, retaining the original order of its output wires. -/
def lower {n m : ℕ} (c : Circuit Boolean.signature n m) : Circuit signature (n + 2) m :=
  let s := recoverPrefix n n le_rfl
  let t := lowerProgram s c.program
  ⟨t.program, fun i => .gate (t.wire (c.outputs i))⟩

/-- Lowering preserves evaluation on the primary cube, with both extra ports fixed to zero. -/
private theorem eval_lower {n m : ℕ} (c : Circuit Boolean.signature n m) (x : Fin n → Bool) :
    (lower c).eval interpretation (pin x) = c.eval Boolean.interpretation x := by
  obtain ⟨hs, _, hd⟩ := recoverPrefix_spec n n le_rfl
  obtain ⟨heval, _, _⟩ := lowerProgram_spec (recoverPrefix n n le_rfl) hs hd c.program
  funext i
  exact heval x (c.outputs i)

/-- Every primary appears exactly once and no NOR reads a wire twice. -/
private theorem lower_ports {n m : ℕ} (c : Circuit Boolean.signature n m) :
    primaryReads (lower c).program = List.ofFn id ∧ DistinctPorts (lower c).program := by
  obtain ⟨hs, hreads, hd⟩ := recoverPrefix_spec n n le_rfl
  obtain ⟨_, he, hd'⟩ := lowerProgram_spec (recoverPrefix n n le_rfl) hs hd c.program
  exact ⟨he.trans hreads, hd'⟩

private def wireNumber (n : ℕ) (i : ℕ) : ℕ := n + 2 + i

private def gateBlock (n next : ℕ) (op : Op) (a b : ℕ) : List (ℕ × ℕ) :=
  match op with
  | .const true => [(n, n + 1)]
  | .const false => [(n, n + 1), (next, n)]
  | .not => [(a, n)]
  | .or => [(a, if a = b then n else b), (next, n)]
  | .and => [(a, n), (b, n), (next, next + 1)]

private theorem gateBlock_length (n next : ℕ) (op : Op) (a b : ℕ) :
    1 ≤ (gateBlock n next op a b).length ∧ (gateBlock n next op a b).length ≤ 3 := by
  cases op with
  | const b =>
    cases b
    · change 1 ≤ 2 ∧ 2 ≤ 3
      decide
    · change 1 ≤ 1 ∧ 1 ≤ 3
      decide
  | not => change 1 ≤ 1 ∧ 1 ≤ 3; decide
  | and => change 1 ≤ 3 ∧ 3 ≤ 3; decide
  | or => change 1 ≤ 2 ∧ 2 ≤ 3; decide

private structure CodeState where
  pairs : List (ℕ × ℕ)
  addresses : List ℕ

private def initialCode (n : ℕ) : CodeState :=
  ⟨recoverPairs n n, (List.range n).map (fun i => wireNumber n (2 * i + 1))⟩

private def pushCode (n : ℕ) (s : CodeState) (line : Op × List ℕ) : CodeState :=
  let next := wireNumber n s.pairs.length
  let args := line.2.map fun i => s.addresses.getD i 0
  let block := gateBlock n next line.1 (args.getD 0 0) (args.getD 1 0)
  ⟨s.pairs ++ block, s.addresses ++ [next + block.length - 1]⟩

private def lowerCode (n : ℕ) (c : Cslib.Complexity.CircuitCode) :
    List (ℕ × ℕ) × List ℕ :=
  let s := c.1.foldl (pushCode n) (initialCode n)
  (s.pairs, c.2.map fun i => s.addresses.getD i 0)

private theorem recoverPairs_length (n k : ℕ) : (recoverPairs n k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : recoverPairs n (k + 1) = recoverPairs n k ++ recoverBlock n k := by
      simp only [recoverPairs, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [h, List.length_append, ih]
    rfl

private theorem fold_pushCode_length (n : ℕ) (s : CodeState) (lines : List (Op × List ℕ)) :
    ((lines.foldl (pushCode n) s).pairs).length ≤ s.pairs.length + 3 * lines.length := by
  induction lines generalizing s with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, le_refl]
  | cons line lines ih =>
    let next := wireNumber n s.pairs.length
    let args := line.2.map fun i => s.addresses.getD i 0
    let a := args.getD 0 0
    let b := args.getD 1 0
    have h := (gateBlock_length n next line.1 a b).2
    have hpush : (pushCode n s line).pairs.length ≤ s.pairs.length + 3 := by
      change (s.pairs ++ gateBlock n next line.1 a b).length ≤ _
      rw [List.length_append]
      omega
    have ht := ih (pushCode n s line)
    rw [List.foldl_cons, List.length_cons]
    omega

private theorem lowerCode_length (n : ℕ) (c : Cslib.Complexity.CircuitCode) :
    (lowerCode n c).1.length ≤ 2 * n + 3 * c.1.length ∧
    (lowerCode n c).2.length = c.2.length := by
  have h := fold_pushCode_length n (initialCode n) c.1
  change _ ≤ (recoverPairs n n).length + _ at h
  rw [recoverPairs_length] at h
  exact ⟨h, List.length_map _⟩

private theorem recoverPrefix_address (n k : ℕ) (hk : k ≤ n) (i : Fin k) :
    ((recoverPrefix n k hk).wire i).val = 2 * i.val + 1 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    let h := Nat.le_of_succ_le hk
    let s := recoverPrefix n k h
    let e := recover s.program ⟨k, hk⟩
    change (Fin.lastCases (motive := fun _ => Fin e.size) e.result
      (fun j => e.lift (s.wire j)) i).val = _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.lastCases_last]
      change s.size + 1 = 2 * k + 1
      rw [recoverPrefix_size n k h]
    · rw [Fin.lastCases_castSucc]
      exact ih h j

private def unitRows (pairs : List (ℕ × ℕ)) : List (Unit × List ℕ) :=
  pairs.map fun pair => ((), [pair.1, pair.2])

private theorem code_ports_ne {n k : ℕ} (p : Program signature (n + 2) k)
    (hp : DistinctPorts p) {a b : ℕ} (hrow : ((), [a, b]) ∈ p.code) : a ≠ b := by
  induction p with
  | empty =>
    simp only [Program.code_empty, List.not_mem_nil] at hrow
  | gate p l ih =>
    change DistinctPorts p ∧ l.wires 0 ≠ l.wires 1 at hp
    rw [Program.code_gate, List.mem_append, List.mem_singleton] at hrow
    rcases hrow with hrow | hrow
    · exact ih hp.1 hrow
    · have hargs := congrArg Prod.snd hrow
      change [a, b] = List.ofFn (fun j : Fin 2 => (l.wires j).toNat) at hargs
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
        List.cons.injEq, and_true] at hargs
      intro heq
      exact hp.2 (Wire.toNat_injective (hargs.1.symm.trans (heq.trans hargs.2)))

/-- Matching raw NOR rows read two different predecessor addresses when the typed program
has distinct ports. -/
theorem row_predecessors_ne {n k : ℕ} (p : Program signature (n + 2) k)
    (hp : DistinctPorts p) (rows : List (ℕ × ℕ))
    (hcode : p.code = rows.map (fun r => ((), [r.1, r.2])))
    (i : ℕ) (hi : i < rows.length) : rows[i].1 ≠ rows[i].2 := by
  apply code_ports_ne p hp
  rw [hcode]
  exact List.mem_map.mpr ⟨rows[i], List.getElem_mem hi, rfl⟩

/-- Each predecessor of a matching raw NOR row is an input or an earlier gate. -/
theorem row_predecessors_lt {n m : ℕ} (c : Circuit signature (n + 2) m)
    (rows : List (ℕ × ℕ))
    (hcode : c.code.1 = rows.map (fun r => ((), [r.1, r.2])))
    (i : ℕ) (hi : i < rows.length) :
    rows[i].1 < n + 2 + i ∧ rows[i].2 < n + 2 + i := by
  have hvalid := (Circuit.isSome_ofCode_iff (m := m) (n := n + 2) (code := c.code)).mp
    (by rw [Circuit.ofCode_code]; rfl)
  have hrows := hvalid.1
  rw [hcode] at hrows
  have hbound := (hrows.getElem i (by simpa only [List.length_map] using hi)).2
  simp only [List.getElem_map, Nat.add_zero] at hbound
  exact ⟨hbound _ (List.mem_cons_self ..),
    hbound _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

/-- A coloring that agrees with the fixed-port input and satisfies each raw row's NOR equation
reads out the typed circuit's output in its designated order. -/
theorem readout_eq_eval {n m : ℕ} (c : Circuit signature (n + 2) m)
    (rows : List (ℕ × ℕ))
    (hcode : c.code.1 = rows.map (fun r => ((), [r.1, r.2])))
    (x : Fin n → Bool) (colors : ℕ → Bool)
    (hinput : ∀ i : Fin (n + 2), colors i.val = pin x i)
    (hrows : ∀ i (hi : i < rows.length),
      colors (n + 2 + i) = !(colors rows[i].1 || colors rows[i].2)) :
    c.code.2.map colors = List.ofFn (c.eval interpretation (pin x)) := by
  have hvalid : Program.IsCodeFrom signature (n + 2) 0 c.code.1 ∧
      c.code.2.length = m ∧ ∀ i ∈ c.code.2, i < n + 2 + c.code.1.length :=
    Circuit.isSome_ofCode_iff.mp (by rw [Circuit.ofCode_code]; rfl)
  let input := List.ofFn (pin x)
  let values := evalCode interpretation false input c.code.1
  have hlen : input.length = n + 2 := List.length_ofFn
  have hvalid' : Program.IsCodeFrom signature input.length 0 c.code.1 := by
    rw [hlen]
    exact hvalid.1
  have hsize : c.code.1.length = rows.length := by rw [hcode, List.length_map]
  have hagree (j : ℕ) : j < n + 2 + rows.length → colors j = values.getD j false := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      by_cases hprimary : j < n + 2
      · have hj' : j < input.length := hlen.symm ▸ hprimary
        rw [show values.getD j false = input.getD j false from
          getD_evalCode_of_lt interpretation false input c.code.1 hj']
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
        simpa only [input, List.getElem_ofFn] using hinput ⟨j, hprimary⟩
      · let i := j - (n + 2)
        have hi : i < rows.length := by omega
        have heq : n + 2 + i = j := by omega
        have hg : c.code.1[i]? = some ((), [rows[i].1, rows[i].2]) := by
          simp only [hcode, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
        have heval := getD_evalCode interpretation false input hvalid' hg
        rw [hlen, heq] at heval
        change values.getD j false =
          !(values.getD rows[i].1 false || values.getD rows[i].2 false) at heval
        obtain ⟨h₁, h₂⟩ := row_predecessors_lt c rows hcode i hi
        rw [heq] at h₁ h₂
        calc
          colors j = !(colors rows[i].1 || colors rows[i].2) := heq ▸ hrows i hi
          _ = values.getD j false := by
            rw [heval, ih _ h₁ (h₁.trans hj), ih _ h₂ (h₂.trans hj)]
  rw [← c.evalOutputs_code interpretation false (pin x)]
  change c.code.2.map colors = c.code.2.map (fun j => values.getD j false)
  exact List.map_congr_left fun j hj => hagree j (hsize ▸ hvalid.2.2 j hj)

private theorem lowerOp_code {n k : ℕ} (p : P n k) (op : Op)
    (a : Fin (Boolean.signature.Arity op) → Fin k) :
    let b := fun i => wireNumber n ((a i).val)
    let g := gateBlock n (wireNumber n k) op
      ((List.ofFn b).getD 0 0) ((List.ofFn b).getD 1 0)
    let e := lowerOp p op a
    e.program.code = p.code ++ unitRows g ∧
      wireNumber n e.result.val = wireNumber n k + g.length - 1 ∧
      ∀ i, (e.lift i).val = i.val := by
  cases op with
  | const b =>
    cases b
    · change p.code ++ [((), [n, n + 1])] ++ [((), [wireNumber n k, n])] =
        p.code ++ [((), [n, n + 1]), ((), [wireNumber n k, n])] ∧
        wireNumber n (k + 1) = wireNumber n k + 2 - 1 ∧ ∀ i : Fin k, i.val = i.val
      exact ⟨by rw [List.append_assoc]; rfl, by
        unfold wireNumber
        omega, fun _ => rfl⟩
    · change p.code ++ [((), [n, n + 1])] = p.code ++ [((), [n, n + 1])] ∧
        wireNumber n k = wireNumber n k + 1 - 1 ∧ ∀ i : Fin k, i.val = i.val
      exact ⟨rfl, by omega, fun _ => rfl⟩
  | not =>
    change p.code ++ [((), [wireNumber n (a 0).val, n])] =
      p.code ++ [((), [wireNumber n (a 0).val, n])] ∧
      wireNumber n k = wireNumber n k + 1 - 1 ∧ ∀ i : Fin k, i.val = i.val
    exact ⟨rfl, by omega, fun _ => rfl⟩
  | or =>
    let b : Wire (n + 2) k := if a 0 = a 1 then zero 0 else .gate (a 1)
    let j := wireNumber n (a 0).val
    let l := wireNumber n (a 1).val
    have hj : j = l ↔ a 0 = a 1 := by
      simp only [j, l, wireNumber, Nat.add_left_cancel_iff, Fin.ext_iff]
    have hb : b.toNat = if j = l then n else l := by
      by_cases h : a 0 = a 1
      · simpa only [b, ite_eq_left h, ite_eq_left (hj.mpr h)] using
          (show (zero (n := n) (k := k) 0).toNat = n from rfl)
      · simpa only [b, ite_eq_right h, ite_eq_right (mt hj.mp h)] using
          (show (Wire.gate (inputCount := n + 2) (a 1)).toNat = l from rfl)
    change p.code ++ [((), [j, b.toNat])] ++ [((), [wireNumber n k, n])] =
        p.code ++ [((), [j, if j = l then n else l]), ((), [wireNumber n k, n])] ∧
      wireNumber n (k + 1) = wireNumber n k + 2 - 1 ∧ ∀ i : Fin k, i.val = i.val
    exact ⟨by rw [hb, List.append_assoc]; rfl, by unfold wireNumber; omega, fun _ => rfl⟩
  | and =>
    let e := inv p (a 0)
    let f := inv e.program (e.lift (a 1))
    have hn : f.lift e.result ≠ f.result := by
      intro he
      have hv := congrArg Fin.val he
      change k = k + 1 at hv
      omega
    have ht : safeNor f.program (f.lift e.result) f.result =
        emit f.program (.gate (f.lift e.result)) (.gate f.result)
          (fun he => hn (Wire.gate.inj he)) := by
      simp only [safeNor, ite_eq_right hn]
    change ((e.then' f).then' (safeNor f.program (f.lift e.result) f.result)).program.code =
        p.code ++ unitRows [(wireNumber n (a 0).val, n), (wireNumber n (a 1).val, n),
          (wireNumber n k, wireNumber n k + 1)] ∧
      wireNumber n (((e.then' f).then' (safeNor f.program (f.lift e.result) f.result)).result.val) =
        wireNumber n k + 3 - 1 ∧
      ∀ i, (((e.then' f).then' (safeNor f.program (f.lift e.result) f.result)).lift i).val = i.val
    rw [ht]
    refine ⟨?_, ?_, fun _ => rfl⟩
    · change p.code ++ [((), [wireNumber n (a 0).val, n])] ++
        [((), [wireNumber n (a 1).val, n])] ++
        [((), [wireNumber n k, wireNumber n k + 1])] = _
      rw [List.append_assoc, List.append_assoc]
      rfl
    · change wireNumber n (k + 2) = wireNumber n k + 3 - 1
      unfold wireNumber
      omega

private def registerAddresses {n k : ℕ} (t : Registers n (Wire n k)) : List ℕ :=
  List.ofFn (fun i => wireNumber n (t.wire (.input i)).val) ++
    List.ofFn (fun i => wireNumber n (t.wire (.gate i)).val)

private theorem registerAddresses_lookup {n k : ℕ} (t : Registers n (Wire n k)) (w : Wire n k) :
    (registerAddresses t).getD w.toNat 0 = wireNumber n (t.wire w).val := by
  cases w with
  | input i => exact Wire.getD_append_toNat _ _ 0 (.input i)
  | gate i => exact Wire.getD_append_toNat _ _ 0 (.gate i)

private theorem registerAddresses_remap {n k m : ℕ} (t : Registers n (Wire n k))
    (w : Fin m → Wire n k) :
    (List.ofFn fun i => (w i).toNat).map (fun i => (registerAddresses t).getD i 0) =
      List.ofFn (fun i => wireNumber n (t.wire (w i)).val) := by
  simp only [List.map_ofFn, Function.comp_def, registerAddresses_lookup]

private theorem fold_pushCode_spec {n k : ℕ} (p : Program Boolean.signature n k) :
    let t := lowerProgram (recoverPrefix n n le_rfl) p
    let s := p.code.foldl (pushCode n) (initialCode n)
    t.program.code = unitRows s.pairs ∧ registerAddresses t = s.addresses := by
  induction p with
  | empty =>
    refine ⟨recoverPrefix_code n n le_rfl, ?_⟩
    change List.ofFn (fun i : Fin n => wireNumber n ((recoverPrefix n n le_rfl).wire i).val) ++ [] =
      (List.range n).map (fun i => wireNumber n (2 * i + 1))
    simp only [List.append_nil, recoverPrefix_address, List.ofFn_eq_map,
      ← List.map_coe_finRange_eq_range, List.map_map, Function.comp_def]
  | @gate k p l ih =>
    let t := lowerProgram (recoverPrefix n n le_rfl) p
    let s := p.code.foldl (pushCode n) (initialCode n)
    let a := fun i => t.wire (l.wires i)
    let b := List.ofFn (fun i => wireNumber n (a i).val)
    let e := lowerOp t.program l.op a
    let g := gateBlock n (wireNumber n t.size) l.op (b.getD 0 0) (b.getD 1 0)
    let r := wireNumber n t.size + g.length - 1
    obtain ⟨hcode, haddr⟩ :
        t.program.code = unitRows s.pairs ∧ registerAddresses t = s.addresses := ih
    have hs : s.pairs.length = t.size := by
      have hlen := (congrArg List.length hcode.symm).trans (Program.length_code t.program)
      simpa only [unitRows, List.length_map] using hlen
    have ha : l.code.2.map (fun i => s.addresses.getD i 0) = b := by
      rw [← haddr]
      exact registerAddresses_remap t l.wires
    obtain ⟨he, hresult, hlift⟩ : e.program.code = t.program.code ++ unitRows g ∧
        wireNumber n e.result.val = r ∧ ∀ i, (e.lift i).val = i.val :=
      lowerOp_code t.program l.op a
    have hpush : pushCode n s l.code = ⟨s.pairs ++ g, s.addresses ++ [r]⟩ := by
      simp only [pushCode, hs, ha, Line.code_fst, r, g]
    rw [Program.code_gate, List.foldl_append, List.foldl_cons, List.foldl_nil, hpush]
    refine ⟨?_, ?_⟩
    · change e.program.code = unitRows (s.pairs ++ g)
      simpa only [hcode, unitRows, List.map_append] using he
    · change registerAddresses (⟨e.program, Wire.lastCases e.result
        (fun w => e.lift (t.wire w))⟩ : Registers n (Wire n (k + 1))) = _
      let gates (i : Fin (k + 1)) := wireNumber n
        (Wire.lastCases (motive := fun _ : Wire n (k + 1) => Fin e.size)
          e.result (fun w => e.lift (t.wire w)) (.gate i)).val
      change List.ofFn (fun i => wireNumber n (e.lift (t.wire (.input i))).val) ++
        List.ofFn gates = s.addresses ++ [r]
      rw [← haddr, List.ofFn_succ_last (f := gates)]
      simp only [gates, Wire.lastCases, Fin.lastCases_last, Fin.lastCases_castSucc, hlift, hresult,
        registerAddresses, List.append_assoc]

private theorem lowerCode_code {n m : ℕ} (c : Circuit Boolean.signature n m) :
    ((lower c).code.1 = unitRows (lowerCode n c.code).1) ∧
    ((lower c).code.2 = (lowerCode n c.code).2) := by
  let t := lowerProgram (recoverPrefix n n le_rfl) c.program
  let s := c.program.code.foldl (pushCode n) (initialCode n)
  obtain ⟨hcode, haddr⟩ :
      t.program.code = unitRows s.pairs ∧ registerAddresses t = s.addresses :=
    fold_pushCode_spec c.program
  have houtputs := (registerAddresses_remap t c.outputs).symm
  rw [haddr] at houtputs
  exact ⟨hcode, houtputs⟩

section UniformCode

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev encPairs : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

private abbrev encAddresses : List ℕ ↪ List Bool := encList encNat

private enc_structure encCodeState : CodeState where
  pairs : encPairs,
  addresses : encAddresses

private abbrev encLowerInput : ℕ × Cslib.Complexity.CircuitCode ↪ List Bool :=
  encProd encUnary Boolean.encCode

private theorem remap_polyTime {α : Type} {enc : α ↪ List Bool}
    {table indices : α → List ℕ}
    (ht : ComputableInPolyTime table enc encAddresses)
    (hi : ComputableInPolyTime indices enc encAddresses) :
    ComputableInPolyTime (fun x => (indices x).map fun i => (table x).getD i 0)
      enc encAddresses :=
  mapWithInput hi (listGetD_binary 0 (ht.comp (fst enc encNat)) (snd enc encNat))

private theorem initialCode_polyTime : ComputableInPolyTime initialCode encUnary encCodeState := by
  have hp : ComputableInPolyTime (fun n => recoverPairs n n) encUnary encPairs :=
    recoverPairs_polyTime.comp (id'.prod id')
  have hindex : ComputableInPolyTime (fun p : ℕ × ℕ => wireNumber p.1 (2 * p.2 + 1))
      (encProd encUnary encUnary) encNat := by
    have hn := unary_to_binary.comp (fst encUnary encUnary)
    have hi := unary_to_binary.comp (snd encUnary encUnary)
    polytime [wireNumber]
  have ha : ComputableInPolyTime (fun n => (List.range n).map fun i => wireNumber n (2 * i + 1))
      encUnary encAddresses :=
    mapWith hindex id' range
  exact encCodeState_mk_polyTime hp ha

private theorem gateBlock_polyTime {α : Type} {enc : α ↪ List Bool}
    {n next a b : α → ℕ} {op : α → Op}
    (hn : ComputableInPolyTime n enc encNat) (hnext : ComputableInPolyTime next enc encNat)
    (hop : ComputableInPolyTime op enc Boolean.encOp)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => gateBlock (n x) (next x) (op x) (a x) (b x))
      enc encPairs := by
  refine finite_cases (branch := fun o x => gateBlock (n x) (next x) o (a x) (b x)) hop ?_
  intro o
  have hn' := binary_add' hn (const (1 : ℕ))
  have hnext' := binary_add' hnext (const (1 : ℕ))
  cases o with
  | const value => cases value <;> polytime [gateBlock]
  | not | and | or => polytime [gateBlock]

private abbrev encCodeStep : (ℕ × CodeState) × (Op × List ℕ) ↪ List Bool :=
  encProd (encProd encUnary encCodeState) Boolean.encGate

private theorem pushCode_polyTime :
    ComputableInPolyTime (fun p : (ℕ × CodeState) × (Op × List ℕ) =>
      pushCode p.1.1 p.1.2 p.2) encCodeStep encCodeState := by
  let input := encProd encUnary encCodeState
  have hleft := fst input Boolean.encGate
  have hright := snd input Boolean.encGate
  have hn := unary_to_binary.comp hleft.fst'
  have hp := encCodeState_pairs_polyTime hleft.snd'
  have ht := encCodeState_addresses_polyTime hleft.snd'
  have hr := remap_polyTime ht hright.snd'
  have hnext := binary_add' (binary_add' hn (const 2)) (length_list_binary' hp)
  have hblock := gateBlock_polyTime hn hnext hright.fst'
    (listGetD_binary 0 hr (const 0)) (listGetD_binary 0 hr (const 1))
  have hlast := binary_sub' (binary_add' hnext (length_list_binary' hblock)) (const 1)
  exact encCodeState_mk_polyTime (listAppend' hp hblock)
    (listAppend' ht (cons' hlast (const [])))

private theorem lowerCode_polyTime :
    ComputableInPolyTime (fun p : ℕ × Cslib.Complexity.CircuitCode => lowerCode p.1 p.2)
      encLowerInput encCode := by
  let cap (x : ℕ × Cslib.Complexity.CircuitCode) := 3 * x.1 + 3 * x.2.1.length + 5
  let cost (x : ℕ × Cslib.Complexity.CircuitCode) := 38 * cap x + 19
  let budget (x : ℕ × Cslib.Complexity.CircuitCode) :=
    (encCodeState (initialCode x.1)).length + x.2.1.length * cost x
  have hn := fst encUnary Boolean.encCode
  have hg := (snd encUnary Boolean.encCode).fst'
  have ho := (snd encUnary Boolean.encCode).snd'
  have hi := initialCode_polyTime.comp hn
  have hcount := ((length_list Boolean.encGate).comp hg).polyBounded
  have hbudget : PolyBounded (fun x => (encLowerInput x).length) budget := by
    dsimp only [budget, cost, cap]
    growth_poly [hn.polyBounded, hcount, hi.polyBounded_length]
  -- Only addresses are read back; charge for each NOR block only when it is appended.
  have hfold : ComputableInPolyTime
      (fun x => x.2.1.foldl (pushCode x.1) (initialCode x.1)) encLowerInput encCodeState := by
    refine (foldlWith_spec (size := budget) hn hg hi pushCode_polyTime
      (fun x seen s => s.pairs.length ≤ 2 * x.1 + 3 * seen.length ∧
        (∀ i ∈ s.addresses, i ≤ cap x) ∧ (encCodeState s).length ≤
          (encCodeState (initialCode x.1)).length + seen.length * cost x) ?_ ?_ hbudget ?_).1
    · intro x
      refine ⟨?_, ?_, Nat.le_add_right _ _⟩
      · exact (recoverPairs_length x.1 x.1).le
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
        have hi' := List.mem_range.mp hi
        change i < x.1 at hi'
        change wireNumber x.1 (2 * i + 1) ≤ cap x
        dsimp only [wireNumber, cap]
        omega
    · intro x seen s line hprefix ⟨hlen, haddr, hbits⟩
      let w := wireNumber x.1 s.pairs.length
      let args := line.2.map fun i => s.addresses.getD i 0
      let block := gateBlock x.1 w line.1 (args.getD 0 0) (args.getD 1 0)
      let result := w + block.length - 1
      have hp := hprefix.length_le
      simp only [List.length_append, List.length_singleton] at hp
      have hw : w + 2 ≤ cap x := by
        dsimp only [w, wireNumber, cap]
        omega
      have hn' : x.1 + 1 ≤ cap x := by
        dsimp only [cap]
        omega
      have hb : block.length ≤ 3 := (gateBlock_length x.1 w line.1 _ _).2
      have hresult : w + block.length - 1 ≤ cap x := by omega
      have hget (j : ℕ) : args.getD j 0 ≤ cap x :=
        List.getD_le_of_forall_le (List.forall_mem_map.2 fun i _ =>
          List.getD_le_of_forall_le haddr i) j
      have h₀ := hget 0
      have h₁ := hget 1
      have hor : (if args.getD 0 0 = args.getD 1 0 then x.1 else args.getD 1 0) ≤ cap x := by
        split <;> omega
      have hblock : (encPairs block).length ≤ 3 * (2 * (3 * cap x + 1) + 1) := by
        refine length_encList_le_mul _ hb (fun r hr => ?_)
        change r ∈ gateBlock x.1 w line.1 (args.getD 0 0) (args.getD 1 0) at hr
        have hrow : r.1 ≤ cap x ∧ r.2 ≤ cap x := by
          cases line.1 with
          | const v => cases v <;> simp only [gateBlock] at hr <;> grind
          | not | and | or =>
            simp only [gateBlock] at hr
            grind
        rw [length_encProd]
        have := (length_encNat_le_self r.1).trans hrow.1
        have := (length_encNat_le_self r.2).trans hrow.2
        omega
      have hresultBits := (length_encNat_le_self result).trans hresult
      refine ⟨?_, ?_, ?_⟩
      · change (s.pairs ++ block).length ≤ 2 * x.1 + 3 * (seen ++ [line]).length
        simp only [List.length_append, List.length_singleton]
        omega
      · exact List.forall_mem_append.2 ⟨haddr, List.forall_mem_singleton.2 hresult⟩
      · change (encCodeState ⟨s.pairs ++ block, s.addresses ++ [result]⟩).length ≤ _
        simp only [encCodeState_apply, length_encProd, List.length_append, List.length_singleton,
          Nat.add_mul, Nat.one_mul]
          at hbits ⊢
        rw [length_encList_append_singleton, encList_append, List.length_append]
        dsimp only [cost, encPairs, encAddresses] at hbits hblock ⊢
        omega
    · intro x seen s hprefix hs
      exact hs.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (cost x) hprefix.length_le) _)
  exact (encCodeState_pairs_polyTime hfold).prod
    (remap_polyTime (encCodeState_addresses_polyTime hfold) ho)

end UniformCode

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Uniformly lower a Boolean circuit family, retaining its output order. The code contains
execution-order predecessor pairs and the addresses of the designated outputs. -/
theorem exists_uniformLowering {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ}
    (c : (a : α) → Circuit Boolean.signature (n a) (m a))
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime (fun a => (c a).code) enc Boolean.encCode) :
    ∃ code : α → List (ℕ × ℕ) × List ℕ,
      ComputableInPolyTime code enc encCode ∧
      ∀ a,
        (lower (c a)).code.1 = (code a).1.map (fun r => ((), [r.1, r.2])) ∧
        (lower (c a)).code.2 = (code a).2 ∧
        primaryReads (lower (c a)).program = List.ofFn id ∧
        DistinctPorts (lower (c a)).program ∧
        ∀ x : Fin (n a) → Bool,
          List.ofFn ((lower (c a)).eval interpretation (pin x)) =
            Cslib.Complexity.evalCircuitOutputs (c a).code (List.ofFn x) := by
  refine ⟨fun a => lowerCode (n a) (c a).code, lowerCode_polyTime.comp (hn.prod hc), fun a => ?_⟩
  obtain ⟨hrows, houtputs⟩ := lowerCode_code (c a)
  obtain ⟨hreads, hports⟩ := lower_ports (c a)
  exact ⟨hrows, houtputs, hreads, hports, fun x => by
    rw [eval_lower, Cslib.Complexity.evalCircuitOutputs_code]⟩

/-! ## Designated sink taps

The input output-list is `scoreMSB ++ move`, with `scoreWidth` the split point. The score
has already been oriented by the caller; this pass does not reinterpret its numeric value.
In reverse-topological numbering, the final sinks are, in order: score LSB first, its bitwise
complement in the same order, then two copies of the move in primary-input order. Thus the
zero-based sink offsets are `0`, `scoreWidth`, `2 * scoreWidth` and
`2 * scoreWidth + moveWidth`. The emitted program itself remains in execution order.

The preparatory inverter for each source output is kept outside the sink suffix. Every sink
reads an earlier gate and a fixed zero, not another sink or a primary input. In particular,
repeated source addresses do not identify taps. An empty word contributes no sinks; with both
words empty the pass appends nothing. The positive-size assumptions of the graph reduction are
not required or manufactured here.
-/

private def tapDrivers {α : Type} (scoreWidth : ℕ) (original inverted : List α) : List α :=
  (inverted.take scoreWidth).reverse ++ (original.take scoreWidth).reverse ++
    inverted.drop scoreWidth ++ inverted.drop scoreWidth

private structure InvBank {n k : ℕ} (p : P n k) where
  {size : ℕ}
  program : P n size
  lift : Fin k → Fin size
  outputs : List (Fin size)

private def appendInvBank {n : ℕ} {α : Type} :
    (refs : List α) → ∀ {k : ℕ} (p : P n k), (α → Fin k) → InvBank p
  | [], _, p, _ => ⟨p, id, []⟩
  | r :: rs, _, p, resolve =>
    let e := inv p (resolve r)
    let b := appendInvBank rs e.program (e.lift ∘ resolve)
    ⟨b.program, b.lift ∘ e.lift, b.lift e.result :: b.outputs⟩

private theorem appendInvBank_spec {n : ℕ} {α : Type} (refs : List α)
    {k : ℕ} (p : P n k) (resolve : α → Fin k) :
    let b := appendInvBank refs p resolve
    (∀ i, (b.lift i).val = i.val) ∧
    (∀ x i, b.program.eval interpretation (pin x) (b.lift i) =
      p.eval interpretation (pin x) i) ∧
    b.outputs.map Fin.val = List.range' k refs.length ∧
    b.outputs.map (fun i x => b.program.eval interpretation (pin x) i) =
      refs.map (fun r x => !p.eval interpretation (pin x) (resolve r)) ∧
    primaryReads b.program = primaryReads p ∧
    (DistinctPorts p → DistinctPorts b.program) := by
  induction refs generalizing k with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, id⟩
  | cons r rs ih =>
    let e := inv p (resolve r)
    let b := appendInvBank rs e.program (e.lift ∘ resolve)
    obtain ⟨hlift, heval, hnumber, hout, hreads, hports⟩ :=
      ih e.program (e.lift ∘ resolve)
    refine ⟨fun i => (hlift (e.lift i)).trans rfl,
      fun x i => (heval x (e.lift i)).trans (e.eval_lift x i), ?_, ?_, ?_,
      fun h => hports (e.distinct h)⟩
    · change (b.lift e.result).val :: b.outputs.map Fin.val = _
      rw [hlift, hnumber]
      rfl
    · change (fun x => b.program.eval interpretation (pin x) (b.lift e.result)) ::
        (b.outputs.map fun i x => b.program.eval interpretation (pin x) i) = _
      have hh : (fun x => b.program.eval interpretation (pin x) (b.lift e.result)) =
          (fun x => !p.eval interpretation (pin x) (resolve r)) := by
        funext x
        exact (heval x e.result).trans (eval_inv p (resolve r) x)
      rw [hh, hout]
      congr 1
      apply List.map_congr_left
      intro r' _
      funext x
      exact congrArg Bool.not (e.eval_lift x (resolve r'))
    · change primaryReads b.program = _
      rw [hreads, e.primaryReads_eq, reads_inv p (resolve r), List.append_nil]

private def attachTaps {n k : ℕ} (p : P n k) (scoreWidth : ℕ) (outputs : List (Fin k)) :
    InvBank p :=
  let prep := appendInvBank outputs p id
  let drivers := tapDrivers scoreWidth (outputs.map prep.lift) prep.outputs
  let sinks := appendInvBank drivers.reverse prep.program id
  ⟨sinks.program, sinks.lift ∘ prep.lift, sinks.outputs.reverse⟩

private def lowerWithTaps {n m : ℕ} (c : Circuit Boolean.signature n m) (scoreWidth : ℕ) :=
  let t := lowerProgram (recoverPrefix n n le_rfl) c.program
  attachTaps t.program scoreWidth (List.ofFn fun i => t.wire (c.outputs i))

private def invRows (n : ℕ) (addresses : List ℕ) : List (ℕ × ℕ) :=
  addresses.map fun i => (i, n)

private theorem appendInvBank_code {n : ℕ} {α : Type} (refs : List α)
    {k : ℕ} (p : P n k) (resolve : α → Fin k) :
    (appendInvBank refs p resolve).program.code =
      p.code ++ unitRows (invRows n (refs.map fun r => wireNumber n (resolve r).val)) := by
  induction refs generalizing k with
  | nil => exact (List.append_nil _).symm
  | cons r rs ih =>
    let e := inv p (resolve r)
    change (appendInvBank rs e.program (e.lift ∘ resolve)).program.code = _
    rw [ih e.program (e.lift ∘ resolve)]
    change (p.code ++ [((), [wireNumber n (resolve r).val, n])]) ++
      unitRows (invRows n (rs.map fun r' => wireNumber n (resolve r').val)) = _
    rw [List.append_assoc]
    rfl

private theorem tapDrivers_map {α β : Type} (f : α → β) (scoreWidth : ℕ)
    (original inverted : List α) :
    (tapDrivers scoreWidth original inverted).map f =
      tapDrivers scoreWidth (original.map f) (inverted.map f) := by
  simp only [tapDrivers, List.map_append, List.map_reverse, List.map_take, List.map_drop]

private theorem appendInvBank_eval {n : ℕ} {α : Type} (refs : List α)
    {k : ℕ} (p : P n k) (resolve : α → Fin k) (x : Fin n → Bool) :
    let b := appendInvBank refs p resolve
    b.outputs.map (b.program.eval interpretation (pin x)) =
      refs.map (fun r => !p.eval interpretation (pin x) (resolve r)) := by
  obtain ⟨_, _, _, h, _, _⟩ := appendInvBank_spec refs p resolve
  calc
    _ = ((appendInvBank refs p resolve).outputs.map
        (fun i y => (appendInvBank refs p resolve).program.eval interpretation (pin y) i)).map
        (fun f => f x) := (List.map_map ..).symm
    _ = (refs.map (fun r y => !p.eval interpretation (pin y) (resolve r))).map
        (fun f => f x) := congrArg (List.map (fun f => f x)) h
    _ = _ := List.map_map ..

private theorem attachTaps_eval {n k : ℕ} (p : P n k) (scoreWidth : ℕ)
    (outputs : List (Fin k)) (x : Fin n → Bool) :
    let c := attachTaps p scoreWidth outputs
    let values := outputs.map (p.eval interpretation (pin x))
    c.outputs.map (c.program.eval interpretation (pin x)) =
      (values.take scoreWidth).reverse ++ ((values.take scoreWidth).map Bool.not).reverse ++
        values.drop scoreWidth ++ values.drop scoreWidth := by
  let prep := appendInvBank outputs p id
  let drivers := tapDrivers scoreWidth (outputs.map prep.lift) prep.outputs
  let sinks := appendInvBank drivers.reverse prep.program id
  let values := outputs.map (p.eval interpretation (pin x))
  let f := fun i => !prep.program.eval interpretation (pin x) i
  obtain ⟨_, hp, _, _, _, _⟩ := appendInvBank_spec outputs p id
  have hpos : prep.outputs.map f = values := by
    have hn := appendInvBank_eval outputs p id x
    change prep.outputs.map (prep.program.eval interpretation (pin x)) = _ at hn
    change prep.outputs.map (Bool.not ∘ prep.program.eval interpretation (pin x)) = _
    rw [← List.map_map, hn, List.map_map]
    apply List.map_congr_left
    intro i _
    exact Bool.not_not (p.eval interpretation (pin x) i)
  have hneg : (outputs.map prep.lift).map f = values.map Bool.not := by
    change (outputs.map prep.lift).map f = (outputs.map _).map Bool.not
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro i _
    exact congrArg Bool.not (hp x i)
  have h := appendInvBank_eval drivers.reverse prep.program id x
  change sinks.outputs.map (sinks.program.eval interpretation (pin x)) = drivers.reverse.map f at h
  change sinks.outputs.reverse.map (sinks.program.eval interpretation (pin x)) = _
  rw [List.map_reverse, h, List.map_reverse, List.reverse_reverse, tapDrivers_map, hneg, hpos]
  change tapDrivers scoreWidth (values.map Bool.not) values =
    (values.take scoreWidth).reverse ++ ((values.take scoreWidth).map Bool.not).reverse ++
      values.drop scoreWidth ++ values.drop scoreWidth
  simp only [tapDrivers, List.map_take]

private theorem lowerWithTaps_eval {n m : ℕ} (c : Circuit Boolean.signature n m)
    (scoreWidth : ℕ) (x : Fin n → Bool) :
    let network := lowerWithTaps c scoreWidth
    let values := List.ofFn (c.eval Boolean.interpretation x)
    network.outputs.map (network.program.eval interpretation (pin x)) =
      (values.take scoreWidth).reverse ++ ((values.take scoreWidth).map Bool.not).reverse ++
        values.drop scoreWidth ++ values.drop scoreWidth := by
  let t := lowerProgram (recoverPrefix n n le_rfl) c.program
  have h := attachTaps_eval t.program scoreWidth (List.ofFn fun i => t.wire (c.outputs i)) x
  have hvalues :
      (List.ofFn fun i => t.wire (c.outputs i)).map (t.program.eval interpretation (pin x)) =
        List.ofFn (c.eval Boolean.interpretation x) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (eval_lower c x)
  dsimp only at h
  rw [hvalues] at h
  exact h

private theorem attachTaps_ports {n k : ℕ} (p : P n k) (scoreWidth : ℕ) (outputs : List (Fin k)) :
    let c := attachTaps p scoreWidth outputs
    primaryReads c.program = primaryReads p ∧
      (DistinctPorts p → DistinctPorts c.program) := by
  let prep := appendInvBank outputs p id
  let drivers := tapDrivers scoreWidth (outputs.map prep.lift) prep.outputs
  obtain ⟨_, _, _, _, h₁, d₁⟩ := appendInvBank_spec outputs p id
  obtain ⟨_, _, _, _, h₂, d₂⟩ := appendInvBank_spec drivers.reverse prep.program id
  exact ⟨h₂.trans h₁, fun h => d₂ (d₁ h)⟩

private def attachTapCode (n scoreWidth : ℕ) (pairs : List (ℕ × ℕ)) (outputs : List ℕ) :
    List (ℕ × ℕ) × List ℕ :=
  let negated := List.range' (wireNumber n pairs.length) outputs.length
  let drivers := tapDrivers scoreWidth outputs negated
  let beforeSinks := pairs ++ invRows n outputs
  (beforeSinks ++ invRows n drivers.reverse,
    (List.range' (wireNumber n beforeSinks.length) drivers.length).reverse)

private def lowerCodeWithTaps (n scoreWidth : ℕ) (code : Cslib.Complexity.CircuitCode) :
    List (ℕ × ℕ) × List ℕ :=
  let c := lowerCode n code
  attachTapCode n scoreWidth c.1 c.2

section UniformTaps

open Turing.MultiTapeTM ComputableInPolyTime

private theorem attachTapCode_polyTime {α : Type} {enc : α ↪ List Bool}
    {n scoreWidth : α → ℕ} {pairs : α → List (ℕ × ℕ)} {outputs : α → List ℕ}
    (hn : ComputableInPolyTime n enc encNat)
    (hs : ComputableInPolyTime scoreWidth enc encUnary)
    (hp : ComputableInPolyTime pairs enc encPairs)
    (ho : ComputableInPolyTime outputs enc encAddresses) :
    ComputableInPolyTime (fun x => attachTapCode (n x) (scoreWidth x) (pairs x) (outputs x))
      enc encCode := by
  have hrows {addresses : α → List ℕ} (ha : ComputableInPolyTime addresses enc encAddresses) :
      ComputableInPolyTime (fun x => invRows (n x) (addresses x)) enc encPairs :=
    mapWith ((snd encNat encNat).prod (fst encNat encNat)) hn ha
  -- Only the offset is binary; the number of entries is funded by the length of a computed list.
  have haddresses {rows : α → List (ℕ × ℕ)} {addresses : α → List ℕ}
      (hr : ComputableInPolyTime rows enc encPairs)
      (ha : ComputableInPolyTime addresses enc encAddresses) :
      ComputableInPolyTime (fun x => List.range' (wireNumber (n x) (rows x).length)
        (addresses x).length) enc encAddresses := by
    have hstart : ComputableInPolyTime (fun x => wireNumber (n x) (rows x).length) enc encNat :=
      binary_add' (binary_add' hn (const 2)) (length_list_binary' hr)
    have hadd := binary_add' (fst encNat encNat) (snd encNat encNat)
    simpa only [List.range'_eq_map_range] using
      mapWith hadd hstart (range_binary' (length_list' ha))
  let negated x := List.range' (wireNumber (n x) (pairs x).length) (outputs x).length
  let drivers x := tapDrivers (scoreWidth x) (outputs x) (negated x)
  let beforeSinks x := pairs x ++ invRows (n x) (outputs x)
  have hneg : ComputableInPolyTime negated enc encAddresses := haddresses hp ho
  have hdrivers : ComputableInPolyTime drivers enc encAddresses := by
    have hmove := listDropWithInput hneg hs
    exact listAppend'
      (listAppend'
        (listAppend' (listReverseWithInput (listTakeWithInput hneg hs))
          (listReverseWithInput (listTakeWithInput ho hs))) hmove) hmove
  have hbefore : ComputableInPolyTime beforeSinks enc encPairs := listAppend' hp (hrows ho)
  exact (listAppend' hbefore (hrows (listReverseWithInput hdrivers))).prod
    (listReverseWithInput (haddresses hbefore hdrivers))

private abbrev encLowerWithTapsInput : ℕ × (ℕ × Cslib.Complexity.CircuitCode) ↪ List Bool :=
  encProd encUnary encLowerInput

private theorem lowerCodeWithTaps_polyTime :
    ComputableInPolyTime (fun p : ℕ × (ℕ × Cslib.Complexity.CircuitCode) =>
      lowerCodeWithTaps p.1 p.2.1 p.2.2) encLowerWithTapsInput encCode := by
  have hn := fst encUnary encLowerInput
  have htail := snd encUnary encLowerInput
  have hcode := lowerCode_polyTime.comp (hn.prod htail.snd')
  exact attachTapCode_polyTime (unary_to_binary.comp hn) htail.fst' hcode.fst' hcode.snd'

end UniformTaps

private theorem attachTaps_code {n k : ℕ} (p : P n k) (pairs : List (ℕ × ℕ))
    (hcode : p.code = unitRows pairs) (scoreWidth : ℕ) (outputs : List (Fin k)) :
    let c := attachTaps p scoreWidth outputs
    let code := attachTapCode n scoreWidth pairs (outputs.map fun i => wireNumber n i.val)
    c.program.code = unitRows code.1 ∧
      c.outputs.map (fun i => wireNumber n i.val) = code.2 := by
  let prep := appendInvBank outputs p id
  let base := outputs.map fun i => wireNumber n i.val
  let drivers := tapDrivers scoreWidth (outputs.map prep.lift) prep.outputs
  let beforeSinks := pairs ++ invRows n base
  let negated := List.range' (wireNumber n pairs.length) base.length
  let encodedDrivers := tapDrivers scoreWidth base negated
  let sinks := appendInvBank drivers.reverse prep.program id
  have hk : pairs.length = k := by
    have h := congrArg List.length hcode
    rw [Program.length_code, unitRows, List.length_map] at h
    exact h.symm
  obtain ⟨hlift, _, hnum, _, _, _⟩ := appendInvBank_spec outputs p id
  have hprep : prep.program.code = unitRows beforeSinks := by
    change prep.program.code = unitRows (pairs ++ invRows n base)
    rw [appendInvBank_code, hcode]
    exact (List.map_append ..).symm
  have hsize : beforeSinks.length = prep.size := by
    have h := congrArg List.length hprep
    change prep.program.code.length = (unitRows beforeSinks).length at h
    rw [Program.length_code, unitRows, List.length_map] at h
    exact h.symm
  have hbase : (outputs.map prep.lift).map (fun i => wireNumber n i.val) = base := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact congrArg (wireNumber n) (hlift i)
  have hneg : prep.outputs.map (fun i => wireNumber n i.val) = negated := by
    change prep.outputs.map (wireNumber n ∘ Fin.val) = _
    rw [← List.map_map, hnum]
    simp only [negated, hk, List.length_map, base, List.range'_eq_map_range, List.map_map]
    apply List.map_congr_left
    intro i _
    exact (Nat.add_assoc (n + 2) k i).symm
  have hdrivers : drivers.map (fun i => wireNumber n i.val) = encodedDrivers := by
    unfold drivers encodedDrivers
    rw [tapDrivers_map, hbase, hneg]
  obtain ⟨_, _, hsink, _, _, _⟩ := appendInvBank_spec drivers.reverse prep.program id
  change sinks.program.code = unitRows (beforeSinks ++ invRows n encodedDrivers.reverse) ∧
    sinks.outputs.reverse.map (fun i => wireNumber n i.val) =
      (List.range' (wireNumber n beforeSinks.length) encodedDrivers.length).reverse
  refine ⟨?_, ?_⟩
  · rw [appendInvBank_code, hprep, List.map_reverse]
    change unitRows beforeSinks ++
      unitRows (invRows n (drivers.map fun i => wireNumber n i.val).reverse) = _
    rw [hdrivers]
    exact (List.map_append ..).symm
  · have hlen := congrArg List.length hdrivers
    change sinks.outputs.reverse.map (wireNumber n ∘ Fin.val) = _
    rw [List.map_reverse, ← List.map_map, hsink, hsize]
    simp only [List.length_reverse, List.length_map] at *
    rw [← hlen]
    simp only [List.range'_eq_map_range, List.map_map]
    apply congrArg List.reverse
    apply List.map_congr_left
    intro i _
    exact (Nat.add_assoc (n + 2) prep.size i).symm

private theorem lowerWithTaps_code {n m : ℕ} (c : Circuit Boolean.signature n m) (scoreWidth : ℕ) :
    let network := lowerWithTaps c scoreWidth
    let code := lowerCodeWithTaps n scoreWidth c.code
    network.program.code = unitRows code.1 ∧
      network.outputs.map (fun i => wireNumber n i.val) = code.2 := by
  let t := lowerProgram (recoverPrefix n n le_rfl) c.program
  let outputs := List.ofFn fun i => t.wire (c.outputs i)
  obtain ⟨hp, ho⟩ := lowerCode_code c
  change t.program.code = unitRows (lowerCode n c.code).1 at hp
  have haddr : outputs.map (fun i => wireNumber n i.val) = (lowerCode n c.code).2 := by
    rw [← ho]
    exact List.map_ofFn
  have h := attachTaps_code t.program (lowerCode n c.code).1 hp scoreWidth outputs
  dsimp only at h
  rw [haddr] at h
  exact h

private theorem lowerWithTaps_ports {n m : ℕ} (c : Circuit Boolean.signature n m) (scoreWidth : ℕ) :
    let network := lowerWithTaps c scoreWidth
    primaryReads network.program = List.ofFn id ∧ DistinctPorts network.program := by
  obtain ⟨hr, hd⟩ := lower_ports c
  obtain ⟨hreads, hports⟩ := attachTaps_ports (lower c).program scoreWidth
    (List.ofFn fun i => (lowerProgram (recoverPrefix n n le_rfl) c.program).wire (c.outputs i))
  exact ⟨hreads.trans hr, hports hd⟩

private theorem lowerCodeWithTaps_suffix {n s : ℕ} (c : Circuit Boolean.signature n (s + n)) :
    let code := lowerCodeWithTaps n s c.code
    code.2 = (List.range' (wireNumber n (code.1.length - 2 * (s + n))) (2 * (s + n))).reverse :=
  by
    let lowered := lowerCode n c.code
    let beforeSinks := lowered.1 ++ invRows n lowered.2
    let negated := List.range' (wireNumber n lowered.1.length) lowered.2.length
    let drivers := tapDrivers s lowered.2 negated
    have houtputs : lowered.2.length = s + n := by
      rw [(lowerCode_length n c.code).2]
      change (List.ofFn (fun i => (c.outputs i).toNat)).length = s + n
      exact List.length_ofFn
    have hdrivers : drivers.length = 2 * (s + n) := by
      simp only [drivers, tapDrivers, negated, List.length_append, List.length_take,
        List.length_reverse, List.length_drop, List.length_range', houtputs]
      have hmin : min s (s + n) = s := Nat.min_eq_left (Nat.le_add_right _ _)
      omega
    change (List.range' (wireNumber n beforeSinks.length) drivers.length).reverse =
      (List.range' (wireNumber n ((beforeSinks ++ invRows n drivers.reverse).length -
        2 * (s + n))) (2 * (s + n))).reverse
    simp only [List.length_append, invRows, List.length_map, List.length_reverse,
      hdrivers, Nat.add_sub_cancel]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Lower a uniformly generated score-and-move circuit family. The code contains execution-order
predecessor pairs and the designated suffix addresses in reverse-topological order. Its typed
realization evaluates these taps as score LSB first, its bitwise complement, and two move copies. -/
theorem exists_uniformTapLowering {α : Type} {enc : α ↪ List Bool} {n s : α → ℕ}
    (c : (a : α) → Circuit Boolean.signature (n a) (s a + n a))
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime (fun a => (c a).code) enc Boolean.encCode) :
    ∃ code : α → List (ℕ × ℕ) × List ℕ,
      ComputableInPolyTime code enc encCode ∧
      ∀ a,
        (code a).2 = (List.range'
          (n a + 2 + ((code a).1.length - 2 * (s a + n a))) (2 * (s a + n a))).reverse ∧
        ∃ (k : ℕ) (p : Program signature (n a + 2) k) (taps : List (Fin k)),
          p.code = (code a).1.map (fun r => ((), [r.1, r.2])) ∧
          taps.map (fun i => n a + 2 + i.val) = (code a).2 ∧
          primaryReads p = List.ofFn id ∧ DistinctPorts p ∧
          ∀ x : Fin (n a) → Bool,
            let values := Cslib.Complexity.evalCircuitOutputs (c a).code (List.ofFn x)
            taps.map (p.eval interpretation (pin x)) =
              (values.take (s a)).reverse ++ ((values.take (s a)).map Bool.not).reverse ++
                values.drop (s a) ++ values.drop (s a) := by
  have hwidth : (fun a => (c a).code.2.length - n a) = s := by
    funext a
    simp only [Circuit.code, List.length_ofFn, Nat.add_sub_cancel]
  have hs : ComputableInPolyTime s enc encUnary :=
    hwidth ▸ unary_sub' (length_list' hc.snd') hn
  refine ⟨fun a => lowerCodeWithTaps (n a) (s a) (c a).code,
    lowerCodeWithTaps_polyTime.comp (hn.prod (hs.prod hc)), fun a => ?_⟩
  refine ⟨lowerCodeWithTaps_suffix (c a), ?_⟩
  let network := lowerWithTaps (c a) (s a)
  obtain ⟨hcode, htaps⟩ := lowerWithTaps_code (c a) (s a)
  obtain ⟨hreads, hports⟩ := lowerWithTaps_ports (c a) (s a)
  refine ⟨network.size, network.program, network.outputs, hcode, htaps, hreads, hports, fun x => ?_⟩
  dsimp only
  rw [Cslib.Complexity.evalCircuitOutputs_code]
  exact lowerWithTaps_eval (c a) (s a) x

private example :
    attachTapCode 1 1 [(0, 1), (3, 1)] [4, 4] =
      ([(0, 1), (3, 1), (4, 1), (4, 1), (6, 1), (6, 1), (4, 1), (5, 1)],
        [10, 9, 8, 7]) := rfl

private example :
    attachTapCode 1 2 [(0, 1), (3, 1)] [3, 4] =
      ([(0, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1)],
        [10, 9, 8, 7]) := rfl

private example : attachTapCode 0 0 [] [] = ([], []) := rfl

private example :
    attachTapCode 0 0 [(0, 1)] [2] =
      ([(0, 1), (2, 0), (3, 0), (3, 0)], [5, 4]) := rfl

private example :
    attachTapCode 0 1 [(0, 1)] [2] =
      ([(0, 1), (2, 0), (2, 0), (3, 0)], [5, 4]) := rfl

private def repeatedOr : Circuit Boolean.signature 1 1 :=
  ⟨Program.empty.gate ⟨.or, fun _ => .input 0⟩, fun _ => .gate 0⟩

private example : lowerCode 1 repeatedOr.code = ([(0, 1), (3, 1), (4, 1), (5, 1)], [6]) :=
  rfl

private example (x : Fin 1 → Bool) :
    (lower repeatedOr).eval interpretation (pin x) 0 = x 0 := by
  rw [eval_lower]
  change (Program.empty.gate (⟨.or, fun _ => .input 0⟩ : Line Boolean.signature 1 0)).eval
    Boolean.interpretation x (Fin.last 0) = x 0
  rw [Program.eval_gate_last]
  change (x 0 || x 0) = x 0
  cases x 0 <;> rfl

private def closedTrue : Circuit Boolean.signature 0 1 :=
  ⟨Program.empty.gate ⟨.const true, Fin.elim0⟩, fun _ => .gate 0⟩

private example : lowerCode 0 closedTrue.code = ([(0, 1)], [2]) :=
  rfl

private example :
    (lower closedTrue).eval interpretation (pin Fin.elim0) 0 = true := by
  rw [eval_lower]
  change (Program.empty.gate (⟨.const true, Fin.elim0⟩ : Line Boolean.signature 0 0)).eval
    Boolean.interpretation Fin.elim0 (Fin.last 0) = true
  rw [Program.eval_gate_last]
  rfl

end

end Cslib.Circuits.Boolean.FixedPortNOR
