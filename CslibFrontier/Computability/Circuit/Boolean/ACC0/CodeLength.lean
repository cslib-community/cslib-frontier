/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Multiplicity
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.MapLines
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Short codes for `AC⁰[q]` circuits

The size of a circuit counts its gates, not the wires they read, and a gate of the extended
unbounded fan-in basis may read a wire any number of times, so the code of a small circuit
(`Cslib.Circuits.Circuit.encCode`) may be long. Under `Unbounded.extInterpretation (modGate q)`
with `0 < q`, a conjunction or disjunction may read each of its wires once, and a `MOD_q` gate may
read each of its wires as often as its multiplicity modulo `q`. Replacing every line accordingly
(after `Unbounded.multLine`) keeps the function, the size and the depth bound, and bounds every
fan-in by `q * (n + s)` (`Unbounded.modCircuit`). A circuit of bounded fan-in has
a code of length polynomial in its inputs, gates, outputs and fan-in
(`Unbounded.length_encCode_le_of_arity_le`), so every `AC⁰[q]` circuit has an equivalent one of the
same size and no larger depth whose code has polynomial length
(`Unbounded.exists_length_encCode_le`). Hardwiring a prefix into small circuits for a language, or
the encoding of a circuit into small circuits for circuit evaluation, then gives circuits of depth
one larger whose codes have length polynomial in the size bound, so polynomial for polynomial size
and quasi-polynomial for quasi-polynomial size (`Unbounded.exists_hardwirePrefix_code_le`,
`Unbounded.exists_computes_code_le`).

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.modCircuit`: the circuit whose gates read their wires as few
  times as `MOD_q` semantics allows.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.eval_modCircuit`,
  `Cslib.Circuits.Boolean.Unbounded.size_modCircuit`,
  `Cslib.Circuits.Boolean.Unbounded.depth_modCircuit_le`,
  `Cslib.Circuits.Boolean.Unbounded.arity_lines_modCircuit_le`: the function, the size and the depth
  bound are kept, and every fan-in is at most `q * (n + s)`.
* `Cslib.Circuits.Boolean.Unbounded.length_encCode_le_of_arity_le`,
  `Cslib.Circuits.Boolean.Unbounded.length_encCode_le_of_totalFanIn`,
  `Cslib.Circuits.Boolean.Unbounded.length_encExtCircuit_le_of_fanInAtMost`,
  `Cslib.Circuits.Boolean.Unbounded.length_encCircuit_le_of_fanInAtMost`: code and circuit encoding
  length bounds from bounded fan-in or total fan-in.
* `Cslib.Circuits.Boolean.Unbounded.exists_length_encCode_le`: every `AC⁰[q]` circuit has an
  equivalent one of the same size, no larger depth and polynomial code length.
* `Cslib.Circuits.Boolean.Unbounded.exists_hardwirePrefix_code_le_of_circuit`,
  `Cslib.Circuits.Boolean.Unbounded.exists_hardwirePrefix_code_le`: hardwiring a prefix into a
  single depth-`d` circuit (or a circuit family of size `s`) gives circuits of depth `d + 1` whose
  codes are polynomial in the prefix length, the number of inputs and the size.
* `Cslib.Circuits.Boolean.Unbounded.exists_computes_code_le`: the same for De Morgan circuits,
  from circuits for `circuitEvalLanguage`.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM

variable {n g m : ℕ}

/-! ### Reading wires modulo `q` -/

/-- The wires a symmetric gate reading `w i` with multiplicity `mult i` reads when each
multiplicity is taken modulo `q`. -/
private def modWires (q : ℕ) {N : ℕ} (mult : Fin N → ℕ) (w : Fin N → Wire n g) :
    List (Wire n g) :=
  (List.finRange N).flatMap fun i => List.replicate (mult i % q) (w i)

/-- A line of the basis with multiplicities as a line of the extended basis: an unbounded fan-in
gate is kept, and a symmetric gate reading `w i` with multiplicity `mult i` becomes an extra gate
reading `w i` as often as `mult i % q`. -/
private def modLine (q : ℕ) : Line multSignature n g → Line extSignature n g
  | ⟨.ac op, w⟩ => ⟨.ac op, w⟩
  | ⟨.gate _ mult, w⟩ => ⟨.gate (modWires q mult w).length, (modWires q mult w).get⟩

private theorem count_map_modWires (q : ℕ) {N : ℕ} (mult : Fin N → ℕ) (w : Fin N → Wire n g)
    (v : Wire n g → Bool) :
    ((modWires q mult w).map v).count true = ∑ i, mult i % q * (v (w i)).toNat := by
  rw [modWires, List.map_flatMap, List.count_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_replicate, List.count_replicate]
  cases v (w i) <;> simp

/-- Reading wires modulo `q` keeps the value of a line under `MOD_q` semantics. -/
private theorem eval_modLine (q : ℕ) (line : Line multSignature n g) (x : Fin n → Bool)
    (gates : Fin g → Bool) :
    (modLine q line).eval (extInterpretation (modGate q)) x gates =
      line.eval (multInterpretation fun _ c => decide (c % q ≠ 0)) x gates := by
  obtain ⟨op, w⟩ := line
  cases op with
  | ac op => rfl
  | gate N mult =>
    change modGate q _ (Wire.elim x gates ∘ (modWires q mult w).get) =
      decide (multWeight mult (Wire.elim x gates ∘ w) % q ≠ 0)
    have hofFn : List.ofFn (Wire.elim x gates ∘ (modWires q mult w).get) =
        (modWires q mult w).map (Wire.elim x gates) := by
      rw [← List.ofFn_getElem_eq_map]
      rfl
    have hmod : (∑ i, mult i % q * (Wire.elim x gates (w i)).toNat) % q =
        (∑ i, mult i * (Wire.elim x gates (w i)).toNat) % q := by
      rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      exact congrArg (· % q) (Finset.sum_congr rfl fun i _ => Nat.mod_mul_mod _ _ _)
    rw [modGate, ← List.count_ofFn, hofFn, count_map_modWires, hmod]
    rfl

/-- Reading wires modulo `q` makes no line deeper. -/
private theorem depth_modLine_le (q : ℕ) (line : Line multSignature n g) (depths : Wire n g → ℕ) :
    (modLine q line).depth depths ≤ line.depth depths := by
  obtain ⟨op, w⟩ := line
  cases op with
  | ac op => exact le_rfl
  | gate N mult =>
    set line : Line multSignature n g := ⟨.gate N mult, w⟩
    have hpos := line.depth_pos depths
    have hle : ∀ a, depths (w a) ≤ line.depth depths - 1 := fun a => by
      have : depths (w a) < line.depth depths := line.wireDepth_lt_depth depths a
      omega
    refine ((Line.depth_le_add_one_iff _ depths (d := line.depth depths - 1)).2 fun j => ?_).trans
      (by omega)
    have hj : (modWires q mult w).get j ∈ modWires q mult w := List.get_mem _ _
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hj
    change depths ((modWires q mult w).get j) ≤ _
    rw [List.eq_of_mem_replicate hi]
    exact hle i

/-- Reading wires modulo `q > 0` reads at most `q` times as many wires as the line did. -/
private theorem arity_modLine_le {q : ℕ} (hq : 0 < q) (line : Line multSignature n g) :
    extSignature.Arity (modLine q line).op ≤ q * multSignature.Arity line.op := by
  obtain ⟨op, w⟩ := line
  cases op with
  | ac op => exact Nat.le_mul_of_pos_left _ hq
  | gate N mult =>
    change (modWires q mult w).length ≤ q * N
    rw [modWires, List.length_flatMap]
    calc ((List.finRange N).map fun i => (List.replicate (mult i % q) (w i)).length).sum
        ≤ ((List.finRange N).map fun _ => q).sum :=
          List.sum_le_sum fun i _ => by
            rw [List.length_replicate]
            exact (Nat.mod_lt _ hq).le
      _ = q * N := by simp [Nat.mul_comm]

/-! ### The normalized circuit -/

/-- The circuit whose conjunctions and disjunctions read their distinct wires once and whose
extra gates read each distinct wire as often as its multiplicity modulo `q`. -/
def modCircuit (q : ℕ) (C : Circuit extSignature n m) : Circuit extSignature n m :=
  C.mapLines fun line => modLine q (multLine line)

/-- Normalizing fan-in keeps the size. -/
@[simp] theorem size_modCircuit (q : ℕ) (C : Circuit extSignature n m) :
    (modCircuit q C).size = C.size := by
  unfold modCircuit
  rfl

/-- **Normalizing fan-in keeps the function computed** under `MOD_q` semantics. -/
theorem eval_modCircuit (q : ℕ) (C : Circuit extSignature n m) :
    (modCircuit q C).eval (extInterpretation (modGate q)) =
      C.eval (extInterpretation (modGate q)) :=
  Circuit.eval_mapLines (fun line x gates => by
    rw [eval_modLine, eval_multLine (f := modGate q) (fun _ _ => rfl)]) C

/-- Normalizing fan-in makes no gate deeper. -/
theorem depth_modCircuit_le (q : ℕ) (C : Circuit extSignature n m) :
    (modCircuit q C).depth ≤ C.depth :=
  Circuit.depth_mapLines_le (fun line depths =>
    (depth_modLine_le q _ depths).trans (depth_multLine_le line depths)) C

/-- Every gate of `modCircuit q C`, for `0 < q`, reads at most `q * (n + C.size)` wires. -/
theorem arity_lines_modCircuit_le {q : ℕ} (hq : 0 < q) (C : Circuit extSignature n m)
    (k : Fin (modCircuit q C).size) :
    extSignature.Arity ((modCircuit q C).program.lines k).op ≤ q * (n + C.size) := by
  unfold modCircuit
  exact Program.arity_lines_mapLines_le (B := fun t => q * t) (fun _ _ h => Nat.mul_le_mul_left q h)
    (fun line => (arity_modLine_le hq _).trans (Nat.mul_le_mul_left q (arity_multLine_le line)))
    C.program k

/-- **The exact fan-in of a normalized `MOD` gate.** If the last gate of a circuit is the extra
gate reading the wires `w`, then in `modCircuit q` of the circuit it reads each distinct wire `a`
of `w` as many times as the multiplicity of `a` in `w` modulo `q`: its fan-in is the sum of those
residues. -/
theorem arity_lines_modCircuit_last (q : ℕ) {g : ℕ} (p : Program extSignature n g)
    (line : Line extSignature n g) (outs : Fin m → Wire n (g + 1)) {k : ℕ} {w : Fin k → Wire n g}
    (h : line = ⟨.gate k, w⟩) :
    extSignature.Arity ((modCircuit q ⟨p.gate line, outs⟩).program.lines
      (Fin.last g |>.cast (size_modCircuit q ⟨p.gate line, outs⟩).symm)).op =
      ((List.ofFn w).dedup.map fun a => (List.ofFn w).count a % q).sum := by
  subst h
  unfold modCircuit
  rw [Circuit.mapLines_program]
  change extSignature.Arity (((p.gate ⟨.gate k, w⟩).mapLines _).lines (Fin.last g)).op = _
  rw [Program.mapLines_gate, Program.lines_gate_last]
  change (modWires q _ _).length = _
  rw [modWires, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← Fin.sum_univ_def]
  exact Fin.sum_univ_fun_getElem (List.ofFn w).dedup fun a => (List.ofFn w).count a % q

/-! ### Code length -/

private theorem toNat_le_arity (op : ExtOp) : op.toNat ≤ 3 * extSignature.Arity op + 3 := by
  rcases op with (_ | k | k) | k <;> simp only [ExtOp.toNat, ExtOp.arity, Op.arity] <;> omega

/-- **The code of a circuit of bounded fan-in is short**: if every gate of `c` reads at most `F`
wires, its code has length at most `32 (F + 1) (n + s + 1) (s + m + 1)` for `s = c.size`. -/
theorem length_encCode_le_of_arity_le (c : Circuit extSignature n m) {F : ℕ}
    (hF : ∀ k, extSignature.Arity (c.program.lines k).op ≤ F) :
    (Circuit.encCode encExtOp c.code).length ≤
      32 * (F + 1) * (n + c.size + 1) * (c.size + m + 1) := by
  set L := n + c.size
  have hwire (w : Wire n c.size) : (encNat w.toNat).length ≤ L :=
    (length_encNat_le_self _).trans (Wire.toNat_lt w).le
  have hgate (k : Fin c.size) :
      (Circuit.encGate encExtOp (c.program.lines k).code).length ≤ 7 * ((F + 1) * (L + 1)) := by
    set line := c.program.lines k
    have hop : (encExtOp line.op).length ≤ 3 * F + 3 := by
      have h := toNat_le_arity line.op
      have hFk : extSignature.Arity line.op ≤ F := hF k
      enc_len [encExtOp, Function.Embedding.coeFn_mk]
    have hargs : (encList encNat line.code.2).length ≤ F * (2 * L + 1) := by
      have h := length_encList_encNat_wires_le line.wires fun j => hwire (line.wires j)
      exact h.trans (Nat.mul_le_mul_right _ (hF k))
    rw [Circuit.encGate, length_encProd, Line.code_fst]
    nlinarith
  have hgates := length_encList_le (Circuit.encGate encExtOp) c.code.1
    (b := 7 * ((F + 1) * (L + 1))) fun gate hg => by
      rw [Circuit.code, Program.code_eq_ofFn_lines] at hg
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      exact hgate j
  rw [Circuit.length_code_fst] at hgates
  have houtputs : (encList encNat c.code.2).length ≤ m * (2 * L + 1) := by
    simpa [Circuit.code] using
      length_encList_encNat_wires_le c.outputs fun j => hwire (c.outputs j)
  have hLP : 2 * L + 1 ≤ 2 * ((F + 1) * (L + 1)) := by nlinarith
  have hP : 1 ≤ (F + 1) * (L + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [Circuit.encCode, length_encProd,
    show 32 * (F + 1) * (L + 1) * (c.size + m + 1) =
      32 * ((F + 1) * (L + 1)) * (c.size + m + 1) by ring]
  generalize (F + 1) * (L + 1) = P at hgates hLP hP ⊢
  have h7 : c.size * (2 * (7 * P) + 1) ≤ 15 * (c.size * P) := by
    nlinarith [Nat.mul_le_mul_left c.size hP]
  have hm : m * (2 * L + 1) ≤ 2 * (m * P) := by nlinarith [Nat.mul_le_mul_left m hLP]
  nlinarith

/-- The code of a circuit over `extSignature` has length bounded in terms of its size, output
count, and total fan-in. -/
theorem length_encCode_le_of_totalFanIn (c : Circuit extSignature n m) :
    (Circuit.encCode encExtOp c.code).length ≤
      32 * (c.size + m + 1) * (c.totalFanIn + 1) * (n + c.size + 2) := by
  have h := length_encCode_le_of_arity_le c (Program.fanInAtMost_iff.1 c.fanInAtMost_totalFanIn)
  have hcomm : 32 * (c.totalFanIn + 1) * (n + c.size + 1) * (c.size + m + 1) =
      32 * (c.size + m + 1) * (c.totalFanIn + 1) * (n + c.size + 1) := by
    ac_rfl
  exact (h.trans_eq hcomm).trans (Nat.mul_le_mul_left _ (by omega))

/-- Canonical encoding length of a single-output `extSignature` circuit with bounded fan-in. -/
theorem length_encExtCircuit_le_of_fanInAtMost {K : ℕ} (c : Circuit extSignature n 1)
    (hfan : c.FanInAtMost K) :
    (encExtCircuit 1 ⟨n, c⟩).length ≤
      2 * n + 1 + 32 * (K + 1) * (n + c.size + 1) * (c.size + 2) := by
  have h := length_encCode_le_of_arity_le c (Program.fanInAtMost_iff.1 hfan)
  have h' : (Circuit.encCode encExtOp c.code).length ≤
      32 * (K + 1) * (n + c.size + 1) * (c.size + 2) := by
    simpa only [show c.size + 1 + 1 = c.size + 2 by omega] using h
  have hpair : (encExtCircuit 1 ⟨n, c⟩).length =
      2 * n + 1 + (Circuit.encCode encExtOp c.code).length := by
    rw [encExtCircuit, Circuit.encCircuit_apply]
    enc_len
  omega

/-- Canonical encoding length of a single-output `Unbounded.signature` circuit with bounded
fan-in. -/
theorem length_encCircuit_le_of_fanInAtMost {K : ℕ} (c : Circuit signature n 1)
    (hfan : c.FanInAtMost K) :
    (encCircuit 1 ⟨n, c⟩).length ≤
      2 * n + 1 + 32 * (K + 1) * (n + c.size + 1) * (c.size + 2) := by
  have hop (op : Op) : (encOp op).length ≤ (encExtOp (toExt op)).length := by
    change (encOp op).length ≤ (encExtOp (ExtOp.ac op)).length
    cases op <;> enc_len [encOp, encExtOp, Function.Embedding.coeFn_mk, Op.toNat, ExtOp.toNat]
  have hle_ext : (encCircuit 1 ⟨n, c⟩).length ≤ (encExtCircuit 1 ⟨n, c.mapOp toExt⟩).length := by
    simp only [encCircuit, encExtCircuit, Circuit.encCircuit_apply, Circuit.code_mapOp,
      Circuit.encCode, length_encProd, length_encList, List.map_map]
    have hsum := List.sum_le_sum (l := c.code.1) fun g _ =>
      show 2 * (2 * (encOp g.1).length + 1 + (g.2.map fun a => 2 * (encNat a).length + 1).sum) + 1 ≤
        2 * (2 * (encExtOp (toExt g.1)).length + 1 +
          (g.2.map fun a => 2 * (encNat a).length + 1).sum) + 1 by
      have := hop g.1
      omega
    exact Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsum) 1) _) _
  have hfan_ext : (c.mapOp toExt).FanInAtMost K := by
    change (c.program.mapOp toExt).FanInAtMost K
    rw [Program.fanInAtMost_iff]
    intro k
    rw [Program.lines_mapOp]
    exact Program.fanInAtMost_iff.1 hfan k
  exact hle_ext.trans (length_encExtCircuit_le_of_fanInAtMost (c.mapOp toExt) hfan_ext)

/-- **Every `AC⁰[q]` circuit has a short code**, for `0 < q`: an equivalent circuit of the same size
and no larger depth whose code has length at most `32 (q (n + s) + 1) (n + s + 1) (s + m + 1)` for
`s = C.size`. -/
theorem exists_length_encCode_le {q : ℕ} (hq : 0 < q) (C : Circuit extSignature n m) :
    ∃ C' : Circuit extSignature n m,
      C'.eval (extInterpretation (modGate q)) = C.eval (extInterpretation (modGate q)) ∧
      C'.size = C.size ∧ C'.depth ≤ C.depth ∧
      (Circuit.encCode encExtOp C'.code).length ≤
        32 * (q * (n + C.size) + 1) * (n + C.size + 1) * (C.size + m + 1) :=
  ⟨modCircuit q C, eval_modCircuit q C, size_modCircuit q C, depth_modCircuit_le q C,
    length_encCode_le_of_arity_le _ (arity_lines_modCircuit_le hq C)⟩

/-! ### Hardwired circuits with short codes -/

/-- **Hardwiring a prefix into a single `AC⁰[q]` circuit gives a short code**: given a circuit `C`
computing `L.slice (|p| + r)` over the extended basis with `MOD_q` gates (`0 < q`), hardwiring `p`
and normalizing fan-in gives a depth-`≤ C.depth + 1` circuit on `r` inputs computing `p ++ v ∈ L`
whose code has length at most `512 * (3 * q + 1) * (|p| + r + C.size + 1) ^ 3`. -/
theorem exists_hardwirePrefix_code_le_of_circuit {q : ℕ} (hq : 0 < q) {L : Language Bool}
    (p : List Bool) (r : ℕ) (C : Circuit extSignature (p.length + r) 1)
    (hC : C.Computes (extInterpretation (modGate q)) (single (L.slice (p.length + r)))) :
    ∃ W : Circuit extSignature r 1,
      (∀ v : BitString r,
        W.eval (extInterpretation (modGate q)) v 0 = true ↔ p ++ List.ofFn v ∈ L) ∧
      W.depth ≤ C.depth + 1 ∧
      (Circuit.encCode encExtOp W.code).length ≤
        512 * (3 * q + 1) * (p.length + r + C.size + 1) ^ 3 := by
  obtain ⟨W, hWe, -, hWd, hWc⟩ := exists_length_encCode_le hq (hardwirePrefix toExt p C)
  refine ⟨W, fun v => ?_, hWd.trans (depth_hardwirePrefix_le _ _ _), ?_⟩
  · classical
    rw [hWe, eval_hardwirePrefix,
      congrFun (hC (BitString.ofList (p.length + r) (p ++ List.ofFn v))) 0]
    simp only [single, Language.slice]
    rw [BitString.ofFn_ofList (by simp), decide_eq_true_eq]
  · have hS : (hardwirePrefix toExt p C).size = C.size + 2 := size_hardwirePrefix toExt p C
    set S := (hardwirePrefix toExt p C).size
    set u := p.length + r + C.size + 1 with hu
    have hqu : q * (r + S) ≤ q * (2 * u) := Nat.mul_le_mul_left _ (by omega)
    have h1 : q * (r + S) + 1 ≤ (3 * q + 1) * u := by nlinarith
    calc (Circuit.encCode encExtOp W.code).length
        ≤ 32 * (q * (r + S) + 1) * (r + S + 1) * (S + 1 + 1) := hWc
      _ ≤ 32 * ((3 * q + 1) * u) * (4 * u) * (4 * u) := by
          gcongr <;> omega
      _ = 512 * (3 * q + 1) * u ^ 3 := by ring

/-- **Hardwiring a prefix into small circuits gives short codes.** Suppose a language `L` has
circuits of depth at most `d` and size at most `s N` at length `N` over the extended basis with
`MOD_q` gates, `0 < q`. Then there is `c` such that, for every prefix `p` and every number `r` of
live inputs, some circuit `W` of depth at most `d + 1` on `r` inputs has the value `p ++ v ∈ L` at
every input `v` and a code of length at most `c * (|p| + r + s (|p| + r) + 1) ^ 3`: hardwire `p`
into the circuit at length `|p| + r` and normalize its fan-in (`exists_length_encCode_le`). The
bound is polynomial in `s`, so polynomially bounded `s` gives codes of polynomial length and
quasi-polynomially bounded `s` codes of quasi-polynomial length. -/
theorem exists_hardwirePrefix_code_le {q d : ℕ} (hq : 0 < q) {L : Language Bool} {s : ℕ → ℕ}
    (hL : ∀ N, ∃ C : Circuit extSignature N 1,
      C.Computes (extInterpretation (modGate q)) (single (L.slice N)) ∧
      C.depth ≤ d ∧ C.size ≤ s N) :
    ∃ c : ℕ, ∀ (p : List Bool) (r : ℕ), ∃ W : Circuit extSignature r 1,
      (∀ v : BitString r,
        W.eval (extInterpretation (modGate q)) v 0 = true ↔ p ++ List.ofFn v ∈ L) ∧
      W.depth ≤ d + 1 ∧
      (Circuit.encCode encExtOp W.code).length ≤ c * (p.length + r + s (p.length + r) + 1) ^ 3 := by
  refine ⟨512 * (3 * q + 1), fun p r => ?_⟩
  obtain ⟨C, hC, hCd, hCs⟩ := hL (p.length + r)
  obtain ⟨W, hWe, hWd, hWc⟩ := exists_hardwirePrefix_code_le_of_circuit hq p r C hC
  refine ⟨W, hWe, hWd.trans (Nat.add_le_add_right hCd 1), hWc.trans ?_⟩
  gcongr

/-- **Short codes for hardwired circuit evaluation.** Suppose `circuitEvalLanguage` has circuits of
depth at most `d` and size at most `s N` at length `N` over the extended basis with `MOD_q` gates,
`0 < q`, with `s` monotone (as `P ⊆ ACC⁰` gives, for a polynomially bounded `s`). Then there is `c`
such that every De Morgan circuit `C` on `r` inputs is computed by a circuit of depth at most
`d + 1` over that basis whose code has length at most `c * (M + s M) ^ 3`, where
`M = 249 * (r + |C| + 1) ^ 2`: hardwire `evalPrefix C`
(`exists_hardwirePrefix_code_le`, `length_evalPrefix_le`). -/
theorem exists_computes_code_le {q d : ℕ} (hq : 0 < q) {s : ℕ → ℕ} (hs : Monotone s)
    (hEval : ∀ N, ∃ C : Circuit extSignature N 1,
      C.Computes (extInterpretation (modGate q)) (single (circuitEvalLanguage.slice N)) ∧
      C.depth ≤ d ∧ C.size ≤ s N) :
    ∃ c : ℕ, ∀ {r : ℕ} (C : Circuit Boolean.signature r 1), ∃ W : Circuit extSignature r 1,
      W.Computes (extInterpretation (modGate q)) (C.eval Boolean.interpretation) ∧ W.depth ≤ d + 1 ∧
      (Circuit.encCode encExtOp W.code).length ≤
        c * (249 * (r + C.size + 1) ^ 2 + s (249 * (r + C.size + 1) ^ 2)) ^ 3 := by
  obtain ⟨c, h⟩ := exists_hardwirePrefix_code_le hq hEval
  refine ⟨c, fun {r} C => ?_⟩
  obtain ⟨W, hWe, hWd, hWc⟩ := h (evalPrefix C) r
  refine ⟨W, fun v => ?_, hWd, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, Bool.eq_iff_iff, hWe, mem_circuitEvalLanguage_evalPrefix]
  · have hlog := Nat.log_le_self 2 (r + C.size + 1)
    have hlen := length_evalPrefix_le C
    have hpre : (evalPrefix C).length + r + 1 ≤ 249 * (r + C.size + 1) ^ 2 := by
      set t := r + C.size + 1 with ht
      have hC : C.size + 1 ≤ t := by omega
      have h1 : 124 * (C.size + 1) * (Nat.log 2 t + 1) ≤ 124 * t * (t + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) (by omega)
      have ht1 : t ≤ t ^ 2 := by nlinarith
      nlinarith
    have hsM := hs (show (evalPrefix C).length + r ≤ 249 * (r + C.size + 1) ^ 2 by omega)
    refine hWc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 3))
    omega

end Cslib.Circuits.Boolean.Unbounded
