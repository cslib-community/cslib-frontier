/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Signature-parametric polynomial-time circuit depth

Computes the depth of any multi-output circuit `c : Σ n, Circuit σ n m` in unary (`encUnary`)
from `Circuit.encCircuit encOp m c` in polynomial time for *any* circuit signature `σ` and
operation encoding `encOp : σ.Op ↪ List Bool`, with no finiteness or fan-in restriction on `σ`.

Unlike `Cslib.Circuits.Boolean.wireDepthsCode`
(`CslibFrontier/Computability/Circuit/Boolean/DepthTime.lean`), which specializes
`evalCode (depthInterpretation 1)` to fixed-arity `Boolean.signature` gates and ignores surplus
wires on malformed codes, `rawDepthTable` folds `max` over each gate's listed input wires without
inspecting `g.1` or assuming `σ.Arity` is fixed or polynomial-time computable from `encOp`. On
every well-formed circuit (`Program.IsCodeFrom`), `rawDepthTable` agrees with
`evalCode (depthInterpretation 1)` and `rawDepthCode` computes `Circuit.depth`.

## Main definitions

* `Cslib.Circuits.Circuit.rawDepthTable`: signature-parametric wire-depth table on raw gate lists.
* `Cslib.Circuits.Circuit.rawDepthCode`: maximum wire depth over designated output indices.

## Main results

* `Cslib.Circuits.Circuit.length_rawDepthTable`,
  `Cslib.Circuits.Circuit.le_of_mem_rawDepthTable`,
  `Cslib.Circuits.Circuit.getD_rawDepthTable_input`,
  `Cslib.Circuits.Circuit.one_le_getD_rawDepthTable_gate`,
  `Cslib.Circuits.Circuit.getD_rawDepthTable_wire_lt`,
  `Cslib.Circuits.Circuit.rawDepthCode_code_eq_depth`: wire-depth table invariants and
  multi-output depth characterization.
* `Cslib.Circuits.Circuit.computableInPolyTime_rawDepthTable`: polynomial-time computation of
  `rawDepthTable` over an arbitrary signature `(σ, encOp)`.
* `Cslib.Circuits.Circuit.computableInPolyTime_rawDepthCode`: polynomial-time computation of
  `rawDepthCode` over an arbitrary signature `(σ, encOp)`.
* `Cslib.Circuits.Circuit.computableInPolyTime_circuitDepth`: polynomial-time circuit depth
  computation over an arbitrary signature `(σ, encOp)` and output arity `m`.
-/

public section

namespace Cslib.Circuits.Circuit

open Turing.MultiTapeTM ComputableInPolyTime

/-- Signature-parametric wire-depth table on raw gate lists: inputs start at depth `0`, and each
gate receives `1` plus the maximum depth of its listed input wires. -/
@[expose] def rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) : List ℕ :=
  gates.foldl (fun table g =>
    table ++ [g.2.foldl (fun acc w => max acc (table.getD w 0)) 0 + 1])
    (List.replicate n 0)

/-- Maximum wire depth over the designated output list `code.2`, with `0` for no outputs. -/
@[expose] def rawDepthCode {σ : Signature} (n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) : ℕ :=
  code.2.foldl (fun acc w => max acc ((rawDepthTable n code.1).getD w 0)) 0

/-- The wire-depth table has length `n + gates.length`. -/
theorem length_rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) :
    (rawDepthTable n gates).length = n + gates.length := by
  unfold rawDepthTable
  suffices ∀ init : List ℕ,
      (gates.foldl (fun table g =>
        table ++ [g.2.foldl (fun acc w => max acc (table.getD w 0)) 0 + 1]) init).length =
        init.length + gates.length by
    simpa only [List.length_replicate] using this (List.replicate n 0)
  induction gates with
  | nil => intro init; simp only [List.foldl_nil, List.length_nil, add_zero]
  | cons g rest ih =>
    intro init
    rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

/-- Every entry of `rawDepthTable n gates` is bounded by `gates.length`. -/
theorem le_of_mem_rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) :
    ∀ v ∈ rawDepthTable n gates, v ≤ gates.length := by
  unfold rawDepthTable
  suffices ∀ (init : List ℕ) (b : ℕ), (∀ v ∈ init, v ≤ b) →
      ∀ v ∈ gates.foldl (fun table g =>
        table ++ [g.2.foldl (fun acc w => max acc (table.getD w 0)) 0 + 1]) init,
        v ≤ b + gates.length by
    simpa only [zero_add] using this (List.replicate n 0) 0 fun v hv => by
      rw [List.eq_of_mem_replicate hv]
  induction gates with
  | nil =>
    intro init b hb v hv
    simpa only [List.foldl_nil, List.length_nil, add_zero] using hb v hv
  | cons g rest ih =>
    intro init b hb
    have hfold : ∀ (ws : List ℕ) (acc : ℕ), acc ≤ b →
        ws.foldl (fun a w => max a (init.getD w 0)) acc ≤ b := by
      intro ws
      induction ws with
      | nil => intro acc hacc; exact hacc
      | cons w ws ihw =>
        intro acc hacc
        refine ihw _ (max_le hacc ?_)
        rw [List.getD_eq_getElem?_getD]
        cases h : init[w]? with
        | none => exact Nat.zero_le b
        | some u => exact hb u (List.mem_of_getElem? h)
    refine fun v hv => (ih _ (b + 1) (fun u hu => ?_) v hv).trans_eq
      (by rw [List.length_cons]; omega)
    rcases List.mem_append.mp hu with hu | hu
    · exact (hb u hu).trans (Nat.le_succ b)
    · rw [List.mem_singleton.mp hu]
      exact Nat.succ_le_succ (hfold g.2 0 (Nat.zero_le b))

private theorem getD_rawDepthTable_le {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ))
    (w : ℕ) : (rawDepthTable n gates).getD w 0 ≤ gates.length := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (rawDepthTable n gates)[w]? with
  | none => exact Nat.zero_le _
  | some v => exact le_of_mem_rawDepthTable n gates v (List.mem_of_getElem? h)

private theorem fin_foldl_congr {β : Type} {m n : ℕ} (h : m = n) (f : β → ℕ → β) (init : β) :
    Fin.foldl m (fun a i => f a i.val) init = Fin.foldl n (fun a i => f a i.val) init := by
  subst h; rfl

private theorem fin_foldl_getD_eq_list_foldl {β : Type} (f : β → ℕ → β) :
    ∀ (ws : List ℕ) (init : β),
      Fin.foldl ws.length (fun acc k => f acc (ws.getD k.val 0)) init = ws.foldl f init
  | [], init => rfl
  | w :: ws, init => by
    change Fin.foldl (ws.length + 1) (fun acc k => f acc ((w :: ws).getD k.val 0)) init =
      ws.foldl f (f init w)
    rw [Fin.foldl_succ]
    exact fin_foldl_getD_eq_list_foldl f ws (f init w)

private theorem rawDepthTable_eq_evalCode {σ : Signature} (n : ℕ) :
    ∀ (gates : List (σ.Op × List ℕ)) (k : ℕ) (init : List ℕ),
      init.length = n + k → Program.IsCodeFrom σ n k gates →
      gates.foldl (fun table g =>
        table ++ [g.2.foldl (fun acc w => max acc (table.getD w 0)) 0 + 1]) init =
        evalCode (depthInterpretation (σ := σ) 1) 0 init gates
  | [], _, _, _, _ => rfl
  | g :: rest, k, init, hlen, ⟨⟨har, _⟩, hrest⟩ => by
    have hval : g.2.foldl (fun acc w => max acc (init.getD w 0)) 0 + 1 =
        depthInterpretation (σ := σ) 1 g.1
          (fun a => g.2[a.val]?.elim 0 fun x => init.getD x 0) := by
      simp only [depthInterpretation, Pi.one_apply]
      congr 1
      rw [fin_foldl_congr har.symm (fun acc i => max acc (g.2[i]?.elim 0 fun x => init.getD x 0)) 0,
        ← fin_foldl_getD_eq_list_foldl (fun acc w => max acc (init.getD w 0)) g.2 0]
      congr 1
      funext acc a
      rw [List.getElem?_eq_getElem a.isLt, Option.elim_some]
      have hgd : g.2.getD a.val 0 = g.2[a.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.isLt, Option.getD_some]
      rw [← hgd, List.getD_eq_getElem?_getD]
    rw [List.foldl_cons, evalCode, List.foldl_cons, ← evalCode]
    dsimp only [evalCodeStep]
    rw [hval]
    exact rawDepthTable_eq_evalCode n rest (k + 1)
      (init ++ [depthInterpretation (σ := σ) 1 g.1
        fun a => g.2[a.val]?.elim 0 fun x => init.getD x 0])
      (by rw [List.length_append, List.length_singleton, hlen]; omega) hrest

/-- Every input wire `u < n` has depth `0` in `rawDepthTable n c.code.1`. -/
theorem getD_rawDepthTable_input {σ : Signature} {n m : ℕ} (c : Circuit σ n m) {u : ℕ}
    (hu : u < n) : (rawDepthTable n c.code.1).getD u 0 = 0 := by
  rw [rawDepthTable,
    rawDepthTable_eq_evalCode n c.code.1 0 (List.replicate n 0)
      (by rw [List.length_replicate, add_zero]) c.isCodeFrom_code,
    getD_evalCode_of_lt _ _ _ _ (by rw [List.length_replicate]; exact hu)]
  simp [List.getD_eq_getElem?_getD, hu]

/-- Every gate wire `n + g` (`g < c.code.1.length`) has depth at least `1` in
`rawDepthTable n c.code.1`. -/
theorem one_le_getD_rawDepthTable_gate {σ : Signature} {n m : ℕ} (c : Circuit σ n m) {g : ℕ}
    (hg : g < c.code.1.length) : 1 ≤ (rawDepthTable n c.code.1).getD (n + g) 0 := by
  rw [rawDepthTable,
    rawDepthTable_eq_evalCode n c.code.1 0 (List.replicate n 0)
      (by rw [List.length_replicate, add_zero]) c.isCodeFrom_code]
  exact cost_le_getD_evalCode_depth (1 : σ.Op → ℕ) c.isCodeFrom_code (List.getElem?_eq_getElem hg)

/-- Every wire `u` feeding gate `g` has depth strictly smaller than gate `n + g` in
`rawDepthTable n c.code.1`. -/
theorem getD_rawDepthTable_wire_lt {σ : Signature} {n m : ℕ} (c : Circuit σ n m) {g : ℕ}
    (hg : g < c.code.1.length) {u : ℕ} (hu : u ∈ c.code.1[g].2) :
    (rawDepthTable n c.code.1).getD u 0 + 1 ≤ (rawDepthTable n c.code.1).getD (n + g) 0 := by
  rw [rawDepthTable,
    rawDepthTable_eq_evalCode n c.code.1 0 (List.replicate n 0)
      (by rw [List.length_replicate, add_zero]) c.isCodeFrom_code]
  exact getD_evalCode_depth_le (1 : σ.Op → ℕ) c.isCodeFrom_code (List.getElem?_eq_getElem hg) hu

/-- Taking the maximum over the designated output wires of `rawDepthTable n c.code.1` computes
`c.depth` for any output arity `m`. -/
theorem rawDepthCode_code_eq_depth {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    rawDepthCode n c.code = c.depth := by
  have hout (j : Fin m) :
      (rawDepthTable n c.program.code).getD (c.outputs j).toNat 0 =
        c.program.wireDepths (c.outputs j) := by
    change (rawDepthTable n c.code.1).getD (c.outputs j).toNat 0 = _
    rw [rawDepthTable,
      rawDepthTable_eq_evalCode n c.code.1 0 (List.replicate n 0)
        (by rw [List.length_replicate, add_zero]) c.isCodeFrom_code,
      c.getD_evalCode_depthInterpretation 1 j, Program.wireDepthsWith_one]
  simp only [rawDepthCode, Circuit.code, ← List.foldl_map, List.map_ofFn, Function.comp_def, hout]
  rw [Circuit.depth, Fin.foldl_eq_finRange_foldl]
  rw [show List.ofFn (fun i => c.program.wireDepths (c.outputs i)) =
      (List.finRange m).map c.outputDepths from by
        simp [List.finRange, Circuit.outputDepths, Function.comp_def]]
  simp only [List.foldl_map]

private theorem computableInPolyTime_rawDepthStep {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime
      (fun p : List ℕ × (σ.Op × List ℕ) =>
        p.1 ++ [p.2.2.foldl (fun acc w => max acc (p.1.getD w 0)) 0 + 1])
      (encProd (encList encUnary) (Circuit.encGate encOp)) (encList encUnary) := by
  let encG := Circuit.encGate encOp
  let encStep := encProd (encList encUnary) encG
  have hbound : PolyBounded (fun p : List ℕ × (σ.Op × List ℕ) => (encStep p).length)
      (fun p => (encList encUnary p.1).length) :=
    PolyBounded.of_forall_le 1 1 fun p => by
      simp only [one_mul, pow_one]
      enc_len [encStep]
  have _ := listGetD_binary (encA := encUnary) 0
    (fst (encProd (encList encUnary) encUnary) encNat).fst' (snd _ _)
  have hmax : ComputableInPolyTime
      (fun p : List ℕ × (σ.Op × List ℕ) => p.2.2.foldl (fun acc w => max acc (p.1.getD w 0)) 0)
      encStep encUnary :=
    foldlWith_of_bounded_growth (encA := encNat) (encB := encUnary)
      (step := fun (table : List ℕ) (acc w : ℕ) => max acc (table.getD w 0))
      (by polytime) (by polytime) (by polytime) (by polytime) hbound
      (fun p acc w _ => by
        simp only [encUnary_apply, List.length_replicate]
        refine max_le (Nat.le_add_right _ _) (le_trans ?_ (Nat.le_add_left _ _))
        rw [List.getD_eq_getElem?_getD]
        cases h : p.1[w]? with
        | none => exact Nat.zero_le _
        | some u =>
          dsimp only [Option.getD]
          rw [length_encList]
          have hle : 2 * u + 1 ≤ (p.1.map fun x => 2 * (encUnary x).length + 1).sum := by
            refine List.single_le_sum (fun _ _ => Nat.zero_le _) (2 * u + 1) ?_
            simpa only [encUnary_apply, List.length_replicate] using
              List.mem_map_of_mem (f := fun x => 2 * (encUnary x).length + 1)
                (List.mem_of_getElem? h)
          omega)
  polytime

/-- **Signature-parametric polynomial-time wire-depth table:** for any signature `σ` and operation
encoding `encOp : σ.Op ↪ List Bool`, computing `rawDepthTable n gates` from `(n, gates)` runs in
polynomial time (producing `encList encUnary`). -/
theorem computableInPolyTime_rawDepthTable {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => rawDepthTable p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate encOp))) (encList encUnary) := by
  let encG := Circuit.encGate encOp
  have hcount : ComputableInPolyTime
      (fun p : ℕ × List (σ.Op × List ℕ) => p.2.length)
      (encProd encUnary (encList encG)) encUnary := by polytime
  have _ : ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => p.1)
      (encProd encUnary (encList encG)) encUnary := by polytime
  refine foldl' (by polytime) (by polytime) (computableInPolyTime_rawDepthStep encOp)
    (B := fun p => (p.1 + p.2.length) * (2 * p.2.length + 1)) (by growth_poly)
    fun p i hi => ?_
  change (encList encUnary (rawDepthTable p.1 (p.2.take i))).length ≤ _
  refine (length_encList_le encUnary _ (b := p.2.length) fun v hv => ?_).trans ?_
  · simpa only [encUnary_apply, List.length_replicate] using
      (le_of_mem_rawDepthTable _ _ v hv).trans ((List.length_take_le _ _).trans hi)
  · rw [length_rawDepthTable]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left ((List.length_take_le _ _).trans hi) _)

/-- **Signature-parametric polynomial-time code depth:** for any signature `σ` and operation
encoding `encOp : σ.Op ↪ List Bool`, computing `rawDepthCode n code` runs in polynomial time. -/
theorem computableInPolyTime_rawDepthCode {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × (List (σ.Op × List ℕ) × List ℕ) => rawDepthCode p.1 p.2)
      (encProd encUnary (Circuit.encCode encOp)) encUnary := by
  have _ : ComputableInPolyTime
      (fun p : ℕ × (List (σ.Op × List ℕ) × List ℕ) => p.2.1.length)
      (encProd encUnary (Circuit.encCode encOp)) encUnary := by polytime
  have _ := computableInPolyTime_rawDepthTable encOp
  have _ := listGetD_binary (encA := encUnary) 0
    (fst (encProd (encList encUnary) encUnary) encNat).fst' (snd _ _)
  exact foldlWith_of_bounded_growth (encA := encNat) (encB := encUnary) (encP := encList encUnary)
    (par := fun p : ℕ × (List (σ.Op × List ℕ) × List ℕ) => rawDepthTable p.1 p.2.1)
    (step := fun table depth i => max depth (table.getD i 0))
    (growth := fun p => p.2.1.length)
    (by polytime) (by polytime) (by polytime) (by polytime) (by growth_poly)
    fun p acc w _ => by
      have h := getD_rawDepthTable_le p.1 p.2.1 w
      enc_len

/-- **Signature-parametric polynomial-time circuit depth:** for any signature `σ`, operation
encoding `encOp : σ.Op ↪ List Bool`, and output arity `m`, computing `c.2.depth` from
`Circuit.encCircuit encOp m c` runs in polynomial time (producing `encUnary`), with no finiteness
or fan-in assumption on `σ`. -/
theorem computableInPolyTime_circuitDepth {σ : Signature} (encOp : σ.Op ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n m => c.2.depth)
      (Circuit.encCircuit encOp m) encUnary := by
  have _ := Circuit.computableInPolyTime_arity_code (σ := σ) encOp m
  have _ := computableInPolyTime_rawDepthCode encOp
  exact (by polytime : ComputableInPolyTime
      (fun c : Σ n, Circuit σ n m => rawDepthCode c.1 c.2.code)
      (Circuit.encCircuit encOp m) encUnary).of_enc_eq fun c =>
    congrArg encUnary (rawDepthCode_code_eq_depth c.2).symm

end Cslib.Circuits.Circuit
