/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter
public import CslibFrontier.Computability.Circuit.Monotone.DualRail
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Encoding.Layer
import Mathlib.Data.List.GetD

/-!
# Fischer's negation-limited circuit compilation and Hamming-weight band compilation

This module lifts the canonical windowed truncated inverter
(`Cslib.Circuits.Boolean.MarkovFischer.windowedInverter` / `windowedInverterBundle`) to general
De Morgan circuits over `Cslib.Circuits.Boolean.signature` by reusing the existing canonical
dual-rail translation `Cslib.Circuits.Monotone.dualRail` and monotone embedding
`Cslib.Circuits.Monotone.toDeMorgan` [Goldschlager1977].

Every result works directly on `Cslib.Circuits.Circuit Boolean.signature` (the full De Morgan
basis `{false, true, ∧, ∨, ¬}`, with constants included and counted in `size` while excluded from
`binaryCost` and `notCost`).

The dual-rail compilation scheme follows [Fischer1975] (whose original quadratic-size inverter
yielded size `2 * c.size + O(n² log² n)`); instantiating it with this formalization's monotone
Batcher-network inverter (`WindowedInverter.lean`, [Batcher1968]) yields exact `Nat.clog 2 (n + 1)`
negation gates [Markov1958], `2 * c.size + O(n log² n)` size, and `c.depth + O(log² n)` depth
(matching Tanaka–Nishino, STOC 1994; the journal version [BealsNishinoTanaka1998] further achieves
`2 * c.size + O(n log n)` size and `c.depth + O(log n)` depth via AKS sorting networks).

## Main definitions

* `Cslib.Circuits.Boolean.MarkovFischer.fischerCompile`: compiles any `n`-input `m`-output
  canonical De Morgan circuit into an equivalent circuit with exactly `Nat.clog 2 (n + 1)`
  negation gates [Markov1958], combining [Fischer1975]'s dual-rail compilation scheme with this
  formalization's Batcher-network inverter.
* `Cslib.Circuits.Boolean.MarkovFischer.bandLowerExt`,
  `Cslib.Circuits.Boolean.MarkovFischer.bandUpperExt`,
  `Cslib.Circuits.Boolean.MarkovFischer.bandEval`,
  `Cslib.Circuits.Boolean.MarkovFischer.compileBand`: compiles a single-output De Morgan circuit
  on a Hamming-weight band `[t₁, t₂)` with arbitrary constant boundary polarities `(cLo, cHi)`
  using a single extended `windowedInverterBundle` and two binary combiner gates.

## Main results

* `Cslib.Circuits.Boolean.MarkovFischer.depth_dualRail_le`: `Monotone.dualRail` preserves circuit
  depth (`(Monotone.dualRail c).depth ≤ c.depth`).
* `Cslib.Circuits.Boolean.MarkovFischer.fischerCompile_spec`: exact `notCost = Nat.clog 2 (n + 1)`
  [Markov1958] via [Fischer1975]'s dual-rail scheme (originally `2 * c.size + O(n² log² n)` size),
  with `2 * c.size + O(n log² n)` size/binary cost and `c.depth + O(log² n)` depth from this
  formalization's Batcher-network inverter [Batcher1968] (matching Tanaka–Nishino STOC 1994; cf.
  [BealsNishinoTanaka1998] for `O(n log n)` / `O(log n)` via AKS), and semantic equivalence for
  every `n m : ℕ` (including `n = 0`).
* `Cslib.Circuits.Boolean.MarkovFischer.compileBand_spec`: exact extended-window `notCost`,
  size/binary-cost/depth bounds, and correctness across all four boundary polarities `(cLo, cHi)`.
* `Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_maskedBandInverter`: Markov pigeonhole
  sharpness for an `n`-output inverter forced to `false` on weight `t₂`.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [L. M. Goldschlager, *The monotone and planar circuit value problems are log space complete
  for P*][Goldschlager1977]
* [A. A. Markov, *On the inversion complexity of a system of functions*][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.MarkovFischer

open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean

/-! ### Depth and cost helpers for `Monotone.dualRail` -/

private def railDepths (ds : List ℕ) : List ℕ :=
  0 :: ds.flatMap fun d => [d, d]

private theorem length_railDepths (ds : List ℕ) :
    (railDepths ds).length = 2 * ds.length + 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [railDepths, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons] at ih ⊢
    omega

private theorem railDepths_append (ds : List ℕ) (v : ℕ) :
    railDepths (ds ++ [v]) = railDepths ds ++ [v, v] := by
  simp [railDepths]

private theorem railDepths_replicate_zero (n : ℕ) :
    railDepths (List.replicate n 0) = List.replicate (2 * n + 1) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
    simp only [railDepths, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [show List.replicate (2 * n + 1 + 2) 0 = 0 :: 0 :: List.replicate (2 * n + 1) 0 by
      simp [List.replicate_succ, show 2 * n + 1 + 2 = (2 * n + 1 + 1) + 1 by rfl]]
    rw [← ih]

private theorem getD_flatMap_dup (ds : List ℕ) {w : ℕ} (hw : w < ds.length) :
    (ds.flatMap fun d => [d, d]).getD (2 * w) 0 = ds.getD w 0 ∧
      (ds.flatMap fun d => [d, d]).getD (2 * w + 1) 0 = ds.getD w 0 := by
  induction ds generalizing w with
  | nil => simp at hw
  | cons d ds ih =>
    rcases w with _ | w
    · simp
    · have hmul : 2 * (w + 1) = 2 * w + 1 + 1 := by omega
      rw [List.flatMap_cons, hmul]
      simpa [List.getD_cons_succ] using ih (by simpa using hw)

private theorem getD_railDepths (ds : List ℕ) (b : Bool) {w : ℕ} (hw : w < ds.length) :
    (railDepths ds).getD (Monotone.railWire b w) 0 = ds.getD w 0 := by
  cases b
  · exact (getD_flatMap_dup ds hw).2
  · exact (getD_flatMap_dup ds hw).1

private theorem evalCode_pair_depth {σ : Signature} (I : Interpretation σ ℕ)
    (vs : List ℕ) (g₁ g₂ : σ.Op × List ℕ) (h₂ : ∀ i ∈ g₂.2, i < vs.length) :
    evalCode I 0 vs [g₁, g₂] = vs ++
      [I g₁.1 fun a => g₁.2[a.val]?.elim 0 (vs.getD · 0),
       I g₂.1 fun a => g₂.2[a.val]?.elim 0 (vs.getD · 0)] := by
  rw [show [g₁, g₂] = [g₁] ++ [g₂] from rfl, evalCode_append_singleton,
    show [g₁] = [] ++ [g₁] from rfl, evalCode_append_singleton, evalCode_nil]
  have hv : (fun a : Fin (σ.Arity g₂.1) => g₂.2[a.val]?.elim 0
      ((vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim 0 (vs.getD · 0)]).getD · 0)) =
      fun a => g₂.2[a.val]?.elim 0 (vs.getD · 0) := by
    funext a
    rcases ha : g₂.2[a.val]? with _ | i
    · rfl
    · simp only [Option.elim]
      rw [List.getD_append _ _ _ _ (h₂ i (List.mem_of_getElem? ha))]
  rw [hv]
  simp

private theorem evalCode_depth_dualCode (ds : List ℕ) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature ds.length 0 gates) :
    evalCode (depthInterpretation (σ := Monotone.signature) fun _ => 1) 0
      (railDepths ds) (Monotone.dualCode gates) =
    railDepths (evalCode (depthInterpretation (σ := Boolean.signature) fun _ => 1) 0 ds gates) := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at h
    obtain ⟨hgates, ⟨⟨hlen, hlt⟩, -⟩⟩ := h
    rw [Monotone.dualCode_append, evalCode_append, ih hgates, evalCode_append_singleton,
      show Monotone.dualCode [g] = Monotone.dualGates g by simp [Monotone.dualCode]]
    set vs := evalCode (depthInterpretation (σ := Boolean.signature) fun _ => 1) 0 ds gates
    have hlv : vs.length = ds.length + gates.length := length_evalCode _ _ _ _
    have hlr : (railDepths vs).length = 2 * vs.length + 1 := length_railDepths vs
    have hmem {i : ℕ} (hi : i ∈ g.2) : i < vs.length := by
      have := hlt i hi; omega
    rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hmem
    · obtain rfl : args = [] := List.length_eq_zero_iff.1 hlen
      rw [railDepths_append]
      simp only [Monotone.dualGates]
      rw [evalCode_pair_depth _ _ _ _ (by simp)]
      simp [depthInterpretation]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      have ha : a < vs.length := hmem (List.mem_singleton_self a)
      have hTa := getD_railDepths vs true ha
      have hFa := getD_railDepths vs false ha
      simp only [List.getD_eq_getElem?_getD] at hTa hFa
      rw [railDepths_append]
      simp only [Monotone.dualGates, List.getD_cons_zero]
      rw [evalCode_pair_depth _ _ _ _ (by simp [Monotone.railWire]; omega)]
      simp [depthInterpretation, Fin.foldl_succ, hTa, hFa]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      have ha : a < vs.length := hmem (by simp)
      have hb : b < vs.length := hmem (by simp)
      have hTa := getD_railDepths vs true ha
      have hFa := getD_railDepths vs false ha
      have hTb := getD_railDepths vs true hb
      have hFb := getD_railDepths vs false hb
      simp only [List.getD_eq_getElem?_getD] at hTa hFa hTb hFb
      rw [railDepths_append]
      simp only [Monotone.dualGates, List.getD_cons_zero, List.getD_cons_succ]
      rw [evalCode_pair_depth _ _ _ _ (by simp [Monotone.railWire]; omega)]
      simp [depthInterpretation, Fin.foldl_succ, hTa, hFa, hTb, hFb]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      have ha : a < vs.length := hmem (by simp)
      have hb : b < vs.length := hmem (by simp)
      have hTa := getD_railDepths vs true ha
      have hFa := getD_railDepths vs false ha
      have hTb := getD_railDepths vs true hb
      have hFb := getD_railDepths vs false hb
      simp only [List.getD_eq_getElem?_getD] at hTa hFa hTb hFb
      rw [railDepths_append]
      simp only [Monotone.dualGates, List.getD_cons_zero, List.getD_cons_succ]
      rw [evalCode_pair_depth _ _ _ _ (by simp [Monotone.railWire]; omega)]
      simp [depthInterpretation, Fin.foldl_succ, hTa, hFa, hTb, hFb]

/-- `Monotone.dualRail` does not increase circuit depth: every gate translates to two parallel
monotone gates reading the positive/negative rails of its original arguments. -/
theorem depth_dualRail_le {n m : ℕ} (c : Circuit signature n m) :
    (Monotone.dualRail c).depth ≤ c.depth := by
  rw [← Circuit.depthWith_one, ← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro j
  change (Monotone.dualRail c).program.wireDepthsWith (fun _ => 1)
      ((Monotone.dualRail c).outputs j) ≤ c.depthWith (fun _ => 1)
  rw [← (Monotone.dualRail c).getD_evalCode_depthInterpretation (fun _ => 1) j,
    Monotone.code_dualRail, ← railDepths_replicate_zero n,
    evalCode_depth_dualCode _ (by simpa only [List.length_replicate] using c.isCodeFrom_code)]
  have hout : ((Monotone.dualRail c).outputs j).toNat =
      Monotone.railWire true (c.outputs j).toNat := by
    have h := congrArg (fun code => code.2[j.val]?) (Monotone.code_dualRail c)
    simpa [Circuit.code] using h
  rw [hout, getD_railDepths _ true (by
    rw [length_evalCode, List.length_replicate]
    exact c.toNat_outputs_lt j),
    c.getD_evalCode_depthInterpretation (fun _ => 1) j]
  exact (Circuit.depthWith_le_iff _ _).1 le_rfl j

private theorem cost_notCost_mapOp_toDeMorgan {n g : ℕ} (p : Program Monotone.signature n g) :
    (p.mapOp Monotone.toDeMorgan).cost notCost = 0 := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rw [Program.mapOp_gate, Program.cost_gate, ih, Nat.zero_add, Line.mapOp_op]
    cases line.op <;> rfl

private theorem cost_binaryCost_mapOp_toDeMorgan_le {n g : ℕ} (p : Program Monotone.signature n g) :
    (p.mapOp Monotone.toDeMorgan).cost binaryCost ≤ g := by
  induction p with
  | empty => exact Nat.le_refl 0
  | gate p line ih =>
    rcases line with ⟨op, ws⟩
    rw [Program.mapOp_gate, Program.cost_gate, Line.mapOp_op]
    cases op with
    | const _ => change (p.mapOp Monotone.toDeMorgan).cost binaryCost + 0 ≤ _; omega
    | and => change (p.mapOp Monotone.toDeMorgan).cost binaryCost + 1 ≤ _; omega
    | or => change (p.mapOp Monotone.toDeMorgan).cost binaryCost + 1 ≤ _; omega

private def mkRailWiring (n : ℕ) : Fin (2 * n + 1) → Fin (n + n + 1) := fun j =>
  if hj0 : j.val = 0 then ⟨n + n, by omega⟩
  else if j.val % 2 = 1 then ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩
  else ⟨n + (j.val - 1) / 2, by have := j.isLt; omega⟩

private theorem eval_mkRailWiring {n : ℕ} (x inv : BitString n)
    (hinv : ∀ i : Fin n, inv i = !(x i)) :
    Fin.append (Fin.append x inv) (fun _ : Fin 1 => true) ∘ mkRailWiring n =
      Monotone.railBitString x := by
  funext j
  simp only [Function.comp_apply, mkRailWiring, Monotone.railBitString]
  split_ifs with hj0 hodd
  · have h1 : (⟨n + n, by omega⟩ : Fin (n + n + 1)) = Fin.natAdd (n + n) 0 := Fin.ext rfl
    rw [h1, Fin.append_right, hj0, Monotone.getD_railBits_zero]
  · have hi : (j.val - 1) / 2 < n := by have := j.isLt; omega
    have h1 : (⟨(j.val - 1) / 2, by omega⟩ : Fin (n + n + 1)) =
        Fin.castAdd 1 (Fin.castAdd n ⟨(j.val - 1) / 2, hi⟩) := Fin.ext rfl
    have hj : j.val = Monotone.railWire true ((j.val - 1) / 2) := by
      simp only [Monotone.railWire, ↓reduceIte]; omega
    rw [h1, Fin.append_left, Fin.append_left]
    conv_rhs => rw [hj]
    rw [Monotone.getD_railBits_true (List.ofFn x) (by simp only [List.length_ofFn]; exact hi),
      List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hi),
      List.getElem_ofFn]
  · have hi : (j.val - 1) / 2 < n := by have := j.isLt; omega
    have h1 : (⟨n + (j.val - 1) / 2, by omega⟩ : Fin (n + n + 1)) =
        Fin.castAdd 1 (Fin.natAdd n ⟨(j.val - 1) / 2, hi⟩) := Fin.ext rfl
    have hj : j.val = Monotone.railWire false ((j.val - 1) / 2) := by
      simp only [Monotone.railWire, Bool.false_eq_true, ↓reduceIte]; omega
    rw [h1, Fin.append_left, Fin.append_right, hinv]
    conv_rhs => rw [hj]
    rw [Monotone.getD_railBits_false (List.ofFn x) (by simp only [List.length_ofFn]; exact hi),
      List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hi),
      List.getElem_ofFn]

private def constOneGate (b : Bool) : Circuit signature 0 1 :=
  Circuit.oneGate (σ := signature) (.const b) id

private theorem cost_constOne (b : Bool) (cost : Boolean.Op → ℕ) :
    (constOneGate b).program.cost cost = cost (.const b) := by
  simp [constOneGate, Circuit.oneGate]

private theorem depth_constOne (b : Bool) : (constOneGate b).depth = 1 := by
  cases b <;> decide

private theorem eval_constOne (b : Bool) (x : BitString 0) :
    (constOneGate b).eval interpretation x 0 = b := by
  cases b <;> rfl

private def and2 : Circuit signature 2 1 := Circuit.oneGate (σ := signature) .and id
private def or2 : Circuit signature 2 1 := Circuit.oneGate (σ := signature) .or id

private theorem eval_and2 (x : BitString 2) : and2.eval interpretation x 0 = (x 0 && x 1) :=
  rfl

private theorem eval_or2 (x : BitString 2) : or2.eval interpretation x 0 = (x 0 || x 1) :=
  rfl

/-! ### General multi-output dual-rail negation-limited circuit compilation -/

/-- **Dual-rail negation-limited circuit compilation** (following [Fischer1975]'s dual-rail
compilation scheme): replaces all negations in any canonical De Morgan circuit
`c : Circuit Boolean.signature n m` with a single full inverter `windowedInverter n 0 (n + 1)`
feeding the dual-rail monotone translation `Monotone.dualRail c` embedded back into
`Boolean.signature` via `Monotone.toDeMorgan` [Goldschlager1977]. -/
def fischerCompile {n m : ℕ} (c : Circuit signature n m) : Circuit signature n m :=
  let inv := windowedInverter n 0 (n + 1)
  let cTrue : Circuit signature n 1 :=
    (constOneGate true).comp (Circuit.wiring signature Fin.elim0)
  let prep : Circuit signature n (n + n + 1) :=
    ((Circuit.id signature n).append inv).append cTrue
  let mono : Circuit signature (2 * n + 1) m :=
    (Monotone.dualRail c).mapOp Monotone.toDeMorgan
  mono.comp ((Circuit.wiring signature (mkRailWiring n)).comp prep)

/-- Full specification of `fischerCompile`: for every canonical De Morgan circuit
`c : Circuit Boolean.signature n m` (including `n = 0`), `fischerCompile c` computes the exact
same Boolean function with exactly `Nat.clog 2 (n + 1)` negation gates (matching [Markov1958]),
`2 * c.size + O(n log² n)` binary gates and total size, and `c.depth + O(log² n)` depth.

The dual-rail compilation scheme follows [Fischer1975] (whose original quadratic-size inverter gave
size `2 * c.size + O(n² log² n)`); the `O(n log² n)` additive size and `O(log² n)` additive depth
come from this formalization's Batcher-network inverter (`windowedInverter`, [Batcher1968]),
matching Tanaka–Nishino (STOC 1994) (whose journal version [BealsNishinoTanaka1998] further
achieves `2 * c.size + O(n log n)` size and `c.depth + O(log n)` depth via AKS sorting networks).
-/
theorem fischerCompile_spec {n m : ℕ} (c : Circuit signature n m) :
    let k := Nat.clog 2 (n + 1)
    let p := Nat.clog 2 n
    let P := 2 ^ p
    let f := fischerCompile c
    f.program.cost notCost = k ∧
    f.program.cost binaryCost ≤
      2 * c.size + (5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P + n * (k + 3) ∧
    f.size ≤ 2 * c.size + (5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P + n * (k + 3) + k + 3 ∧
    f.depth ≤ c.depth + p ^ 2 + 2 * p + k * (k + 7) / 2 + 1 ∧
    f.Computes interpretation (c.eval interpretation) := by
  obtain ⟨hnot, hbin, hsz, hd, hev⟩ := markovFischer_inverter n
  have hmono_sz : ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).size = 2 * c.size := by
    rw [Circuit.size_mapOp, Monotone.size_dualRail]
  have hmono_not : ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).program.cost notCost = 0 :=
    cost_notCost_mapOp_toDeMorgan _
  have hmono_bin :
      ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).program.cost binaryCost ≤ 2 * c.size :=
    (cost_binaryCost_mapOp_toDeMorgan_le (Monotone.dualRail c).program).trans_eq
      (Monotone.size_dualRail c)
  have hmono_d : ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).depth ≤ c.depth := by
    rw [Circuit.depth_mapOp]; exact depth_dualRail_le c
  have cost_fc (f : Boolean.Op → ℕ) :
      (fischerCompile c).program.cost f =
        (windowedInverter n 0 (n + 1)).program.cost f + f (.const true) +
          ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).program.cost f := by
    have hcc {a b d} (c₁ : Circuit signature b d) (c₂ : Circuit signature a b) :
        (c₁.comp c₂).program.cost f = c₂.program.cost f + c₁.program.cost f :=
      Circuit.cost_program_comp c₁ c₂ f
    have hca {a b d} (c₁ : Circuit signature a b) (c₂ : Circuit signature a d) :
        (c₁.append c₂).program.cost f = c₁.program.cost f + c₂.program.cost f :=
      Circuit.cost_program_append c₁ c₂ f
    have hcw {a b} (s : Fin b → Fin a) : (Circuit.wiring signature s).program.cost f = 0 :=
      Circuit.cost_program_wiring _ _
    unfold fischerCompile
    simp only [hcc, hca, hcw, Circuit.id, cost_constOne, Nat.zero_add, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cost_fc notCost, notCost_const, hnot, hmono_not]
    simp only [Nat.add_zero]
  · rw [cost_fc binaryCost, binaryCost_const]
    linarith [hbin, hmono_bin]
  · unfold fischerCompile
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Circuit.id, hmono_sz]
    have hc1 : (constOneGate true).size = 1 := rfl
    omega
  · unfold fischerCompile
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hprep : (((Circuit.id signature n).append (windowedInverter n 0 (n + 1))).append
        ((constOneGate true).comp (Circuit.wiring signature Fin.elim0))).depth ≤
        Nat.clog 2 n ^ 2 + 2 * Nat.clog 2 n +
          Nat.clog 2 (n + 1) * (Nat.clog 2 (n + 1) + 7) / 2 + 1 :=
      (Circuit.depth_append_le _ _).trans (max_le
        ((Circuit.depth_append_le _ _).trans (max_le (by simp [Circuit.id]) hd))
        ((Circuit.depth_comp_le _ _).trans
          (by simp only [depth_constOne, Circuit.depth_wiring]; omega)))
    have h2 := (Circuit.depth_comp_le (Circuit.wiring signature (mkRailWiring n)) _).trans
      (by simp only [Circuit.depth_wiring, Nat.zero_add]; exact hprep)
    omega
  · intro x; funext j
    simp only [fischerCompile, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
      Circuit.id, Function.comp_id]
    have hct : (constOneGate true).eval interpretation (x ∘ Fin.elim0) = fun _ => true :=
      funext fun i => by fin_cases i; exact eval_constOne true _
    rw [hct, eval_mkRailWiring x _ (fun i => congrFun (hev x) i),
      Circuit.eval_mapOp (I := Monotone.interpretation), Monotone.eval_dualRail]

/-! ### Four-polarity Hamming-weight band compilation -/

/-- Extended lower endpoint needed when forcing constant `cLo = true` below a nonempty prefix
`t₁ ≥ 1`. -/
@[expose] def bandLowerExt (t₁ : ℕ) (cLo : Bool) : ℕ :=
  if cLo && decide (1 ≤ t₁) then t₁ - 1 else t₁

/-- Extended upper endpoint needed when forcing constant `cHi = false` above a nonempty suffix
`t₂ ≤ n`. -/
@[expose] def bandUpperExt (n t₂ : ℕ) (cHi : Bool) : ℕ :=
  if !cHi && decide (t₂ ≤ n) then t₂ + 1 else t₂

/-- Piecewise Hamming-weight band function: `cLo` for `weight x < t₁`, `h x` for
`t₁ ≤ weight x < t₂`, and `cHi` for `t₂ ≤ weight x`. -/
@[expose] def bandEval {n : ℕ} (cLo cHi : Bool) (t₁ t₂ : ℕ) (h : BooleanFunction n)
    (x : BitString n) : Bool :=
  if weight x < t₁ then cLo else if weight x < t₂ then h x else cHi

/-- Below the lower threshold `t₁`, `bandEval` returns `cLo`. -/
@[simp] theorem bandEval_of_weight_lt {n : ℕ} (cLo cHi : Bool) {t₁ t₂ : ℕ}
    (h : BooleanFunction n) {x : BitString n} (hx : weight x < t₁) :
    bandEval cLo cHi t₁ t₂ h x = cLo := by
  simp only [bandEval, hx, ↓reduceIte]

/-- Inside the Hamming-weight band `[t₁, t₂)`, `bandEval` returns `h x`. -/
@[simp] theorem bandEval_of_le_of_lt {n : ℕ} (cLo cHi : Bool) {t₁ t₂ : ℕ}
    (h : BooleanFunction n) {x : BitString n} (hlo : t₁ ≤ weight x) (hhi : weight x < t₂) :
    bandEval cLo cHi t₁ t₂ h x = h x := by
  simp only [bandEval, not_lt.mpr hlo, hhi, ↓reduceIte]

/-- At or above the upper threshold `t₂` (with `t₁ ≤ t₂`), `bandEval` returns `cHi`. -/
@[simp] theorem bandEval_of_le_weight {n : ℕ} (cLo cHi : Bool) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (h : BooleanFunction n) {x : BitString n} (hx : t₂ ≤ weight x) :
    bandEval cLo cHi t₁ t₂ h x = cHi := by
  have h1 : ¬ weight x < t₁ := by omega
  have h2 : ¬ weight x < t₂ := by omega
  simp only [bandEval, h1, h2, ↓reduceIte]

/-- Zero-gate selection of the monotone threshold bit `decide (k ≤ weight x)` from
`(x, bundle, false, true)` where `bundle` carries the descending sorted root array at offset
`n + 2`. -/
private def thrWire (n k : ℕ) : Fin (n + (n + 2 + 2 ^ Nat.clog 2 n) + 2) :=
  let P := 2 ^ Nat.clog 2 n
  if k = 0 then ⟨n + (n + 2 + P) + 1, by omega⟩
  else if hk : k ≤ P then ⟨n + (n + 2 + (k - 1)), by omega⟩
  else ⟨n + (n + 2 + P), by omega⟩

/-- Two-gate monotone combiner wiring `(a0, z1, thr1, thr2, rH)` into the exact boundary
combination for `(needLo, needHi)`. -/
private def bandCombiner (needLo needHi : Bool) : Circuit signature 5 1 :=
  match needLo, needHi with
  | false, false =>
      let inner := and2.comp (Circuit.wiring signature ![2, 4])
      or2.comp ((Circuit.wiring signature fun _ : Fin 1 => (3 : Fin 5)).append inner)
  | false, true =>
      let inner := and2.comp (Circuit.wiring signature ![1, 4])
      and2.comp ((Circuit.wiring signature fun _ : Fin 1 => (2 : Fin 5)).append inner)
  | true, false =>
      let inner := or2.comp (Circuit.wiring signature ![3, 4])
      or2.comp ((Circuit.wiring signature fun _ : Fin 1 => (0 : Fin 5)).append inner)
  | true, true =>
      let inner := and2.comp (Circuit.wiring signature ![1, 4])
      or2.comp ((Circuit.wiring signature fun _ : Fin 1 => (0 : Fin 5)).append inner)

private theorem bandCombiner_spec (needLo needHi : Bool) :
    (bandCombiner needLo needHi).size = 2 ∧
    (bandCombiner needLo needHi).program.cost binaryCost = 2 ∧
    (bandCombiner needLo needHi).program.cost notCost = 0 ∧
    (bandCombiner needLo needHi).depth ≤ 2 ∧
    ∀ v : BitString 5, (bandCombiner needLo needHi).eval interpretation v 0 =
      match needLo, needHi with
      | false, false => v 3 || (v 2 && v 4)
      | false, true => v 2 && (v 1 && v 4)
      | true, false => v 0 || (v 3 || v 4)
      | true, true => v 0 || (v 1 && v 4) := by
  cases needLo <;> cases needHi <;>
    refine ⟨by decide, by decide, by decide, by decide, fun v => ?_⟩
  all_goals
    simp only [bandCombiner, Circuit.eval_comp, eval_and2, eval_or2, Circuit.eval_append,
      Circuit.eval_wiring]
    have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
    have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
    rw [h0, Fin.append_left, h1, Fin.append_right]
    simp only [eval_and2, eval_or2, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem bandCombiner_correct (cLo cHi : Bool) {n t₁ t₂ wt : ℕ}
    (ht₁ : t₁ < t₂) (hwt : wt ≤ n) (a0 z1 rH hVal : Bool)
    (ha0 : cLo = true → 1 ≤ t₁ → a0 = decide (wt < t₁))
    (hz1 : cHi = false → t₂ ≤ n → z1 = decide (wt < t₂))
    (hrH : t₁ ≤ wt → wt < t₂ → rH = hVal) :
    (match cLo && decide (1 ≤ t₁), !cHi && decide (t₂ ≤ n) with
    | false, false => decide (t₂ ≤ wt) || (decide (t₁ ≤ wt) && rH)
    | false, true => decide (t₁ ≤ wt) && (z1 && rH)
    | true, false => a0 || (decide (t₂ ≤ wt) || rH)
    | true, true => a0 || (z1 && rH)) =
      if wt < t₁ then cLo else if wt < t₂ then hVal else cHi := by
  by_cases h1 : wt < t₁
  · have h1t : 1 ≤ t₁ := by omega
    have hd1 : decide (1 ≤ t₁) = true := decide_eq_true h1t
    have hlt1 : decide (t₁ ≤ wt) = false := decide_eq_false (by omega)
    have hlt2 : decide (t₂ ≤ wt) = false := decide_eq_false (by omega)
    have hw1 : decide (wt < t₁) = true := decide_eq_true h1
    cases cLo <;> cases cHi <;> by_cases ht2n : t₂ ≤ n <;>
      simp only [h1, hd1, hlt1, hlt2, ht2n, decide_true, decide_false, Bool.not_true,
        Bool.not_false, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.false_or, ↓reduceIte]
    all_goals simp only [ha0 rfl h1t, hw1, Bool.true_or]
  · by_cases h2 : wt < t₂
    · have hge1 : decide (t₁ ≤ wt) = true := decide_eq_true (by omega)
      have hlt2 : decide (t₂ ≤ wt) = false := decide_eq_false (by omega)
      have hw1 : decide (wt < t₁) = false := decide_eq_false h1
      have hw2 : decide (wt < t₂) = true := decide_eq_true h2
      have hr : rH = hVal := hrH (by omega) h2
      cases cLo <;> cases cHi <;> by_cases h1t : 1 ≤ t₁ <;> by_cases ht2n : t₂ ≤ n <;>
        simp only [h1, h2, hge1, hlt2, h1t, ht2n, hr, decide_true, decide_false, Bool.not_true,
          Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_false,
          Bool.false_or, ↓reduceIte]
      all_goals try simp only [ha0 rfl h1t, hw1, Bool.false_or]
      all_goals simp only [hz1 rfl ht2n, hw2, Bool.true_and]
    · have ht2n : t₂ ≤ n := by omega
      have hd2 : decide (t₂ ≤ n) = true := decide_eq_true ht2n
      have hge1 : decide (t₁ ≤ wt) = true := decide_eq_true (by omega)
      have hge2 : decide (t₂ ≤ wt) = true := decide_eq_true (by omega)
      have hw1 : decide (wt < t₁) = false := decide_eq_false h1
      have hw2 : decide (wt < t₂) = false := decide_eq_false h2
      cases cLo <;> cases cHi <;> by_cases h1t : 1 ≤ t₁ <;>
        simp only [h1, h2, hd2, hge1, hge2, h1t, decide_true, decide_false, Bool.not_true,
          Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_false,
          Bool.or_true, Bool.true_or, ↓reduceIte]
      all_goals try simp only [ha0 rfl h1t, hw1, Bool.false_or]
      all_goals simp only [hz1 rfl ht2n, hw2, Bool.false_and]

/-- **Four-polarity Hamming-weight band compiler**: compiles a single-output De Morgan circuit `cH`
to compute `bandEval cLo cHi t₁ t₂ (fun x => cH.eval interpretation x 0)` using a single extended
`windowedInverterBundle n (bandLowerExt t₁ cLo) (bandUpperExt n t₂ cHi)`, the dual-rail monotone
translation `Monotone.dualRail cH`, two shared constants, and two binary combiner gates. -/
def compileBand {n : ℕ} (cLo cHi : Bool) (t₁ t₂ : ℕ) (cH : Circuit signature n 1) :
    Circuit signature n 1 :=
  let needLo := cLo && decide (1 ≤ t₁)
  let needHi := !cHi && decide (t₂ ≤ n)
  let t₁' := bandLowerExt t₁ cLo
  let t₂' := bandUpperExt n t₂ cHi
  let P := 2 ^ Nat.clog 2 n
  let bundle := windowedInverterBundle n t₁' t₂'
  let consts : Circuit signature n 2 :=
    ((constOneGate false).comp (Circuit.wiring signature Fin.elim0)).append
      ((constOneGate true).comp (Circuit.wiring signature Fin.elim0))
  let base : Circuit signature n (n + (n + 2 + P) + 2) :=
    ((Circuit.id signature n).append bundle).append consts
  let toDual : Circuit signature (n + (n + 2 + P) + 2) (2 * n + 1) :=
    Circuit.wiring signature fun j : Fin (2 * n + 1) =>
      if hj0 : j.val = 0 then Fin.natAdd (n + (n + 2 + P)) 1
      else if j.val % 2 = 1 then
        Fin.castAdd 2 (Fin.castAdd (n + 2 + P) ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)
      else
        Fin.castAdd 2 (Fin.natAdd n
          (Fin.castAdd P (Fin.castAdd 2 ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)))
  let rH : Circuit signature (n + (n + 2 + P) + 2) 1 :=
    ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).comp toDual
  let meta4 : Circuit signature (n + (n + 2 + P) + 2) 4 :=
    Circuit.wiring signature ![
      Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 0))),
      Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 1))),
      thrWire n t₁,
      thrWire n t₂]
  (bandCombiner needLo needHi).comp ((meta4.append rH).comp base)

/-- Full specification of `compileBand` across all four boundary polarities `(cLo, cHi)`: exact
extended-window `notCost = Nat.clog 2 (bandUpperExt n t₂ cHi - bandLowerExt t₁ cLo)`,
`O(cH.size + n log² n)` binary cost and total size, `O(cH.depth + log² n)` depth, and exact
evaluation equal to `bandEval cLo cHi t₁ t₂`. -/
theorem compileBand_spec {n : ℕ} (cLo cHi : Bool) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) (cH : Circuit signature n 1) :
    let t₁' := bandLowerExt t₁ cLo
    let t₂' := bandUpperExt n t₂ cHi
    let w' := t₂' - t₁'
    let k' := Nat.clog 2 w'
    let p := Nat.clog 2 n
    let P := 2 ^ p
    let c := compileBand cLo cHi t₁ t₂ cH
    c.program.cost notCost = k' ∧
    c.program.cost binaryCost ≤
      2 * cH.size + (5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P + (w' - 1) * (k' + 3) + 2 ∧
    c.size ≤
      2 * cH.size + (5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P + (w' - 1) * (k' + 3) + k' + 6 ∧
    c.depth ≤ cH.depth + p ^ 2 + 2 * p + k' * (k' + 7) / 2 + 3 ∧
    ∀ x : BitString n,
      c.eval interpretation x 0 =
        bandEval cLo cHi t₁ t₂ (fun y => cH.eval interpretation y 0) x := by
  set needLo := cLo && decide (1 ≤ t₁)
  set needHi := !cHi && decide (t₂ ≤ n)
  set t₁' := bandLowerExt t₁ cLo
  set t₂' := bandUpperExt n t₂ cHi
  have ht1'_le : t₁' ≤ t₁ := by
    dsimp only [t₁', bandLowerExt]; split_ifs <;> omega
  have ht2_le : t₂ ≤ t₂' := by
    dsimp only [t₂', bandUpperExt]; split_ifs <;> omega
  have ht1'_lt : t₁' < t₂' := by omega
  have ht2'_le : t₂' ≤ n + 1 := by
    dsimp only [t₂', bandUpperExt]; split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · omega
  obtain ⟨hnot, hbin, hsz, hd, hinv, hind, hroot⟩ := windowedInverterBundle_spec ht1'_lt ht2'_le
  obtain ⟨hcsz, hcbin, hcnot, hcd, hcev⟩ := bandCombiner_spec needLo needHi
  have hmono_sz : ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).size = 2 * cH.size := by
    rw [Circuit.size_mapOp, Monotone.size_dualRail]
  have hmono_not : ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).program.cost notCost = 0 :=
    cost_notCost_mapOp_toDeMorgan _
  have hmono_bin :
      ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).program.cost binaryCost ≤ 2 * cH.size :=
    (cost_binaryCost_mapOp_toDeMorgan_le (Monotone.dualRail cH).program).trans_eq
      (Monotone.size_dualRail cH)
  have hmono_d : ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).depth ≤ cH.depth := by
    rw [Circuit.depth_mapOp]; exact depth_dualRail_le cH
  have cost_cb (f : Boolean.Op → ℕ) :
      (compileBand cLo cHi t₁ t₂ cH).program.cost f =
        (windowedInverterBundle n t₁' t₂').program.cost f +
          (f (.const false) + f (.const true)) +
          ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).program.cost f +
          (bandCombiner needLo needHi).program.cost f := by
    have hcc {a b d} (c₁ : Circuit signature b d) (c₂ : Circuit signature a b) :
        (c₁.comp c₂).program.cost f = c₂.program.cost f + c₁.program.cost f :=
      Circuit.cost_program_comp c₁ c₂ f
    have hca {a b d} (c₁ : Circuit signature a b) (c₂ : Circuit signature a d) :
        (c₁.append c₂).program.cost f = c₁.program.cost f + c₂.program.cost f :=
      Circuit.cost_program_append c₁ c₂ f
    have hcw {a b} (s : Fin b → Fin a) : (Circuit.wiring signature s).program.cost f = 0 :=
      Circuit.cost_program_wiring _ _
    unfold compileBand
    simp only [hcc, hca, hcw, Circuit.id, cost_constOne, Nat.zero_add]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cost_cb notCost, notCost_const, notCost_const, hnot, hmono_not, hcnot]
    simp only [Nat.add_zero]
  · rw [cost_cb binaryCost, binaryCost_const, binaryCost_const, hcbin]
    linarith [hbin, hmono_bin]
  · unfold compileBand
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Circuit.id]
    have hc0 : (constOneGate false).size = 1 := rfl
    have hc1 : (constOneGate true).size = 1 := rfl
    erw [hcsz, hmono_sz, hsz]
    linarith [hbin]
  · have hd_comp {a b d k₁ k₂} (c₁ : Circuit signature b d) (c₂ : Circuit signature a b)
        (h₁ : c₁.depth ≤ k₁) (h₂ : c₂.depth ≤ k₂) : (c₁.comp c₂).depth ≤ k₁ + k₂ :=
      (Circuit.depth_comp_le c₁ c₂).trans (Nat.add_le_add h₁ h₂)
    have hd_app {a b d k₁ k₂} (c₁ : Circuit signature a b) (c₂ : Circuit signature a d)
        (h₁ : c₁.depth ≤ k₁) (h₂ : c₂.depth ≤ k₂) : (c₁.append c₂).depth ≤ max k₁ k₂ :=
      (Circuit.depth_append_le c₁ c₂).trans (max_le_max h₁ h₂)
    have hd_wir {a b} (s : Fin b → Fin a) : (Circuit.wiring signature s).depth ≤ 0 := by
      simp only [Circuit.depth_wiring, Nat.zero_le]
    have hd_id {a} : (Circuit.id signature a).depth ≤ 0 := hd_wir _
    have hD : (compileBand cLo cHi t₁ t₂ cH).depth ≤
        2 + (max 0 (cH.depth + 0) +
          max (max 0 (Nat.clog 2 n ^ 2 + 2 * Nat.clog 2 n +
            Nat.clog 2 (t₂' - t₁') * (Nat.clog 2 (t₂' - t₁') + 7) / 2 + 1))
            (max (1 + 0) (1 + 0))) := by
      unfold compileBand
      exact hd_comp _ _ hcd
        (hd_comp _ _
          (hd_app _ _ (hd_wir _) (hd_comp _ _ hmono_d (hd_wir _)))
          (hd_app _ _
            (hd_app _ _ hd_id hd)
            (hd_app _ _
              (hd_comp _ _ (le_of_eq (depth_constOne false)) (hd_wir _))
              (hd_comp _ _ (le_of_eq (depth_constOne true)) (hd_wir _)))))
    change _ ≤ cH.depth + Nat.clog 2 n ^ 2 + 2 * Nat.clog 2 n +
      Nat.clog 2 (t₂' - t₁') * (Nat.clog 2 (t₂' - t₁') + 7) / 2 + 3
    omega
  · intro x
    set P := 2 ^ Nat.clog 2 n
    have hnP : n ≤ P := Nat.le_pow_clog (by decide) n
    let bv := (windowedInverterBundle n t₁' t₂').eval interpretation x
    let cv : BitString 2 := ![false, true]
    let baseVec : BitString (n + (n + 2 + P) + 2) := Fin.append (Fin.append x bv) cv
    have hcv : Fin.append ((constOneGate false).eval interpretation (x ∘ Fin.elim0))
        ((constOneGate true).eval interpretation (x ∘ Fin.elim0)) = cv := by
      funext i; fin_cases i <;> rfl
    have hthr : ∀ k : ℕ, baseVec (thrWire n k) = decide (k ≤ weight x) := fun k => by
      dsimp only [thrWire]
      split_ifs with hk0 hkP
      · subst hk0
        have h1 : (⟨n + (n + 2 + P) + 1, by omega⟩ : Fin (n + (n + 2 + P) + 2)) =
            Fin.natAdd (n + (n + 2 + P)) 1 := Fin.ext rfl
        rw [h1]; simp only [baseVec, Fin.append_right, cv, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Nat.zero_le, decide_true]
      · have hkm : k - 1 < P := by omega
        have h1 : (⟨n + (n + 2 + (k - 1)), by omega⟩ : Fin (n + (n + 2 + P) + 2)) =
            Fin.castAdd 2 (Fin.natAdd n ⟨n + 2 + (k - 1), Nat.add_lt_add_left hkm (n + 2)⟩) :=
          Fin.ext rfl
        rw [h1]; dsimp only [baseVec, bv]
        rw [Fin.append_left, Fin.append_right]
        erw [hroot x ⟨k - 1, hkm⟩]
        apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
      · have h1 : (⟨n + (n + 2 + P), by omega⟩ : Fin (n + (n + 2 + P) + 2)) =
            Fin.natAdd (n + (n + 2 + P)) 0 := Fin.ext rfl
        rw [h1]; simp only [baseVec, Fin.append_right, cv, Matrix.cons_val_zero]
        have := weight_le_length x
        apply Bool.eq_iff_iff.2
        simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff, not_le]; omega
    have ha0_wire : baseVec (Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 0)))) =
        bv ⟨n, lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _)⟩ := by
      dsimp only [baseVec]; rw [Fin.append_left, Fin.append_right]; rfl
    have hz1_wire : baseVec (Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 1)))) =
        bv ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self (n + 1)) (Nat.le_add_right _ _)⟩ := by
      dsimp only [baseVec]; rw [Fin.append_left, Fin.append_right]; rfl
    have hrH_in : t₁ ≤ weight x → weight x < t₂ →
        ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).eval interpretation
          (baseVec ∘ fun j : Fin (2 * n + 1) =>
            if hj0 : j.val = 0 then Fin.natAdd (n + (n + 2 + P)) 1
            else if j.val % 2 = 1 then
              Fin.castAdd 2 (Fin.castAdd (n + 2 + P) ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)
            else
              Fin.castAdd 2 (Fin.natAdd n
                (Fin.castAdd P (Fin.castAdd 2 ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)))) 0 =
        cH.eval interpretation x 0 := fun hlo hhi => by
      have hrail : (baseVec ∘ fun j : Fin (2 * n + 1) =>
            if hj0 : j.val = 0 then Fin.natAdd (n + (n + 2 + P)) 1
            else if j.val % 2 = 1 then
              Fin.castAdd 2 (Fin.castAdd (n + 2 + P) ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)
            else
              Fin.castAdd 2 (Fin.natAdd n
                (Fin.castAdd P (Fin.castAdd 2 ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)))) =
          Monotone.railBitString x := by
        let inv : BitString n := fun i =>
          bv ⟨i.val, lt_of_lt_of_le i.isLt
            (Nat.le_trans (Nat.le_add_right n 2) (Nat.le_add_right _ _))⟩
        rw [← eval_mkRailWiring x inv (fun i => hinv x (by omega) (by omega) i)]
        funext j
        simp only [Function.comp_apply, mkRailWiring]
        split_ifs with hj0 hodd
        · have h2 : (⟨n + n, by omega⟩ : Fin (n + n + 1)) = Fin.natAdd (n + n) 0 := Fin.ext rfl
          rw [h2]; simp only [baseVec, Fin.append_right, cv, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
        · have hi : (j.val - 1) / 2 < n := by have := j.isLt; omega
          have h2 : (⟨(j.val - 1) / 2, by omega⟩ : Fin (n + n + 1)) =
              Fin.castAdd 1 (Fin.castAdd n ⟨(j.val - 1) / 2, hi⟩) := Fin.ext rfl
          rw [h2]; dsimp only [baseVec]; simp only [Fin.append_left]
        · have hi : (j.val - 1) / 2 < n := by have := j.isLt; omega
          have h2 : (⟨n + (j.val - 1) / 2, by omega⟩ : Fin (n + n + 1)) =
              Fin.castAdd 1 (Fin.natAdd n ⟨(j.val - 1) / 2, hi⟩) := Fin.ext rfl
          rw [h2]; dsimp only [baseVec, inv]; simp only [Fin.append_left, Fin.append_right]; rfl
      rw [hrail, Circuit.eval_mapOp (I := Monotone.interpretation), Monotone.eval_dualRail]
    let rHVal : Bool :=
      ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).eval interpretation
        (baseVec ∘ fun j : Fin (2 * n + 1) =>
          if hj0 : j.val = 0 then Fin.natAdd (n + (n + 2 + P)) 1
          else if j.val % 2 = 1 then
            Fin.castAdd 2 (Fin.castAdd (n + 2 + P) ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)
          else
            Fin.castAdd 2 (Fin.natAdd n
              (Fin.castAdd P (Fin.castAdd 2 ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)))) 0
    let vOut : BitString 5 :=
      Fin.append
        (baseVec ∘ ![
          Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 0))),
          Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 1))),
          thrWire n t₁,
          thrWire n t₂])
        (fun _ : Fin 1 => rHVal)
    have hstep : (compileBand cLo cHi t₁ t₂ cH).eval interpretation x 0 =
        (bandCombiner needLo needHi).eval interpretation vOut 0 := by
      simp only [compileBand, Circuit.eval_comp, Circuit.eval_append, Circuit.id,
        Circuit.eval_wiring, Function.comp_id]
      erw [hcv]
      congr 1; funext k
      cases k using Fin.addCases with
      | left k =>
        simp only [vOut, Fin.append_left, Function.comp_apply]; rfl
      | right k =>
        fin_cases k
        simp only [vOut, Fin.append_right]; rfl
    rw [hstep, hcev]
    have hv0 : vOut 0 =
        bv ⟨n, lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _)⟩ :=
      ha0_wire
    have hv1 : vOut 1 =
        bv ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self (n + 1)) (Nat.le_add_right _ _)⟩ :=
      hz1_wire
    have hv2 : vOut 2 = decide (t₁ ≤ weight x) := hthr t₁
    have hv3 : vOut 3 = decide (t₂ ≤ weight x) := hthr t₂
    have hv4 : vOut 4 = rHVal := rfl
    have hcorr := bandCombiner_correct cLo cHi ht₁ (weight_le_length x)
      (vOut 0) (vOut 1) rHVal (cH.eval interpretation x 0)
      (fun hcLo h1t => by
        rw [hv0]
        have ht1' : t₁' = t₁ - 1 := by simp [t₁', bandLowerExt, hcLo, h1t]
        refine (hind (by omega) x).1.trans (Bool.eq_iff_iff.2 ?_)
        simp only [decide_eq_true_eq, ht1']
        exact Nat.le_sub_one_iff_lt h1t)
      (fun hcHi ht2n => by
        rw [hv1]
        have ht2' : t₂' = t₂ + 1 := by simp [t₂', bandUpperExt, hcHi, ht2n]
        refine (hind (by omega) x).2.trans (Bool.eq_iff_iff.2 ?_)
        simp only [decide_eq_true_eq, ht2', show t₂ + 1 - 2 = t₂ - 1 by omega]
        exact Nat.le_sub_one_iff_lt (by omega))
      hrH_in
    simpa only [needLo, needHi, hv2, hv3, hv4, bandEval] using hcorr

/-! ### Masked-band Markov pigeonhole sharpness -/

/-- **Markov pigeonhole sharpness for masked band inverters** [Markov1958]: any canonical
`n`-output circuit `c : Circuit Boolean.signature n n` that inverts every bit on
`t₁ ≤ weight x < t₂` and outputs `false` on every bit at weight `t₂` (`t₂ ≤ n`) requires at least
`Nat.clog 2 (t₂ - t₁ + 1)` negation gates. This matches the negation count of the extended
`[t₁, t₂ + 1)` `windowedInverterBundle` used internally by `compileBand false false t₁ t₂`
(`compileBand` itself is single-output, whereas this lower bound applies to `n`-output masked band
inverters). -/
theorem clog_le_notCost_of_maskedBandInverter {n t₁ t₂ : ℕ} (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n)
    (c : Circuit signature n n)
    (hinv : ∀ x : BitString n, t₁ ≤ weight x → weight x < t₂ →
      ∀ i : Fin n, c.eval interpretation x i = !(x i))
    (hzero : ∀ x : BitString n, weight x = t₂ →
      ∀ i : Fin n, c.eval interpretation x i = false) :
    Nat.clog 2 (t₂ - t₁ + 1) ≤ c.program.cost notCost := by
  let chain : Fin (t₂ - t₁ + 1) → BitString n := fun r i => decide (i.val < t₁ + r.val)
  have hwt (r : Fin (t₂ - t₁ + 1)) : weight (chain r) = t₁ + r.val := by
    have hr : t₁ + r.val ≤ n := by omega
    rw [weight_eq_card_subtype]
    exact (Fintype.card_of_bijective (f := fun j : Fin (t₁ + r.val) =>
        (⟨⟨j.val, by omega⟩, by simp [chain, j.isLt]⟩ : {i : Fin n // chain r i = true}))
      ⟨fun _ _ h => Fin.ext (congrArg (Fin.val ∘ Subtype.val) h),
        fun ⟨i, hi⟩ => ⟨⟨i.val, by simpa [chain] using hi⟩, Subtype.ext (Fin.ext rfl)⟩⟩).symm.trans
      (Fintype.card_fin _)
  refine clog_le_notCost_of_chain_drop c chain (fun a b hab i hi => ?_) (fun a b hab => ?_)
  · simp only [chain, decide_eq_true_eq] at hi ⊢; omega
  · have ha_lt : t₁ + a.val < t₂ := by have := b.isLt; omega
    refine ⟨⟨t₁ + a.val, by omega⟩, ?_, ?_⟩
    · have hwa : weight (chain a) = t₁ + a.val := hwt a
      rw [hinv (chain a) (by omega) (by omega)]; simp [chain]
    · have hwb : weight (chain b) = t₁ + b.val := hwt b
      by_cases hlt : t₁ + b.val < t₂
      · rw [hinv (chain b) (by omega) (by omega)]; simp [chain, hab]
      · exact hzero (chain b) (by have := b.isLt; omega) _

end Cslib.Circuits.Boolean.MarkovFischer
