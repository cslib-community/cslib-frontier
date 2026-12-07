/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Writer
import CslibFrontier.Computability.Circuit.Boolean.DepthTime
import CslibFrontier.Computability.Circuit.Boolean.RevHeap
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.AuxPDACompiler
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Tape
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Size

/-!
# Venkateswaran–Ruzzo bounds for `LogCFL`: non-uniform `AC¹`, `L`-uniform `NC²`, `LogCFL ⊂ PolyL`

This module closes two **separate** circuit upper-bound inclusions above
`CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.AuxPDACompiler` by compiling every
logarithmic-space, polynomial-time auxiliary pushdown automaton (`Cslib.Complexity.LogCFL`, defined
via Sudborough's `AuxPDA(O(log n), poly)` machine characterization [Sudborough1978]; equivalence
with logspace reducibility to context-free grammars is outside the scope of this module) into:

1. **Non-uniform polynomial-size, `O(log n)`-depth unbounded fan-in circuits**
   (`LogCFL_subset_AC_one`: `LogCFL encBits ⊆ AC 1`, where `AC 1` is non-uniform `AC¹/poly`;
   Venkateswaran's exact characterization [Venkateswaran1991] uses uniform semi-unbounded fan-in
   `SAC¹`), and, separately,
2. **`L`-uniform polynomial-size, `O((log n)²)`-depth fan-in-2 De Morgan circuits**
   (`LogCFL_subset_LUniformNC_two`: `LogCFL encBits ⊆ LogspaceUniformNC 2`, [Ruzzo][Ruzzo1980],
   [Venkateswaran][Venkateswaran1991]) emitted in deterministic logarithmic space via
   `MatrixSquaring.computableInLogSpace_encCircuit` (`WriterSpec`), which in particular implies
   `LogCFL ⊆ NC 2` via `LogspaceUniformDepthClass.subset_depthClass`.

(Because `AC 1` is non-uniform, these two inclusions are proved separately — no
`AC 1 ⊆ LogspaceUniformNC 2` inclusion holds or is claimed here.)

Composing `LogCFL ⊆ LogspaceUniformNC 2` with Borodin's depth-to-space simulation
(`CslibFrontier.Computability.Circuit.Boolean.UniformNC`), polynomial-time circuit evaluation
(`CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace`), and the space
hierarchy theorem (`DSPACE(log₂² n) ⊊ DSPACE(log₂³ n) ⊆ PolyL`) places `LogCFL` inside `P ∩ PolyL`
(`LogCFL_subset_P_inter_PolyL`) and strictly below `PolyL`, linear space, and `PSPACE`
(`LogCFL_ssubset_PolyL`, `LogCFL_ssubset_DSPACE_id`, `LogCFL_ssubset_PSPACE`).

## Construction overview

Given a finite-state, finite-stack-alphabet binary `AuxPDA` running in work space
`s(n) = c * (Nat.log2 n + 1)` and all-branches time `t(n) ≤ A * (n + 1) ^ D`:

* Bounded-space surface configurations of `M.withEmptyStackHalt` in `Turing.window (s n)` are
  packed into `Fin (S n)` via `Cslib.Radix.pack` over a polynomial radix
  `B n = (n + 2) + |Option (Option State)| + |Option StackSym| + 3 + 3 ^ (2 * s n + 1)`.
  Each work tape is a little-endian base-3 natural `< 3 ^ (2 * s n + 1)` whose cell at head
  position `p` is read and updated in `O(log n)` workspace via `3 ^ min p (2 * s n + 1)`.
* Height-preserving steps (`BoundedStayStep u v`) read at most one input bit `q_u`, realized by a
  single depth-1 De Morgan gate (`oneBitGate`). Matched push-pop steps
  (`BoundedPushPopStep u x y v`) read at most two input bits `(q_u, q_y)`, realized by a fixed
  6-gate, depth-3 De Morgan gadget (`twoBitGate`).
* `BalancedContraction.circuit` compiles the `R`-round balanced tree-contraction recurrence of
  `BalancedCircuit.lean` (`P(r, u, v)` and one-hole contexts `Q(r, u, v, x, y)`) into a fan-in-2
  De Morgan circuit using uniform reverse-heap binary `OR`-trees of `2 ^ Nat.size (S² + 2S)` leaves,
  achieving depth `≤ 3 + (R + 1) * (1 + Nat.size (S² + 2S)) = O((log n)²)` and exact equivalence
  with `balancedCircuit.Eval .output`.
* The unbounded fan-in counterpart replaces each reverse-heap `OR`-tree with a single unbounded
  `OR` gate, achieving depth `≤ 2 * R + 5 = O(log n)` (`AC 1`).

## Main definitions

* `Cslib.Circuits.Boolean.BalancedContraction.numGates`,
  `Cslib.Circuits.Boolean.BalancedContraction.depthBound`,
  `Cslib.Circuits.Boolean.BalancedContraction.circuit`: reusable fan-in-2 De Morgan balanced
  tree-contraction circuit builder over `Fin S` vertices and `R` contraction rounds.

## Main results

* `Cslib.Circuits.Boolean.BalancedContraction.size_circuit`,
  `Cslib.Circuits.Boolean.BalancedContraction.depth_circuit_le`,
  `Cslib.Circuits.Boolean.BalancedContraction.eval_circuit_eq_true_iff`: exact gate count,
  `O(R · log S)` depth bound, and equivalence with `balancedCircuit.Eval .output`.
* `Cslib.Circuits.Boolean.LogCFL_subset_AC_one`: **Non-uniform `LogCFL ⊆ AC¹`**
  (`AC 1` is non-uniform `AC¹/poly`; weakens [Venkateswaran1991]'s uniform `SAC¹` bound).
* `Cslib.Circuits.Boolean.LogCFL_subset_LUniformNC_two`: **`LogCFL ⊆ L`-uniform `NC²`**
  [Ruzzo1980], [Venkateswaran1991].
* `Cslib.Circuits.Boolean.LogCFL_subset_P_inter_PolyL`: **`LogCFL ⊆ P ∩ PolyL`**.
* `Cslib.Circuits.Boolean.LogCFL_ssubset_PolyL`: **`LogCFL ⊊ PolyL`**.
* `Cslib.Circuits.Boolean.LogCFL_ssubset_DSPACE_id`: **`LogCFL ⊊ DSPACE(n)`**.
* `Cslib.Circuits.Boolean.LogCFL_ssubset_PSPACE`: **`LogCFL ⊊ PSPACE`**.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.7][AroraBarak09]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [W. L. Ruzzo, *Tree-size bounded alternation*][Ruzzo1980]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free
  languages*][Sudborough1978]
* [H. Venkateswaran, *Properties that characterize LOGCFL*][Venkateswaran1991]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Boolean.MatrixSquaring Cslib.Complexity
  Cslib.Complexity.CircuitValue
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpace
  _root_.Turing.MultiTapeNTM.ConfigurationGraph
  _root_.Turing.AuxPDA.SurfaceRadix

/-! ### Reusable 1-bit / 2-bit De Morgan gadgets and reverse-heap OR-tree lemmas -/

section Gadgets

private theorem wf_const_gate {b : Bool} {k : ℕ} :
    ([] : List ℕ).length = signature.Arity (.const b) ∧ ∀ w ∈ ([] : List ℕ), w < k :=
  ⟨rfl, fun _ h => by cases h⟩

private theorem wf_unary_gate {op : Op} (har : signature.Arity op = 1) {w1 k : ℕ} (h1 : w1 < k) :
    [w1].length = signature.Arity op ∧ ∀ w ∈ [w1], w < k :=
  ⟨har.symm, fun _ hw => by simp only [List.mem_singleton] at hw; exact hw ▸ h1⟩

private theorem wf_bin_gate {op : Op} (har : signature.Arity op = 2) {w1 w2 k : ℕ}
    (h1 : w1 < k) (h2 : w2 < k) :
    [w1, w2].length = signature.Arity op ∧ ∀ w ∈ [w1, w2], w < k :=
  ⟨har.symm, fun _ hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption⟩

private theorem evalCode_getD_of_opMap {σ : Signature} (interp : Interpretation σ Bool)
    (opMap : Op → σ.Op) (har : ∀ op, σ.Arity (opMap op) = signature.Arity op)
    (hsem : ∀ (op : Op) (vs : Fin (σ.Arity (opMap op)) → Bool),
      interp (opMap op) vs = interpretation op fun a => vs (Fin.cast (har op).symm a))
    {n idx : ℕ} (x : BitString n) {gs : List (σ.Op × List ℕ)}
    (hwf : Program.IsCodeFrom σ n 0 gs) {op : Op} {ws : List ℕ}
    (hget : gs[idx]? = some (opMap op, ws)) :
    (evalCode interp false (List.ofFn x) gs).getD (n + idx) false =
      interpretation op fun a =>
        ws[a.val]?.elim false ((evalCode interp false (List.ofFn x) gs).getD · false) := by
  have hwf' : Program.IsCodeFrom σ (List.ofFn x).length 0 gs := by
    simpa only [List.length_ofFn] using hwf
  have hg := getD_evalCode interp false (List.ofFn x) hwf' hget
  rw [List.length_ofFn] at hg
  rw [hg, hsem]
  rfl

private theorem evalCode_input_getD {σ : Signature} (interp : Interpretation σ Bool)
    {n q : ℕ} (x : BitString n) (gs : List (σ.Op × List ℕ)) (hq : q < n) :
    (evalCode interp false (List.ofFn x) gs).getD q false = (List.ofFn x).getD q false :=
  getD_evalCode_of_lt interp false (List.ofFn x) gs (by simpa only [List.length_ofFn])

private theorem list_ofFn_getD_ge {n q : ℕ} (x : BitString n) (hq : ¬ q < n) :
    (List.ofFn x).getD q false = false :=
  List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)

/-- Single depth-1 De Morgan gate evaluating `if w.getD q false then f1 else f0` on `n` inputs. -/
private def oneBitGate (n q : ℕ) (f0 f1 : Bool) : Op × List ℕ :=
  if f0 then
    if f1 then (.const true, [])
    else if q < n then (.not, [q]) else (.const true, [])
  else
    if f1 then
      if q < n then (.or, [q, q]) else (.const false, [])
    else (.const false, [])

private theorem oneBitGate_wf (n q : ℕ) (f0 f1 : Bool) :
    (oneBitGate n q f0 f1).2.length = signature.Arity (oneBitGate n q f0 f1).1 ∧
      ∀ w ∈ (oneBitGate n q f0 f1).2, w < n := by
  unfold oneBitGate
  cases f0 <;> cases f1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact wf_const_gate (b := false)
  · split_ifs with hq
    · exact wf_bin_gate (op := .or) rfl hq hq
    · exact wf_const_gate (b := false)
  · split_ifs with hq
    · exact wf_unary_gate (op := .not) rfl hq
    · exact wf_const_gate (b := true)
  · exact wf_const_gate (b := true)

private theorem eval_oneBitGate_gen {σ : Signature} (interp : Interpretation σ Bool)
    (opMap : Op → σ.Op) (har : ∀ op, σ.Arity (opMap op) = signature.Arity op)
    (hsem : ∀ (op : Op) (vs : Fin (σ.Arity (opMap op)) → Bool),
      interp (opMap op) vs = interpretation op fun a => vs (Fin.cast (har op).symm a))
    {n q : ℕ} {f0 f1 : Bool} (x : BitString n) {gs : List (σ.Op × List ℕ)}
    (hwf : Program.IsCodeFrom σ n 0 gs) {idx : ℕ}
    (hget : gs[idx]? = some (opMap (oneBitGate n q f0 f1).1, (oneBitGate n q f0 f1).2)) :
    (evalCode interp false (List.ofFn x) gs).getD (n + idx) false =
      if (List.ofFn x).getD q false then f1 else f0 := by
  unfold oneBitGate at hget
  cases f0 <;> cases f1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hget
  · rw [evalCode_getD_of_opMap interp opMap har hsem x hwf hget]
    cases (List.ofFn x).getD q false <;> rfl
  · by_cases hq : q < n
    · simp only [hq, ↓reduceIte] at hget
      rw [evalCode_getD_of_opMap interp opMap har hsem x hwf hget]
      change ((evalCode interp false (List.ofFn x) gs).getD q false ||
        (evalCode interp false (List.ofFn x) gs).getD q false) = _
      rw [evalCode_input_getD interp x gs hq, Bool.or_self]
      cases (List.ofFn x).getD q false <;> rfl
    · simp only [hq, ↓reduceIte] at hget
      rw [evalCode_getD_of_opMap interp opMap har hsem x hwf hget, list_ofFn_getD_ge x hq]; rfl
  · by_cases hq : q < n
    · simp only [hq, ↓reduceIte] at hget
      rw [evalCode_getD_of_opMap interp opMap har hsem x hwf hget]
      change (!(evalCode interp false (List.ofFn x) gs).getD q false) = _
      rw [evalCode_input_getD interp x gs hq]
      cases (List.ofFn x).getD q false <;> rfl
    · simp only [hq, ↓reduceIte] at hget
      rw [evalCode_getD_of_opMap interp opMap har hsem x hwf hget, list_ofFn_getD_ge x hq]; rfl
  · rw [evalCode_getD_of_opMap interp opMap har hsem x hwf hget]
    cases (List.ofFn x).getD q false <;> rfl

private theorem eval_oneBitGate {n q : ℕ} {f0 f1 : Bool} (x : BitString n)
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs) {idx : ℕ}
    (hget : gs[idx]? = some (oneBitGate n q f0 f1)) :
    (evalCode interpretation false (List.ofFn x) gs).getD (n + idx) false =
      if (List.ofFn x).getD q false then f1 else f0 :=
  eval_oneBitGate_gen interpretation id (fun _ => rfl) (fun _ _ => rfl) x hwf hget

/-- Fixed 6-gate, depth-3 De Morgan gadget at gate offset `base` computing the 2-bit truth table
`(f00, f01, f10, f11)` on inputs `(w.getD q1 false, w.getD q2 false)`. Output sits at `base + 5`. -/
private def twoBitGate (n base q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) (off : ℕ) : Op × List ℕ :=
  if off = 0 then oneBitGate n q2 f00 f01
  else if off = 1 then oneBitGate n q2 f10 f11
  else if off = 2 then if q1 < n then (.not, [q1]) else (.const true, [])
  else if off = 3 then (.and, [n + base + 2, n + base + 0])
  else if off = 4 then if q1 < n then (.and, [q1, n + base + 1]) else (.const false, [])
  else (.or, [n + base + 3, n + base + 4])

private theorem twoBitGate_wf (n base q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) {off : ℕ}
    (hoff : off < 6) :
    (twoBitGate n base q1 q2 f00 f01 f10 f11 off).2.length =
        signature.Arity (twoBitGate n base q1 q2 f00 f01 f10 f11 off).1 ∧
      ∀ w ∈ (twoBitGate n base q1 q2 f00 f01 f10 f11 off).2, w < n + (base + off) := by
  unfold twoBitGate
  match off with
  | 0 =>
    simp only [↓reduceIte]
    obtain ⟨hl, hw⟩ := oneBitGate_wf n q2 f00 f01
    exact ⟨hl, fun w h => (hw w h).trans_le (by omega)⟩
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte]
    obtain ⟨hl, hw⟩ := oneBitGate_wf n q2 f10 f11
    exact ⟨hl, fun w h => (hw w h).trans_le (by omega)⟩
  | 2 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    split_ifs with hq
    · exact wf_unary_gate (op := .not) rfl (by omega)
    · exact wf_const_gate (b := true)
  | 3 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    exact wf_bin_gate (op := .and) rfl (by omega) (by omega)
  | 4 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    split_ifs with hq
    · exact wf_bin_gate (op := .and) rfl (by omega) (by omega)
    · exact wf_const_gate (b := false)
  | 5 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    exact wf_bin_gate (op := .or) rfl (by omega) (by omega)

private theorem wireDepthsCode_step_le {σ : Signature} {n idx D : ℕ}
    {gs : List (σ.Op × List ℕ)} {g : σ.Op × List ℕ}
    (hwf : Program.IsCodeFrom σ n 0 gs) (hget : gs[idx]? = some g)
    (hargs : ∀ a : Fin (σ.Arity g.1),
      (g.2[a.val]?.elim 0
        ((evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) gs).getD · 0)) ≤ D) :
    (evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) gs).getD (n + idx) 0 ≤
      D + 1 := by
  have hwf' : Program.IsCodeFrom σ (List.replicate n 0).length 0 gs := by
    simpa only [List.length_replicate] using hwf
  have hg := getD_evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) hwf' hget
  rw [List.length_replicate] at hg
  rw [hg]
  simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
  exact Nat.add_le_add_right (Finset.sup_le fun a _ => hargs a) 1

private theorem wireDepthsCode_input {σ : Signature} {n w : ℕ} {gs : List (σ.Op × List ℕ)}
    (hw : w < n) :
    (evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) gs).getD w 0 = 0 := by
  rw [getD_evalCode_of_lt _ _ _ _ (by simpa only [List.length_replicate] using hw)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hw, ↓reduceIte, Option.getD_some]

private theorem wireDepthsCode_binary_le {n idx w1 w2 d : ℕ} {op : Op} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (har : signature.Arity op = 2)
    (hget : gs[idx]? = some (op, [w1, w2]))
    (h1 : (wireDepthsCode n gs).getD w1 0 ≤ d) (h2 : (wireDepthsCode n gs).getD w2 0 ≤ d) :
    (wireDepthsCode n gs).getD (n + idx) 0 ≤ d + 1 := by
  refine wireDepthsCode_step_le hwf hget fun a => ?_
  have ha : a.val < 2 := har ▸ a.isLt
  match a with
  | ⟨0, _⟩ => exact h1
  | ⟨1, _⟩ => exact h2

private theorem wireDepthsCode_const_le {n idx d : ℕ} {b : Bool} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hget : gs[idx]? = some (.const b, []))
    (hd : 1 ≤ d) :
    (wireDepthsCode n gs).getD (n + idx) 0 ≤ d :=
  (wireDepthsCode_step_le (D := 0) hwf hget fun a => Fin.elim0 a).trans hd

private theorem depth_oneBitGate_gen_le {σ : Signature} (opMap : Op → σ.Op)
    {n q idx : ℕ} {f0 f1 : Bool} {gs : List (σ.Op × List ℕ)}
    (hwf : Program.IsCodeFrom σ n 0 gs)
    (hget : gs[idx]? = some (opMap (oneBitGate n q f0 f1).1, (oneBitGate n q f0 f1).2)) :
    (evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) gs).getD (n + idx) 0 ≤ 1 :=
  wireDepthsCode_step_le (D := 0) hwf hget fun a => by
    rcases ha : (oneBitGate n q f0 f1).2[a.val]? with _ | w
    · exact le_rfl
    · exact (wireDepthsCode_input ((oneBitGate_wf n q f0 f1).2 w (List.mem_of_getElem? ha))).le

private theorem depth_twoBitGate_gen_le {σ : Signature} (opMap : Op → σ.Op)
    {n base q1 q2 : ℕ} {f00 f01 f10 f11 : Bool} {gs : List (σ.Op × List ℕ)}
    (hwf : Program.IsCodeFrom σ n 0 gs)
    (hget : ∀ off < 6, gs[base + off]? =
      some (opMap (twoBitGate n base q1 q2 f00 f01 f10 f11 off).1,
        (twoBitGate n base q1 q2 f00 f01 f10 f11 off).2)) :
    (evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) gs).getD
        (n + (base + 5)) 0 ≤ 3 := by
  set wd := evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) gs
  have hbin {idx w1 w2 d : ℕ} {op : Op} (hg : gs[idx]? = some (opMap op, [w1, w2]))
      (hw1 : wd.getD w1 0 ≤ d) (hw2 : wd.getD w2 0 ≤ d) : wd.getD (n + idx) 0 ≤ d + 1 :=
    wireDepthsCode_step_le hwf hg fun ⟨k, _⟩ => by
      rcases k with _ | _ | k
      · exact hw1
      · exact hw2
      · exact Nat.zero_le _
  have hconst {idx d : ℕ} {b : Bool} (hg : gs[idx]? = some (opMap (.const b), [])) (hd : 1 ≤ d) :
      wd.getD (n + idx) 0 ≤ d :=
    (wireDepthsCode_step_le (D := 0) hwf hg fun _ => Nat.zero_le _).trans hd
  have h0 : wd.getD (n + (base + 0)) 0 ≤ 1 := depth_oneBitGate_gen_le opMap hwf (hget 0 (by decide))
  have h1 : wd.getD (n + (base + 1)) 0 ≤ 1 := depth_oneBitGate_gen_le opMap hwf (hget 1 (by decide))
  have h2 : wd.getD (n + (base + 2)) 0 ≤ 1 := by
    have h2g := hget 2 (by decide)
    unfold twoBitGate at h2g
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h2g
    by_cases hq : q1 < n
    · simp only [hq, ↓reduceIte] at h2g
      exact wireDepthsCode_step_le (D := 0) hwf h2g fun ⟨k, _⟩ => by
        rcases k with _ | k
        · exact (wireDepthsCode_input hq).le
        · exact Nat.zero_le _
    · simp only [hq, ↓reduceIte] at h2g
      exact hconst h2g le_rfl
  have h3 : wd.getD (n + (base + 3)) 0 ≤ 2 :=
    hbin (op := .and) (hget 3 (by decide))
      (by simpa only [Nat.add_assoc] using h2) (by simpa only [Nat.add_assoc] using h0)
  have h4 : wd.getD (n + (base + 4)) 0 ≤ 2 := by
    have h4g := hget 4 (by decide)
    unfold twoBitGate at h4g
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at h4g
    by_cases hq : q1 < n
    · simp only [hq, ↓reduceIte] at h4g
      exact hbin (op := .and) h4g ((wireDepthsCode_input hq).le.trans (by decide))
        (by simpa only [Nat.add_assoc] using h1)
    · simp only [hq, ↓reduceIte] at h4g
      exact hconst h4g (by decide)
  exact hbin (op := .or) (hget 5 (by decide))
    (by simpa only [Nat.add_assoc] using h3) (by simpa only [Nat.add_assoc] using h4)

private theorem depth_oneBitGate_le {n q : ℕ} {f0 f1 : Bool} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) {idx : ℕ}
    (hget : gs[idx]? = some (oneBitGate n q f0 f1)) :
    (wireDepthsCode n gs).getD (n + idx) 0 ≤ 1 :=
  depth_oneBitGate_gen_le id hwf hget

private theorem depth_twoBitGate_le {n base q1 q2 : ℕ} {f00 f01 f10 f11 : Bool}
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hget : ∀ off < 6, gs[base + off]? = some (twoBitGate n base q1 q2 f00 f01 f10 f11 off)) :
    (wireDepthsCode n gs).getD (n + (base + 5)) 0 ≤ 3 :=
  depth_twoBitGate_gen_le id hwf hget

private theorem eval_twoBitGate_gen {σ : Signature} (interp : Interpretation σ Bool)
    (opMap : Op → σ.Op) (har : ∀ op, σ.Arity (opMap op) = signature.Arity op)
    (hsem : ∀ (op : Op) (vs : Fin (σ.Arity (opMap op)) → Bool),
      interp (opMap op) vs = interpretation op fun a => vs (Fin.cast (har op).symm a))
    {n base q1 q2 : ℕ} {f00 f01 f10 f11 : Bool} (x : BitString n)
    {gs : List (σ.Op × List ℕ)} (hwf : Program.IsCodeFrom σ n 0 gs)
    (hget : ∀ off < 6, gs[base + off]? =
      some (opMap (twoBitGate n base q1 q2 f00 f01 f10 f11 off).1,
        (twoBitGate n base q1 q2 f00 f01 f10 f11 off).2)) :
    (evalCode interp false (List.ofFn x) gs).getD (n + (base + 5)) false =
      if (List.ofFn x).getD q1 false then
        (if (List.ofFn x).getD q2 false then f11 else f10)
      else
        (if (List.ofFn x).getD q2 false then f01 else f00) := by
  set ev := evalCode interp false (List.ofFn x) gs
  have h0 : ev.getD (n + (base + 0)) false = if (List.ofFn x).getD q2 false then f01 else f00 :=
    eval_oneBitGate_gen interp opMap har hsem x hwf (hget 0 (by decide))
  have h1 : ev.getD (n + (base + 1)) false = if (List.ofFn x).getD q2 false then f11 else f10 :=
    eval_oneBitGate_gen interp opMap har hsem x hwf (hget 1 (by decide))
  have h2 : ev.getD (n + (base + 2)) false = !((List.ofFn x).getD q1 false) := by
    have h2g := hget 2 (by decide)
    unfold twoBitGate at h2g
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h2g
    by_cases hq : q1 < n
    · simp only [hq, ↓reduceIte] at h2g
      rw [evalCode_getD_of_opMap interp opMap har hsem x hwf h2g]
      change (!(ev.getD q1 false)) = _
      rw [evalCode_input_getD interp x gs hq]
    · simp only [hq, ↓reduceIte] at h2g
      rw [evalCode_getD_of_opMap interp opMap har hsem x hwf h2g, list_ofFn_getD_ge x hq]; rfl
  have h3 : ev.getD (n + (base + 3)) false =
      (!((List.ofFn x).getD q1 false) && if (List.ofFn x).getD q2 false then f01 else f00) := by
    have h3g : gs[base + 3]? = some (opMap .and, [n + base + 2, n + base + 0]) := hget 3 (by decide)
    rw [evalCode_getD_of_opMap interp opMap har hsem x hwf h3g]
    change (ev.getD (n + base + 2) false && ev.getD (n + base + 0) false) = _
    rw [Nat.add_assoc, Nat.add_assoc, h2, h0]
  have h4 : ev.getD (n + (base + 4)) false =
      ((List.ofFn x).getD q1 false && if (List.ofFn x).getD q2 false then f11 else f10) := by
    have h4g := hget 4 (by decide)
    unfold twoBitGate at h4g
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at h4g
    by_cases hq : q1 < n
    · simp only [hq, ↓reduceIte] at h4g
      rw [evalCode_getD_of_opMap interp opMap har hsem x hwf h4g]
      change (ev.getD q1 false && ev.getD (n + base + 1) false) = _
      rw [evalCode_input_getD interp x gs hq, Nat.add_assoc, h1]
    · simp only [hq, ↓reduceIte] at h4g
      rw [evalCode_getD_of_opMap interp opMap har hsem x hwf h4g, list_ofFn_getD_ge x hq]; rfl
  have h5g : gs[base + 5]? = some (opMap .or, [n + base + 3, n + base + 4]) := hget 5 (by decide)
  rw [evalCode_getD_of_opMap interp opMap har hsem x hwf h5g]
  change (ev.getD (n + base + 3) false || ev.getD (n + base + 4) false) = _
  rw [Nat.add_assoc, Nat.add_assoc, h3, h4]
  cases (List.ofFn x).getD q1 false <;> simp

private theorem eval_twoBitGate {n base q1 q2 : ℕ} {f00 f01 f10 f11 : Bool} (x : BitString n)
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hget : ∀ off < 6, gs[base + off]? = some (twoBitGate n base q1 q2 f00 f01 f10 f11 off)) :
    (evalCode interpretation false (List.ofFn x) gs).getD (n + (base + 5)) false =
      if (List.ofFn x).getD q1 false then
        (if (List.ofFn x).getD q2 false then f11 else f10)
      else
        (if (List.ofFn x).getD q2 false then f01 else f00) :=
  eval_twoBitGate_gen interpretation id (fun _ => rfl) (fun _ _ => rfl) x hwf hget

/-- Generic depth bound for any reverse-heap binary `OR`-tree of `2 ^ h` leaves embedded at gate
offset `base` inside a well-formed De Morgan gate list `gs`. -/
private theorem depth_rheapOrTree_le {n h base D₀ : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hleaf : ∀ j < 2 ^ h, (wireDepthsCode n gs).getD (n + (base + j)) 0 ≤ D₀)
    (hnode : ∀ j, 2 ^ h ≤ j → j < 2 * 2 ^ h - 1 →
      gs[base + j]? = some (.or, [n + base + 2 * (j - 2 ^ h), n + base + 2 * (j - 2 ^ h) + 1])) :
    (wireDepthsCode n gs).getD (n + (base + (2 * 2 ^ h - 2))) 0 ≤ D₀ + h := by
  have hmain : ∀ lvl ≤ h, ∀ j < 2 * 2 ^ h - 2 ^ (h - lvl),
      (wireDepthsCode n gs).getD (n + (base + j)) 0 ≤ D₀ + lvl := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro j hj
      have hjP : j < 2 ^ h := by rw [Nat.sub_zero] at hj; omega
      simpa only [Nat.add_zero] using hleaf j hjP
    | succ lvl ih =>
      intro j hj
      by_cases hjP : j < 2 ^ h
      · exact (hleaf j hjP).trans (Nat.le_add_right _ _)
      · have hge : 2 ^ h ≤ j := Nat.not_lt.mp hjP
        have hpos : 1 ≤ 2 ^ (h - (lvl + 1)) := Nat.one_le_two_pow
        have hsub : 2 ^ (h - lvl) = 2 * 2 ^ (h - (lvl + 1)) := by
          rw [show h - lvl = h - (lvl + 1) + 1 by omega, pow_succ']
        have hc1 := ih (Nat.le_of_succ_le hlvl) (2 * (j - 2 ^ h)) (by omega)
        have hc2 := ih (Nat.le_of_succ_le hlvl) (2 * (j - 2 ^ h) + 1) (by omega)
        rw [← Nat.add_assoc] at hc1 hc2
        simpa only [Nat.add_assoc] using
          wireDepthsCode_binary_le hwf rfl (hnode j hge (by omega)) hc1 hc2
  have hp : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  exact hmain h le_rfl (2 * 2 ^ h - 2) (by rw [Nat.sub_self, pow_zero]; omega)

/-- Generic evaluation characterization for any reverse-heap binary `OR`-tree of `2 ^ h` leaves
embedded at gate offset `base` inside a well-formed De Morgan gate list `gs`. -/
private theorem eval_rheapOrTree_eq_true_iff {n h base : ℕ} (x : BitString n)
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    {P : ℕ → Prop}
    (hleaf : ∀ j < 2 ^ h,
      (evalCode interpretation false (List.ofFn x) gs).getD (n + (base + j)) false = true ↔ P j)
    (hnode : ∀ j, 2 ^ h ≤ j → j < 2 * 2 ^ h - 1 →
      gs[base + j]? = some (.or, [n + base + 2 * (j - 2 ^ h), n + base + 2 * (j - 2 ^ h) + 1])) :
    (evalCode interpretation false (List.ofFn x) gs).getD (n + (base + (2 * 2 ^ h - 2))) false =
        true ↔
      ∃ j < 2 ^ h, P j := by
  have hwf' : Program.IsCodeFrom signature (List.ofFn x).length 0 gs := by
    simpa only [List.length_ofFn] using hwf
  have hmain : ∀ lvl ≤ h, ∀ q < 2 ^ (h - lvl),
      (evalCode interpretation false (List.ofFn x) gs).getD
          (n + (base + revHeapNode h lvl q)) false = true ↔
        ∃ j < 2 ^ h, q * 2 ^ lvl ≤ j ∧ j < (q + 1) * 2 ^ lvl ∧ P j := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq
      have hqP : q < 2 ^ h := by simpa only [Nat.sub_zero] using hq
      rw [revHeapNode_zero, hleaf q hqP]
      constructor
      · intro hp
        exact ⟨q, hqP, by simp, by simp, hp⟩
      · rintro ⟨j, -, hlo, hhi, hp⟩
        simp only [pow_zero, mul_one] at hlo hhi
        exact (show j = q by omega) ▸ hp
    | succ lvl ih =>
      intro q hq
      have hge := revHeapNode_succ_ge hlvl (q := q)
      have hlt := revHeapNode_lt hlvl hq
      have hget := getD_evalCode interpretation false (List.ofFn x) hwf' (hnode _ hge hlt)
      rw [List.length_ofFn] at hget
      rw [hget]
      change ((evalCode interpretation false (List.ofFn x) gs).getD
            (n + base + 2 * (revHeapNode h (lvl + 1) q - 2 ^ h)) false ||
          (evalCode interpretation false (List.ofFn x) gs).getD
            (n + base + 2 * (revHeapNode h (lvl + 1) q - 2 ^ h) + 1) false) = true ↔ _
      rw [Bool.or_eq_true, two_mul_revHeapNode_succ_sub hlvl]
      have hsucc :
          revHeapNode h lvl (2 * q) + 1 = revHeapNode h lvl (2 * q + 1) :=
        revHeapNode_add_one _ _ _
      have hq2 : 2 * q + 1 < 2 ^ (h - lvl) := by
        rw [show h - lvl = h - (lvl + 1) + 1 by omega, pow_succ']
        omega
      have ha1 : n + base + revHeapNode h lvl (2 * q) =
          n + (base + revHeapNode h lvl (2 * q)) := by omega
      have ha2 : n + base + revHeapNode h lvl (2 * q) + 1 =
          n + (base + revHeapNode h lvl (2 * q + 1)) := by omega
      rw [ha2, ha1,
        ih (Nat.le_of_succ_le hlvl) (2 * q) (by omega),
        ih (Nat.le_of_succ_le hlvl) (2 * q + 1) hq2]
      have hpow : 2 ^ (lvl + 1) = 2 * 2 ^ lvl := pow_succ' _ _
      constructor
      · rintro (⟨j, hj, hlo, hhi, hp⟩ | ⟨j, hj, hlo, hhi, hp⟩) <;>
          exact ⟨j, hj, by
            rw [hpow]
            nlinarith, by
            rw [hpow]
            nlinarith, hp⟩
      · rintro ⟨j, hj, hlo, hhi, hp⟩
        by_cases hmid : j < (2 * q + 1) * 2 ^ lvl
        · exact Or.inl ⟨j, hj, by
            rw [hpow] at hlo
            nlinarith, hmid, hp⟩
        · exact Or.inr ⟨j, hj, Nat.not_lt.mp hmid, by
            rw [hpow] at hhi
            nlinarith, hp⟩
  rw [← revHeapNode_top_eq h, hmain h le_rfl 0 (by simp)]
  constructor
  · rintro ⟨j, hj, -, -, hp⟩
    exact ⟨j, hj, hp⟩
  · rintro ⟨j, hj, hp⟩
    exact ⟨j, hj, by simp, by simp [hj], hp⟩

end Gadgets

/-! ### Reusable fan-in-2 De Morgan balanced tree-contraction circuit (`BalancedContraction`) -/

namespace BalancedContraction

/-- Number of clauses in each `Q`-round disjunction (`S² + 2S`). -/
@[expose] def maxFanIn (S : ℕ) : ℕ := S * S + 2 * S

/-- Binary height `Nat.size (S² + 2S)` of each uniform reverse-heap `OR`-tree. -/
@[expose] def treeHeight (S : ℕ) : ℕ := Nat.size (maxFanIn S)

/-- Padded leaf count `2 ^ treeHeight S` (`S² + 2S < treeLeaves S ≤ 2 * (S² + 2S)`). -/
@[expose] def treeLeaves (S : ℕ) : ℕ := 2 ^ treeHeight S

/-- Gate count `2 * treeLeaves S - 1` of one reverse-heap `OR`-tree. -/
@[expose] def treeSize (S : ℕ) : ℕ := 2 * treeLeaves S - 1

/-- Base-layer gate count (`S²` gates for `P₀` plus `6 * S⁴` gates for `Q₀`). -/
@[expose] def baseSize (S : ℕ) : ℕ := S * S + 6 * ((S * S) * (S * S))

/-- Gate count for all `P`-trees in one contraction round. -/
@[expose] def roundPSize (S : ℕ) : ℕ := S * S * treeSize S

/-- Gate count for all `Q`-trees in one contraction round. -/
@[expose] def roundQSize (S : ℕ) : ℕ := (S * S) * (S * S) * treeSize S

/-- Total gates per contraction round. -/
@[expose] def roundSize (S : ℕ) : ℕ := roundPSize S + roundQSize S

/-- Starting gate index of the final output `OR`-tree. -/
@[expose] def outOffset (S R : ℕ) : ℕ := baseSize S + R * roundSize S

/-- Total number of gates in the fan-in-2 balanced tree-contraction circuit. -/
@[expose] def numGates (S R : ℕ) : ℕ := outOffset S R + treeSize S

/-- Explicit upper bound `3 + (R + 1) * (1 + treeHeight S)` on circuit depth. -/
@[expose] def depthBound (S R : ℕ) : ℕ := 3 + (R + 1) * (1 + treeHeight S)

/-- Flat index `((u * S + v) * S + x) * S + y` of a quadruple `(u, v, x, y) ∈ (Fin S)⁴`. -/
@[expose] def quadIdx (S u v x y : ℕ) : ℕ := ((u * S + v) * S + x) * S + y

/-- Zero-based gate index for `P(r, u, v)`. -/
@[expose] def pGateIdx (S r u v : ℕ) : ℕ :=
  if r = 0 then u * S + v
  else baseSize S + (r - 1) * roundSize S + (u * S + v) * treeSize S + (treeSize S - 1)

/-- Zero-based gate index for `Q(r, u, v, x, y)`. -/
@[expose] def qGateIdx (S r u v x y : ℕ) : ℕ :=
  if r = 0 then S * S + quadIdx S u v x y * 6 + 5
  else baseSize S + (r - 1) * roundSize S + roundPSize S +
    quadIdx S u v x y * treeSize S + (treeSize S - 1)

/-- Wire number for `P(r, u, v)` on `n` inputs. -/
@[expose] def pWire (n S r u v : ℕ) : ℕ := n + pGateIdx S r u v

/-- Wire number for `Q(r, u, v, x, y)` on `n` inputs. -/
@[expose] def qWire (n S r u v x y : ℕ) : ℕ := n + qGateIdx S r u v x y

/-- Designated output wire number of the circuit. -/
@[expose] def outWire (n S R : ℕ) : ℕ := n + outOffset S R + (treeSize S - 1)

private theorem lt_treeLeaves (S : ℕ) : maxFanIn S < treeLeaves S :=
  Nat.lt_size_self (maxFanIn S)

private theorem treeLeaves_le_two_mul {S : ℕ} (hS : 1 ≤ S) :
    treeLeaves S ≤ 2 * maxFanIn S := by
  have hm : 1 ≤ maxFanIn S := by dsimp only [maxFanIn]; nlinarith
  have hh : 1 ≤ treeHeight S := Nat.size_pos.mpr hm
  have hpred : 2 ^ (treeHeight S - 1) ≤ maxFanIn S := by
    by_contra hlt
    push Not at hlt
    have hle : Nat.size (maxFanIn S) ≤ treeHeight S - 1 := Nat.size_le.mpr hlt
    dsimp only [treeHeight] at hle hh
    omega
  calc treeLeaves S = 2 ^ (treeHeight S - 1 + 1) := by
        rw [treeLeaves, Nat.sub_add_cancel hh]
    _ = 2 * 2 ^ (treeHeight S - 1) := pow_succ' _ _
    _ ≤ 2 * maxFanIn S := Nat.mul_le_mul_left 2 hpred

private theorem two_le_treeLeaves {S : ℕ} (hS : 1 ≤ S) : 2 ≤ treeLeaves S := by
  have h := lt_treeLeaves S
  dsimp only [maxFanIn] at h
  nlinarith

private theorem treeSize_pos {S : ℕ} (hS : 1 ≤ S) : 1 ≤ treeSize S := by
  have := two_le_treeLeaves hS
  dsimp only [treeSize]
  omega

private theorem roundSize_pos {S : ℕ} (hS : 1 ≤ S) : 1 ≤ roundSize S := by
  have ht := treeSize_pos hS
  dsimp only [roundSize, roundPSize]
  nlinarith

private theorem quadIdx_lt {S u v x y : ℕ} (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    quadIdx S u v x y < (S * S) * (S * S) := by
  have h1 : u * S + v < S * S := by nlinarith
  have h2 : (u * S + v) * S + x < (S * S) * S := by nlinarith
  dsimp only [quadIdx]
  nlinarith

private theorem quadIdx_decomp_lt {S q : ℕ} (hS : 1 ≤ S) (hq : q < (S * S) * (S * S)) :
    q % S < S ∧ (q / S) % S < S ∧ ((q / S) / S) % S < S ∧ ((q / S) / S) / S < S := by
  have h1 : q / S < (S * S) * S :=
    Nat.div_lt_of_lt_mul (by rwa [show S * ((S * S) * S) = (S * S) * (S * S) by ring])
  have h2 : (q / S) / S < S * S := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using h1)
  exact ⟨Nat.mod_lt _ hS, Nat.mod_lt _ hS, Nat.mod_lt _ hS, Nat.div_lt_of_lt_mul h2⟩

private theorem quadIdx_decode {S u v x y : ℕ} (hu : u < S) (hv : v < S) (hx : x < S)
    (hy : y < S) :
    let q := quadIdx S u v x y
    q % S = y ∧ (q / S) % S = x ∧ ((q / S) / S) % S = v ∧ ((q / S) / S) / S = u := by
  have _ := hu
  dsimp only [quadIdx]
  rw [Nat.mul_add_mod_of_lt hy, Nat.mul_add_div_of_lt _ hy, Nat.mul_add_mod_of_lt hx,
    Nat.mul_add_div_of_lt _ hx, Nat.mul_add_mod_of_lt hv, Nat.mul_add_div_of_lt _ hv]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem mul_treeSize_add_lt {S k limit : ℕ} (hS : 1 ≤ S) (hk : k < limit) :
    k * treeSize S + (treeSize S - 1) < limit * treeSize S := by
  have hts := treeSize_pos hS
  have h1 := Nat.mul_le_mul_right (treeSize S) hk
  rw [Nat.succ_mul] at h1
  omega

private theorem pGateIdx_lt_round {S r u v : ℕ} (hS : 1 ≤ S) (hu : u < S) (hv : v < S) :
    pGateIdx S r u v < baseSize S + r * roundSize S := by
  cases r with
  | zero =>
    simp only [pGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero, baseSize]
    nlinarith
  | succ r =>
    simp only [pGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hm := mul_treeSize_add_lt hS (show u * S + v < S * S by nlinarith)
    have hr : (r + 1) * roundSize S = r * roundSize S + roundSize S := by
      rw [Nat.add_mul, Nat.one_mul]
    dsimp only [roundSize, roundPSize] at hr ⊢; omega

private theorem qGateIdx_lt_round {S r u v x y : ℕ} (hS : 1 ≤ S)
    (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    qGateIdx S r u v x y < baseSize S + r * roundSize S := by
  have hq := quadIdx_lt hu hv hx hy
  cases r with
  | zero =>
    simp only [qGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero, baseSize]
    omega
  | succ r =>
    simp only [qGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hm := mul_treeSize_add_lt hS hq
    have hr : (r + 1) * roundSize S = r * roundSize S + roundSize S := by
      rw [Nat.add_mul, Nat.one_mul]
    dsimp only [roundSize, roundQSize] at hr ⊢; omega

/-- Specification of the base `P₀`, base `Q₀`, start vertex, and accepting-vertex predicate for a
balanced tree-contraction circuit on `n` input bits and `S` vertices. -/
structure Spec where
  /-- Input bit index read by base `P(0, u, v)`. -/
  pQuery : ℕ → ℕ → ℕ
  /-- Truth table of base `P(0, u, v)` as a function of the single bit `x[pQuery u v]`. -/
  pTruth : ℕ → ℕ → Bool → Bool
  /-- First input bit index read by base `Q(0, u, v, x, y)`. -/
  qQuery1 : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Second input bit index read by base `Q(0, u, v, x, y)`. -/
  qQuery2 : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Truth table of base `Q(0, u, v, x, y)` as a function of `(x[qQuery1], x[qQuery2])`. -/
  qTruth : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool
  /-- Start vertex index `< S`. -/
  start : ℕ
  /-- Accepting-vertex predicate on `0 ≤ v < S`. -/
  accept : ℕ → Bool

/-- Closed-form fan-in-2 De Morgan gate at zero-based index `i` of the `R`-round balanced
contraction circuit on `n` inputs and `S` vertices. -/
def gateCode (n S R : ℕ) (sp : Spec) (i : ℕ) : Op × List ℕ :=
  if i < S * S then
    let u := i / S
    let v := i % S
    oneBitGate n (sp.pQuery u v) (sp.pTruth u v false) (sp.pTruth u v true)
  else if i < baseSize S then
    let i' := i - S * S
    let qIdx := i' / 6
    let off := i' % 6
    let base := S * S + qIdx * 6
    let y := qIdx % S
    let q1 := qIdx / S
    let x := q1 % S
    let q2 := q1 / S
    let v := q2 % S
    let u := q2 / S
    twoBitGate n base (sp.qQuery1 u v x y) (sp.qQuery2 u v x y)
      (sp.qTruth u v x y false false) (sp.qTruth u v x y false true)
      (sp.qTruth u v x y true false) (sp.qTruth u v x y true true) off
  else if i < outOffset S R then
    let i' := i - baseSize S
    let r := i' / roundSize S
    let rem := i' % roundSize S
    if rem < roundPSize S then
      let pairIdx := rem / treeSize S
      let j := rem % treeSize S
      let u := pairIdx / S
      let v := pairIdx % S
      if j < treeLeaves S then
        if j < S * S then
          (.and, [qWire n S r u v (j / S) (j % S), pWire n S r (j / S) (j % S)])
        else
          (.const false, [])
      else
        let m := j - treeLeaves S
        let base := n + baseSize S + r * roundSize S + pairIdx * treeSize S
        (.or, [base + 2 * m, base + 2 * m + 1])
    else
      let remQ := rem - roundPSize S
      let qIdx := remQ / treeSize S
      let j := remQ % treeSize S
      let y := qIdx % S
      let q1 := qIdx / S
      let x := q1 % S
      let q2 := q1 / S
      let v := q2 % S
      let u := q2 / S
      if j < treeLeaves S then
        if j < S * S then
          (.and, [qWire n S r u v (j / S) (j % S), qWire n S r (j / S) (j % S) x y])
        else if j < S * S + S then
          let w := j - S * S
          (.and, [pWire n S r u w, qWire n S r w v x y])
        else if j < S * S + 2 * S then
          let w := j - (S * S + S)
          (.and, [qWire n S r u w x y, pWire n S r w v])
        else
          (.const false, [])
      else
        let m := j - treeLeaves S
        let base := n + baseSize S + r * roundSize S + roundPSize S + qIdx * treeSize S
        (.or, [base + 2 * m, base + 2 * m + 1])
  else
    let j := i - outOffset S R
    if j < treeLeaves S then
      if j < S then
        if sp.accept j then (.or, [pWire n S R sp.start j, pWire n S R sp.start j])
        else (.const false, [])
      else (.const false, [])
    else
      let m := j - treeLeaves S
      let base := n + outOffset S R
      (.or, [base + 2 * m, base + 2 * m + 1])

/-- Full gate list of the fan-in-2 balanced tree-contraction circuit. -/
@[expose] def gates (n S R : ℕ) (sp : Spec) : List (Op × List ℕ) :=
  (List.range (numGates S R)).map (gateCode n S R sp)

@[simp] theorem length_gates (n S R : ℕ) (sp : Spec) :
    (gates n S R sp).length = numGates S R := by
  simp only [gates, List.length_map, List.length_range]

private theorem getElem?_gates {n S R : ℕ} {sp : Spec} {i : ℕ} (hi : i < numGates S R) :
    (gates n S R sp)[i]? = some (gateCode n S R sp i) := by
  simp only [gates, List.getElem?_map, List.getElem?_range hi, Option.map_some]

private theorem basePGate_wf {n q i : ℕ} {f0 f1 : Bool} :
    (oneBitGate n q f0 f1).2.length = signature.Arity (oneBitGate n q f0 f1).1 ∧
      ∀ w ∈ (oneBitGate n q f0 f1).2, w < n + i :=
  let ⟨hl, hw⟩ := oneBitGate_wf n q f0 f1
  ⟨hl, fun w h => (hw w h).trans_le (Nat.le_add_right n i)⟩

private theorem baseQGate_wf {n S i q1 q2 : ℕ} {f00 f01 f10 f11 : Bool} (hge : ¬ i < S * S) :
    (twoBitGate n (S * S + (i - S * S) / 6 * 6) q1 q2 f00 f01 f10 f11 ((i - S * S) % 6)).2.length =
        signature.Arity
          (twoBitGate n (S * S + (i - S * S) / 6 * 6) q1 q2 f00 f01 f10 f11 ((i - S * S) % 6)).1 ∧
      ∀ w ∈ (twoBitGate n (S * S + (i - S * S) / 6 * 6) q1 q2 f00 f01 f10 f11 ((i - S * S) % 6)).2,
        w < n + i := by
  have hoff : (i - S * S) % 6 < 6 := Nat.mod_lt _ (by decide)
  obtain ⟨hl, hw⟩ := twoBitGate_wf n (S * S + (i - S * S) / 6 * 6) q1 q2 f00 f01 f10 f11 hoff
  exact ⟨hl, fun w h => by have := hw w h; omega⟩

private theorem wf_rheap_node {S nBase j lim : ℕ} (hS : 1 ≤ S)
    (hj : j < treeSize S) (hjL : ¬ j < treeLeaves S) (hbk : nBase + j ≤ lim) :
    [nBase + 2 * (j - treeLeaves S), nBase + 2 * (j - treeLeaves S) + 1].length =
        signature.Arity .or ∧
      ∀ w ∈ [nBase + 2 * (j - treeLeaves S), nBase + 2 * (j - treeLeaves S) + 1],
        w < lim := by
  have hP := two_le_treeLeaves hS
  have hts_eq : treeSize S = 2 * treeLeaves S - 1 := rfl
  exact wf_bin_gate (op := .or) rfl (by omega) (by omega)

private theorem wf_rheap_mod {S nOff rem lim : ℕ} (hS : 1 ≤ S)
    (hjL : ¬ rem % treeSize S < treeLeaves S) (hbk : nOff + rem ≤ lim) :
    [nOff + rem / treeSize S * treeSize S + 2 * (rem % treeSize S - treeLeaves S),
      nOff + rem / treeSize S * treeSize S + 2 * (rem % treeSize S - treeLeaves S) + 1].length =
        signature.Arity .or ∧
      ∀ w ∈ [nOff + rem / treeSize S * treeSize S + 2 * (rem % treeSize S - treeLeaves S),
        nOff + rem / treeSize S * treeSize S + 2 * (rem % treeSize S - treeLeaves S) + 1],
        w < lim := by
  have hts : 0 < treeSize S := treeSize_pos hS
  have hrem_eq : (rem / treeSize S) * treeSize S + rem % treeSize S = rem := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod rem (treeSize S)
  exact wf_rheap_node (nBase := nOff + rem / treeSize S * treeSize S) (j := rem % treeSize S)
    (lim := lim) hS (Nat.mod_lt rem hts) hjL (by omega)

private theorem isCodeFrom_gates_round {n S R i : ℕ} {sp : Spec} (hS : 1 ≤ S)
    (h1 : ¬ i < S * S) (h2 : ¬ i < baseSize S) (h3 : i < outOffset S R) :
    (gateCode n S R sp i).2.length = signature.Arity (gateCode n S R sp i).1 ∧
      ∀ w ∈ (gateCode n S R sp i).2, w < n + i := by
  dsimp only [gateCode]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have hrs : 0 < roundSize S := roundSize_pos hS
  set i' := i - baseSize S
  set r := i' / roundSize S
  set rem := i' % roundSize S
  have hrem_lt : rem < roundSize S := Nat.mod_lt i' hrs
  have hi_decomp : i = baseSize S + r * roundSize S + rem := by
    have h1' : r * roundSize S + rem = i' := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod i' (roundSize S)
    omega
  have hpW {u v : ℕ} (hu : u < S) (hv : v < S) : pWire n S r u v < n + i := by
    have := pGateIdx_lt_round (r := r) hS hu hv
    dsimp only [pWire]
    omega
  have hqW {u v x y : ℕ} (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
      qWire n S r u v x y < n + i := by
    have := qGateIdx_lt_round (r := r) hS hu hv hx hy
    dsimp only [qWire]
    omega
  by_cases hremP : rem < roundPSize S
  · rw [ite_eq_left hremP]
    by_cases hjL : rem % treeSize S < treeLeaves S
    · rw [ite_eq_left hjL]
      by_cases hjSS : rem % treeSize S < S * S
      · rw [ite_eq_left hjSS]
        have hpair_lt : rem / treeSize S < S * S :=
          Nat.div_lt_of_lt_mul (by simpa only [roundPSize, Nat.mul_comm] using hremP)
        exact wf_bin_gate (op := .and) rfl
          (hqW (Nat.div_lt_of_lt_mul hpair_lt) (Nat.mod_lt _ hS)
            (Nat.div_lt_of_lt_mul hjSS) (Nat.mod_lt _ hS))
          (hpW (Nat.div_lt_of_lt_mul hjSS) (Nat.mod_lt _ hS))
      · rw [ite_eq_right hjSS]
        exact wf_const_gate (b := false)
    · rw [ite_eq_right hjL]
      exact wf_rheap_mod (nOff := n + baseSize S + r * roundSize S) (lim := n + i) hS hjL (by omega)
  · rw [ite_eq_right hremP]
    set remQ := rem - roundPSize S
    have hremQ_lt : remQ < roundQSize S := by
      dsimp only [roundSize] at hrem_lt
      omega
    have hqIdx_lt : remQ / treeSize S < (S * S) * (S * S) :=
      Nat.div_lt_of_lt_mul (by simpa only [roundQSize, Nat.mul_comm] using hremQ_lt)
    obtain ⟨hy, hx, hv, hu⟩ := quadIdx_decomp_lt hS hqIdx_lt
    by_cases hjL : remQ % treeSize S < treeLeaves S
    · rw [ite_eq_left hjL]
      by_cases hjSS' : remQ % treeSize S < S * S
      · rw [ite_eq_left hjSS']
        exact wf_bin_gate (op := .and) rfl
          (hqW hu hv (Nat.div_lt_of_lt_mul hjSS') (Nat.mod_lt _ hS))
          (hqW (Nat.div_lt_of_lt_mul hjSS') (Nat.mod_lt _ hS) hx hy)
      · rw [ite_eq_right hjSS']
        by_cases hjS1 : remQ % treeSize S < S * S + S
        · rw [ite_eq_left hjS1]
          have hw_lt : remQ % treeSize S - S * S < S := by omega
          exact wf_bin_gate (op := .and) rfl (hpW hu hw_lt) (hqW hw_lt hv hx hy)
        · rw [ite_eq_right hjS1]
          by_cases hjS2 : remQ % treeSize S < S * S + 2 * S
          · rw [ite_eq_left hjS2]
            have hw_lt : remQ % treeSize S - (S * S + S) < S := by omega
            exact wf_bin_gate (op := .and) rfl (hqW hu hw_lt hx hy) (hpW hw_lt hv)
          · rw [ite_eq_right hjS2]
            exact wf_const_gate (b := false)
    · rw [ite_eq_right hjL]
      exact wf_rheap_mod (nOff := n + baseSize S + r * roundSize S + roundPSize S) (lim := n + i)
        hS hjL (by omega)

private theorem isCodeFrom_gates {n S R : ℕ} {sp : Spec} (hS : 1 ≤ S) (hstart : sp.start < S) :
    Program.IsCodeFrom signature n 0 (gates n S R sp) := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  rw [length_gates] at hi
  simp only [gates, List.getElem_map, List.getElem_range, Nat.add_zero]
  by_cases h1 : i < S * S
  · dsimp only [gateCode]
    rw [ite_eq_left h1]
    exact basePGate_wf
  · by_cases h2 : i < baseSize S
    · dsimp only [gateCode]
      rw [ite_eq_right h1, ite_eq_left h2]
      exact baseQGate_wf h1
    · by_cases h3 : i < outOffset S R
      · exact isCodeFrom_gates_round hS h1 h2 h3
      · dsimp only [gateCode]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        have hj_lt : i - outOffset S R < treeSize S := by
          dsimp only [numGates] at hi
          omega
        by_cases hjL : i - outOffset S R < treeLeaves S
        · rw [ite_eq_left hjL]
          by_cases hjS : i - outOffset S R < S
          · rw [ite_eq_left hjS]
            by_cases hacc : sp.accept (i - outOffset S R) = true
            · rw [ite_eq_left hacc]
              have hp := pGateIdx_lt_round (r := R) hS hstart hjS
              have hpW : pWire n S R sp.start (i - outOffset S R) < n + i := by
                dsimp only [pWire, outOffset] at hp h3 ⊢
                omega
              exact wf_bin_gate (op := .or) rfl hpW hpW
            · rw [ite_eq_right hacc]
              exact wf_const_gate (b := false)
          · rw [ite_eq_right hjS]
            exact wf_const_gate (b := false)
        · rw [ite_eq_right hjL]
          exact wf_rheap_node (nBase := n + outOffset S R) hS hj_lt hjL (by omega)

/-- **The fan-in-2 De Morgan balanced tree-contraction circuit** on `n` inputs, `S ≥ 1` vertices,
and `R` contraction rounds. -/
def circuit (n S R : ℕ) (sp : Spec) (hS : 1 ≤ S) (hstart : sp.start < S) :
    Circuit signature n 1 :=
  (Circuit.ofCode n 1 (gates n S R sp, [outWire n S R])).get <| by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_gates hS hstart, rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    have hts := treeSize_pos hS
    rw [length_gates]
    dsimp only [outWire, numGates]
    omega

/-- Exact serialized code of `BalancedContraction.circuit`. -/
theorem code_circuit (n S R : ℕ) (sp : Spec) (hS : 1 ≤ S) (hstart : sp.start < S) :
    (circuit n S R sp hS hstart).code = (gates n S R sp, [outWire n S R]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- Exact gate count of `BalancedContraction.circuit`. -/
theorem size_circuit (n S R : ℕ) (sp : Spec) (hS : 1 ≤ S) (hstart : sp.start < S) :
    (circuit n S R sp hS hstart).size = numGates S R := by
  rw [← Circuit.length_code_fst, code_circuit, length_gates]

private theorem round_add_lt_outOffset {S R r rem : ℕ} (hr : r < R) (hrem : rem < roundSize S) :
    baseSize S + r * roundSize S + rem < outOffset S R := by
  have hstep : (r + 1) * roundSize S ≤ R * roundSize S := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.one_mul] at hstep
  dsimp only [outOffset]; omega

private theorem getElem?_gates_baseP {n S R : ℕ} {sp : Spec} {u v : ℕ} (hu : u < S) (hv : v < S) :
    (gates n S R sp)[u * S + v]? =
      some (oneBitGate n (sp.pQuery u v) (sp.pTruth u v false) (sp.pTruth u v true)) := by
  have hlt : u * S + v < S * S := by nlinarith
  have hnum : u * S + v < numGates S R := by dsimp only [numGates, outOffset, baseSize]; omega
  rw [getElem?_gates hnum]
  dsimp only [gateCode]
  rw [ite_eq_left hlt, Nat.mul_add_div_of_lt _ hv, Nat.mul_add_mod_of_lt hv]

private theorem getElem?_gates_baseQ {n S R : ℕ} {sp : Spec} {u v x y off : ℕ}
    (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) (hoff : off < 6) :
    (gates n S R sp)[S * S + quadIdx S u v x y * 6 + off]? =
      some (twoBitGate n (S * S + quadIdx S u v x y * 6)
        (sp.qQuery1 u v x y) (sp.qQuery2 u v x y)
        (sp.qTruth u v x y false false) (sp.qTruth u v x y false true)
        (sp.qTruth u v x y true false) (sp.qTruth u v x y true true) off) := by
  have hq : quadIdx S u v x y < (S * S) * (S * S) := quadIdx_lt hu hv hx hy
  have hlt : S * S + quadIdx S u v x y * 6 + off < baseSize S := by dsimp only [baseSize]; omega
  have hnum : S * S + quadIdx S u v x y * 6 + off < numGates S R := by
    dsimp only [numGates, outOffset]; omega
  rw [getElem?_gates hnum]
  dsimp only [gateCode]
  rw [ite_eq_right (by omega), ite_eq_left hlt,
    show S * S + quadIdx S u v x y * 6 + off - S * S = quadIdx S u v x y * 6 + off by omega,
    Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff]
  obtain ⟨h1, h2, h3, h4⟩ := quadIdx_decode hu hv hx hy
  rw [h1, h2, h3, h4]

private theorem getElem?_gates_roundP {n S R : ℕ} {sp : Spec} {r u v j : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) (hj : j < treeSize S) :
    (gates n S R sp)[baseSize S + r * roundSize S + (u * S + v) * treeSize S + j]? =
      some (if j < treeLeaves S then
        if j < S * S then
          (.and, [qWire n S r u v (j / S) (j % S), pWire n S r (j / S) (j % S)])
        else (.const false, [])
      else
        let m := j - treeLeaves S
        let base := n + baseSize S + r * roundSize S + (u * S + v) * treeSize S
        (.or, [base + 2 * m, base + 2 * m + 1])) := by
  have hrem : (u * S + v) * treeSize S + j < roundPSize S := by
    have := Nat.mul_le_mul_right (treeSize S) (show u * S + v + 1 ≤ S * S by nlinarith)
    dsimp only [roundPSize]; nlinarith
  have hremR : (u * S + v) * treeSize S + j < roundSize S := by dsimp only [roundSize]; omega
  have hlt : baseSize S + r * roundSize S + (u * S + v) * treeSize S + j < outOffset S R := by
    have := round_add_lt_outOffset hr hremR; omega
  rw [getElem?_gates (by dsimp only [numGates]; omega)]
  dsimp only [gateCode]
  rw [ite_eq_right (by dsimp only [baseSize]; omega), ite_eq_right (by omega), ite_eq_left hlt,
    show baseSize S + r * roundSize S + (u * S + v) * treeSize S + j - baseSize S =
      r * roundSize S + ((u * S + v) * treeSize S + j) by omega,
    Nat.mul_add_div_of_lt _ hremR, Nat.mul_add_mod_of_lt hremR, ite_eq_left hrem,
    Nat.mul_add_div_of_lt _ hj, Nat.mul_add_mod_of_lt hj, Nat.mul_add_div_of_lt _ hv,
    Nat.mul_add_mod_of_lt hv]

private theorem getElem?_gates_roundQ {n S R : ℕ} {sp : Spec} {r u v x y j : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) (hj : j < treeSize S) :
    (gates n S R sp)[baseSize S + r * roundSize S + roundPSize S +
        quadIdx S u v x y * treeSize S + j]? =
      some (if j < treeLeaves S then
        if j < S * S then
          (.and, [qWire n S r u v (j / S) (j % S), qWire n S r (j / S) (j % S) x y])
        else if j < S * S + S then
          let w := j - S * S
          (.and, [pWire n S r u w, qWire n S r w v x y])
        else if j < S * S + 2 * S then
          let w := j - (S * S + S)
          (.and, [qWire n S r u w x y, pWire n S r w v])
        else (.const false, [])
      else
        let m := j - treeLeaves S
        let base := n + baseSize S + r * roundSize S + roundPSize S +
          quadIdx S u v x y * treeSize S
        (.or, [base + 2 * m, base + 2 * m + 1])) := by
  have hq : quadIdx S u v x y + 1 ≤ (S * S) * (S * S) := quadIdx_lt hu hv hx hy
  have hremQ : quadIdx S u v x y * treeSize S + j < roundQSize S := by
    have := Nat.mul_le_mul_right (treeSize S) hq
    dsimp only [roundQSize]; nlinarith
  have hremR : roundPSize S + (quadIdx S u v x y * treeSize S + j) < roundSize S := by
    dsimp only [roundSize]; omega
  have hlt : baseSize S + r * roundSize S + roundPSize S + quadIdx S u v x y * treeSize S + j <
      outOffset S R := by
    have := round_add_lt_outOffset hr hremR; omega
  rw [getElem?_gates (by dsimp only [numGates]; omega)]
  dsimp only [gateCode]
  rw [ite_eq_right (by dsimp only [baseSize]; omega), ite_eq_right (by omega), ite_eq_left hlt,
    show baseSize S + r * roundSize S + roundPSize S + quadIdx S u v x y * treeSize S + j -
      baseSize S = r * roundSize S + (roundPSize S + (quadIdx S u v x y * treeSize S + j)) by omega,
    Nat.mul_add_div_of_lt _ hremR, Nat.mul_add_mod_of_lt hremR, ite_eq_right (by omega),
    Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hj, Nat.mul_add_mod_of_lt hj]
  obtain ⟨h1, h2, h3, h4⟩ := quadIdx_decode hu hv hx hy
  rw [h1, h2, h3, h4]

private theorem getElem?_gates_out {n S R : ℕ} {sp : Spec} {j : ℕ} (hj : j < treeSize S) :
    (gates n S R sp)[outOffset S R + j]? =
      some (if j < treeLeaves S then
        if j < S then
          if sp.accept j then (.or, [pWire n S R sp.start j, pWire n S R sp.start j])
          else (.const false, [])
        else (.const false, [])
      else
        let m := j - treeLeaves S
        let base := n + outOffset S R
        (.or, [base + 2 * m, base + 2 * m + 1])) := by
  rw [getElem?_gates (by dsimp only [numGates]; omega)]
  dsimp only [gateCode]
  rw [ite_eq_right (by dsimp only [outOffset, baseSize]; omega),
    ite_eq_right (by dsimp only [outOffset]; omega),
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem treeSize_sub_one_eq {S : ℕ} (hS : 1 ≤ S) :
    treeSize S - 1 = 2 * 2 ^ treeHeight S - 2 := by
  have := two_le_treeLeaves hS
  dsimp only [treeSize, treeLeaves]; omega

/-- **Depth bound for `BalancedContraction.circuit`**: at most
`3 + (R + 1) * (1 + treeHeight S)`. -/
private theorem depth_round_step_le {n S R r D : ℕ} {sp : Spec} (hS : 1 ≤ S)
    (hwf : Program.IsCodeFrom signature n 0 (gates n S R sp)) (hrl : r < R)
    (ihP : ∀ u < S, ∀ v < S, (wireDepthsCode n (gates n S R sp)).getD (pWire n S r u v) 0 ≤ D)
    (ihQ : ∀ u < S, ∀ v < S, ∀ x < S, ∀ y < S,
      (wireDepthsCode n (gates n S R sp)).getD (qWire n S r u v x y) 0 ≤ D) :
    (∀ u < S, ∀ v < S,
      (wireDepthsCode n (gates n S R sp)).getD (pWire n S (r + 1) u v) 0 ≤
        D + 1 + treeHeight S) ∧
    (∀ u < S, ∀ v < S, ∀ x < S, ∀ y < S,
      (wireDepthsCode n (gates n S R sp)).getD (qWire n S (r + 1) u v x y) 0 ≤
        D + 1 + treeHeight S) := by
  have hts_sub := treeSize_sub_one_eq hS
  refine ⟨fun u hu v hv => ?_, fun u hu v hv x hx y hy => ?_⟩
  · set base := baseSize S + r * roundSize S + (u * S + v) * treeSize S
    have htree := depth_rheapOrTree_le (h := treeHeight S) (base := base) (D₀ := D + 1) hwf
      (fun j hj => by
        have hjts : j < treeSize S := by dsimp only [treeSize, treeLeaves]; omega
        have hg := getElem?_gates_roundP (n := n) (sp := sp) hrl hu hv hjts
        rw [ite_eq_left (show j < treeLeaves S from hj)] at hg
        by_cases hjSS : j < S * S
        · rw [ite_eq_left hjSS] at hg
          exact wireDepthsCode_binary_le hwf rfl hg
            (ihQ u hu v hv (j / S) (Nat.div_lt_of_lt_mul hjSS) (j % S) (Nat.mod_lt _ hS))
            (ihP (j / S) (Nat.div_lt_of_lt_mul hjSS) (j % S) (Nat.mod_lt _ hS))
        · rw [ite_eq_right hjSS] at hg
          exact wireDepthsCode_const_le hwf hg (by omega))
      (fun j hge hjlt => by
        have h := getElem?_gates_roundP (n := n) (sp := sp) hrl hu hv hjlt
        rw [ite_eq_right (show ¬ j < treeLeaves S from Nat.not_lt.mpr hge)] at h
        simpa only [base, treeLeaves, Nat.add_assoc] using h)
    rw [← hts_sub] at htree
    simpa only [pWire, pGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, base] using htree
  · set base := baseSize S + r * roundSize S + roundPSize S + quadIdx S u v x y * treeSize S
    have htree := depth_rheapOrTree_le (h := treeHeight S) (base := base) (D₀ := D + 1) hwf
      (fun j hj => by
        have hjts : j < treeSize S := by dsimp only [treeSize, treeLeaves]; omega
        have hq_get := getElem?_gates_roundQ (n := n) (sp := sp) hrl hu hv hx hy hjts
        rw [ite_eq_left (show j < treeLeaves S from hj)] at hq_get
        by_cases hj1 : j < S * S
        · rw [ite_eq_left hj1] at hq_get
          exact wireDepthsCode_binary_le hwf rfl hq_get
            (ihQ u hu v hv (j / S) (Nat.div_lt_of_lt_mul hj1) (j % S) (Nat.mod_lt _ hS))
            (ihQ (j / S) (Nat.div_lt_of_lt_mul hj1) (j % S) (Nat.mod_lt _ hS) x hx y hy)
        · rw [ite_eq_right hj1] at hq_get
          by_cases hj2 : j < S * S + S
          · rw [ite_eq_left hj2] at hq_get
            have hw : j - S * S < S := by omega
            exact wireDepthsCode_binary_le hwf rfl hq_get
              (ihP u hu (j - S * S) hw) (ihQ (j - S * S) hw v hv x hx y hy)
          · rw [ite_eq_right hj2] at hq_get
            by_cases hj3 : j < S * S + 2 * S
            · rw [ite_eq_left hj3] at hq_get
              have hw : j - (S * S + S) < S := by omega
              exact wireDepthsCode_binary_le hwf rfl hq_get
                (ihQ u hu (j - (S * S + S)) hw x hx y hy) (ihP (j - (S * S + S)) hw v hv)
            · rw [ite_eq_right hj3] at hq_get
              exact wireDepthsCode_const_le hwf hq_get (by omega))
      (fun j hge hjlt => by
        have h := getElem?_gates_roundQ (n := n) (sp := sp) hrl hu hv hx hy hjlt
        rw [ite_eq_right (show ¬ j < treeLeaves S from Nat.not_lt.mpr hge)] at h
        simpa only [base, treeLeaves, Nat.add_assoc] using h)
    rw [← hts_sub] at htree
    simpa only [qWire, qGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, base] using htree

theorem depth_circuit_le (n S R : ℕ) (sp : Spec) (hS : 1 ≤ S) (hstart : sp.start < S) :
    (circuit n S R sp hS hstart).depth ≤ depthBound S R := by
  rw [← depthCode_code, code_circuit]
  set gs := gates n S R sp
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hS hstart
  have hts_sub := treeSize_sub_one_eq hS
  have hround : ∀ r ≤ R,
      (∀ u < S, ∀ v < S,
        (wireDepthsCode n gs).getD (pWire n S r u v) 0 ≤ 3 + r * (1 + treeHeight S)) ∧
      (∀ u < S, ∀ v < S, ∀ x < S, ∀ y < S,
        (wireDepthsCode n gs).getD (qWire n S r u v x y) 0 ≤ 3 + r * (1 + treeHeight S)) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun u hu v hv => ?_, fun u hu v hv x hx y hy => ?_⟩
      · have h1 := depth_oneBitGate_le hwf (getElem?_gates_baseP (R := R) (sp := sp) hu hv)
        simpa only [pWire, pGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero] using
          h1.trans (by decide)
      · have h3 := depth_twoBitGate_le hwf fun off hoff =>
          getElem?_gates_baseQ (R := R) (sp := sp) hu hv hx hy hoff
        simpa only [qWire, qGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero] using h3
    | succ r ih =>
      obtain ⟨ihP, ihQ⟩ := ih (Nat.le_of_succ_le hr)
      have hstep : 3 + r * (1 + treeHeight S) + 1 + treeHeight S =
          3 + (r + 1) * (1 + treeHeight S) := by ring
      simpa only [hstep] using depth_round_step_le hS hwf hr ihP ihQ
  have hout := depth_rheapOrTree_le (h := treeHeight S) (base := outOffset S R)
    (D₀ := 3 + R * (1 + treeHeight S) + 1) hwf
    (fun j hj => by
      have hjts : j < treeSize S := by dsimp only [treeSize, treeLeaves]; omega
      have ho_get := getElem?_gates_out (n := n) (R := R) (sp := sp) hjts
      rw [ite_eq_left (show j < treeLeaves S from hj)] at ho_get
      by_cases hjS : j < S
      · rw [ite_eq_left hjS] at ho_get
        by_cases hacc : sp.accept j = true
        · rw [ite_eq_left hacc] at ho_get
          have hp := (hround R le_rfl).1 sp.start hstart j hjS
          exact wireDepthsCode_binary_le hwf rfl ho_get hp hp
        · rw [ite_eq_right hacc] at ho_get
          exact wireDepthsCode_const_le hwf ho_get (by omega)
      · rw [ite_eq_right hjS] at ho_get
        exact wireDepthsCode_const_le hwf ho_get (by omega))
    (fun j hge hjlt => by
      have h := getElem?_gates_out (n := n) (R := R) (sp := sp) hjlt
      rw [ite_eq_right (show ¬ j < treeLeaves S from Nat.not_lt.mpr hge)] at h
      simpa only [treeLeaves, Nat.add_assoc] using h)
  rw [← hts_sub] at hout
  simp only [depthCode, List.foldl_cons, List.foldl_nil, Nat.zero_max, outWire, depthBound]
  rw [Nat.add_assoc]
  exact hout.trans_eq (by ring)

/-- Recover the evaluation equations of `balancedCircuit` from its exposed fields. -/
private theorem balancedCircuit_eval_andTrue {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R : ℕ} :
    (balancedCircuit st acc stay pp R).Eval .andTrue := by
  rw [(balancedCircuit st acc stay pp R).eval_andUnary rfl,
    (balancedCircuit st acc stay pp R).eval_leaf rfl]

private theorem balancedCircuit_eval_orP_zero {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R : ℕ} (u v : V) :
    (balancedCircuit st acc stay pp R).Eval (.orP ⟨0, Nat.succ_pos R⟩ u v) ↔
      u = v ∨ stay u v := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  refine ⟨fun ⟨c, hch, _⟩ => by
      cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
      exact hch,
    fun h => ⟨.andTrue, h, balancedCircuit_eval_andTrue⟩⟩

private theorem balancedCircuit_eval_orQ_zero {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R : ℕ} (u v x y : V) :
    (balancedCircuit st acc stay pp R).Eval (.orQ ⟨0, Nat.succ_pos R⟩ u v x y) ↔
      (u = x ∧ v = y) ∨ pp u x y v := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  refine ⟨fun ⟨c, hch, _⟩ => by
      cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
      exact hch,
    fun h => ⟨.andTrue, h, balancedCircuit_eval_andTrue⟩⟩

private theorem balancedCircuit_eval_orP_succ {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R r : ℕ} (hr : r + 1 < R + 1) (u v : V) :
    (balancedCircuit st acc stay pp R).Eval (.orP ⟨r + 1, hr⟩ u v) ↔
      ∃ x y,
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ u v x y) ∧
        (balancedCircuit st acc stay pp R).Eval (.orP ⟨r, by omega⟩ x y) := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  constructor
  · rintro ⟨c, hch, hev⟩
    cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
    rename_i r' u' v' x y
    rcases hch with ⟨hr', rfl, rfl⟩
    rw [(balancedCircuit st acc stay pp R).eval_andBinary rfl] at hev
    have hrc : r'.castSucc = ⟨r, by omega⟩ := Fin.ext hr'
    exact ⟨x, y, by simpa only [hrc] using hev⟩
  · rintro ⟨x, y, hq, hp⟩
    refine ⟨.andPPlug ⟨r, by omega⟩ u v x y, ⟨rfl, rfl, rfl⟩, ?_⟩
    exact ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mpr ⟨hq, hp⟩

private theorem balancedCircuit_eval_orQ_succ {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R r : ℕ} (hr : r + 1 < R + 1)
    (u v x y : V) :
    (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r + 1, hr⟩ u v x y) ↔
      (∃ a b,
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ u v a b) ∧
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ a b x y)) ∨
      (∃ w,
        (balancedCircuit st acc stay pp R).Eval (.orP ⟨r, by omega⟩ u w) ∧
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ w v x y)) ∨
      (∃ w,
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ u w x y) ∧
        (balancedCircuit st acc stay pp R).Eval (.orP ⟨r, by omega⟩ w v)) := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  constructor
  · rintro ⟨c, hch, hev⟩
    cases c with
    | andQComp r' u' v' a b x' y' =>
      simp only [balancedCircuit, BalancedGate.orChild] at hch
      rcases hch with ⟨hr', rfl, rfl, rfl, rfl⟩
      exact Or.inl ⟨a, b,
        by simpa only [show r'.castSucc = ⟨r, by omega⟩ from Fin.ext hr'] using
          ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mp hev⟩
    | andQLeft r' u' w v' x' y' =>
      simp only [balancedCircuit, BalancedGate.orChild] at hch
      rcases hch with ⟨hr', rfl, rfl, rfl, rfl⟩
      exact Or.inr (Or.inl ⟨w,
        by simpa only [show r'.castSucc = ⟨r, by omega⟩ from Fin.ext hr'] using
          ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mp hev⟩)
    | andQRight r' u' w v' x' y' =>
      simp only [balancedCircuit, BalancedGate.orChild] at hch
      rcases hch with ⟨hr', rfl, rfl, rfl, rfl⟩
      exact Or.inr (Or.inr ⟨w,
        by simpa only [show r'.castSucc = ⟨r, by omega⟩ from Fin.ext hr'] using
          ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mp hev⟩)
    | _ => simp only [balancedCircuit, BalancedGate.orChild] at hch
  · rintro (⟨a, b, h1, h2⟩ | ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩)
    · exact ⟨.andQComp ⟨r, by omega⟩ u v a b x y, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mpr ⟨h1, h2⟩⟩
    · exact ⟨.andQLeft ⟨r, by omega⟩ u w v x y, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mpr ⟨h1, h2⟩⟩
    · exact ⟨.andQRight ⟨r, by omega⟩ u w v x y, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mpr ⟨h1, h2⟩⟩

private theorem balancedCircuit_eval_output_iff {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R : ℕ} :
    (balancedCircuit st acc stay pp R).Eval .output ↔
      ∃ v, acc v ∧ (balancedCircuit st acc stay pp R).Eval (.orP (Fin.last R) st v) := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  constructor
  · rintro ⟨c, hch, hev⟩
    cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
    rw [(balancedCircuit st acc stay pp R).eval_andUnary rfl] at hev
    exact ⟨_, hch, hev⟩
  · rintro ⟨v, hacc, hp⟩
    exact ⟨.andAccept v, hacc, ((balancedCircuit st acc stay pp R).eval_andUnary rfl).mpr hp⟩

private theorem fin_pair_decode {S : ℕ} (hS : 1 ≤ S) {a b : Fin S}
    (h : a.val * S + b.val < S * S) :
    (⟨(a.val * S + b.val) / S, Nat.div_lt_of_lt_mul h⟩ : Fin S) = a ∧
      (⟨(a.val * S + b.val) % S, Nat.mod_lt _ hS⟩ : Fin S) = b :=
  ⟨Fin.ext (Nat.mul_add_div_of_lt _ b.isLt), Fin.ext (Nat.mul_add_mod_of_lt b.isLt)⟩

private theorem evalCode_and_iff {n idx w1 w2 : ℕ} (x : BitString n)
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hget : gs[idx]? = some (.and, [w1, w2])) :
    (evalCode interpretation false (List.ofFn x) gs).getD (n + idx) false = true ↔
      (evalCode interpretation false (List.ofFn x) gs).getD w1 false = true ∧
      (evalCode interpretation false (List.ofFn x) gs).getD w2 false = true := by
  rw [evalCode_getD_of_opMap interpretation id (fun _ => rfl) (fun _ _ => rfl) x hwf hget]
  exact (Bool.and_eq_true _ _).to_iff

private theorem evalCode_or_self_iff {n idx w : ℕ} (x : BitString n)
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hget : gs[idx]? = some (.or, [w, w])) :
    (evalCode interpretation false (List.ofFn x) gs).getD (n + idx) false = true ↔
      (evalCode interpretation false (List.ofFn x) gs).getD w false = true := by
  rw [evalCode_getD_of_opMap interpretation id (fun _ => rfl) (fun _ _ => rfl) x hwf hget]
  change ((evalCode interpretation false (List.ofFn x) gs).getD w false ||
    (evalCode interpretation false (List.ofFn x) gs).getD w false) = true ↔ _
  rw [Bool.or_self]

private theorem evalCode_const_false_ne {n idx : ℕ} (x : BitString n)
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hget : gs[idx]? = some (.const false, [])) :
    (evalCode interpretation false (List.ofFn x) gs).getD (n + idx) false ≠ true := by
  rw [evalCode_getD_of_opMap interpretation id (fun _ => rfl) (fun _ _ => rfl) x hwf hget]
  simp [interpretation]

private theorem circuit_outputs_zero_toNat {σ : Signature} {n : ℕ} {c : Circuit σ n 1}
    {gs : List (σ.Op × List ℕ)} {outW : ℕ} (hc : c.code = (gs, [outW])) :
    (c.outputs 0).toNat = outW := by
  have h := congrArg Prod.snd hc
  simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
    and_true] at h
  exact h

private theorem eval_roundP_iff {n S R r : ℕ} {sp : Spec} (hS : 1 ≤ S)
    (hwf : Program.IsCodeFrom signature n 0 (gates n S R sp))
    (x : BitString n) {B : LayeredSemiUnboundedCircuit (BalancedGate (Fin S) R)}
    (hrl : r < R) (hr : r + 1 < R + 1)
    (ihP : ∀ u v : Fin S,
      (evalCode interpretation false (List.ofFn x) (gates n S R sp)).getD
          (pWire n S r u.val v.val) false = true ↔ B.Eval (.orP ⟨r, by omega⟩ u v))
    (ihQ : ∀ u v a b : Fin S,
      (evalCode interpretation false (List.ofFn x) (gates n S R sp)).getD
          (qWire n S r u.val v.val a.val b.val) false = true ↔ B.Eval (.orQ ⟨r, by omega⟩ u v a b))
    (u v : Fin S)
    (hB : B.Eval (.orP ⟨r + 1, hr⟩ u v) ↔
      ∃ a' b' : Fin S, B.Eval (.orQ ⟨r, by omega⟩ u v a' b') ∧ B.Eval (.orP ⟨r, by omega⟩ a' b')) :
    (evalCode interpretation false (List.ofFn x) (gates n S R sp)).getD
        (pWire n S (r + 1) u.val v.val) false = true ↔ B.Eval (.orP ⟨r + 1, hr⟩ u v) := by
  have hts_sub := treeSize_sub_one_eq hS
  have hM_lt : S * S + 2 * S < 2 ^ treeHeight S := lt_treeLeaves S
  set base := baseSize S + r * roundSize S + (u.val * S + v.val) * treeSize S
  have htree := eval_rheapOrTree_eq_true_iff (h := treeHeight S) (base := base) x hwf
    (P := fun j => ∃ hj : j < S * S,
      B.Eval (.orQ ⟨r, by omega⟩ u v ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩) ∧
      B.Eval (.orP ⟨r, by omega⟩ ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩))
    (fun j hj => by
      have hjts : j < treeSize S := by dsimp only [treeSize, treeLeaves]; omega
      have hg := getElem?_gates_roundP (n := n) (sp := sp) hrl u.isLt v.isLt hjts
      rw [ite_eq_left (show j < treeLeaves S from hj)] at hg
      by_cases hjSS : j < S * S
      · rw [ite_eq_left hjSS] at hg
        rw [evalCode_and_iff x hwf hg,
          ihQ u v ⟨j / S, Nat.div_lt_of_lt_mul hjSS⟩ ⟨j % S, Nat.mod_lt _ hS⟩,
          ihP ⟨j / S, Nat.div_lt_of_lt_mul hjSS⟩ ⟨j % S, Nat.mod_lt _ hS⟩]
        exact ⟨fun h => ⟨hjSS, h⟩, fun ⟨_, h⟩ => h⟩
      · rw [ite_eq_right hjSS] at hg
        exact ⟨fun h => absurd h (evalCode_const_false_ne x hwf hg), fun ⟨h, _⟩ => absurd h hjSS⟩)
    (fun j hge hjlt => by
      have h := getElem?_gates_roundP (n := n) (sp := sp) hrl u.isLt v.isLt hjlt
      rw [ite_eq_right (show ¬ j < treeLeaves S from Nat.not_lt.mpr hge)] at h
      simpa only [base, treeLeaves, Nat.add_assoc] using h)
  rw [← hts_sub] at htree
  rw [show pWire n S (r + 1) u.val v.val = n + (base + (treeSize S - 1)) by
      simp only [pWire, pGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, base], htree, hB]
  constructor
  · rintro ⟨j, -, hjSS, hq, hp⟩
    exact ⟨⟨j / S, Nat.div_lt_of_lt_mul hjSS⟩, ⟨j % S, Nat.mod_lt _ hS⟩, hq, hp⟩
  · rintro ⟨a', b', hq, hp⟩
    have hjSS : a'.val * S + b'.val < S * S := by nlinarith [a'.isLt, b'.isLt]
    obtain ⟨ha', hb'⟩ := fin_pair_decode hS hjSS
    exact ⟨a'.val * S + b'.val, by omega, hjSS, by rwa [ha', hb'], by rwa [ha', hb']⟩

private theorem eval_roundQ_iff {n S R r : ℕ} {sp : Spec} (hS : 1 ≤ S)
    (hwf : Program.IsCodeFrom signature n 0 (gates n S R sp))
    (x : BitString n) {B : LayeredSemiUnboundedCircuit (BalancedGate (Fin S) R)}
    (hrl : r < R) (hr : r + 1 < R + 1)
    (ihP : ∀ u v : Fin S,
      (evalCode interpretation false (List.ofFn x) (gates n S R sp)).getD
          (pWire n S r u.val v.val) false = true ↔ B.Eval (.orP ⟨r, by omega⟩ u v))
    (ihQ : ∀ u v a b : Fin S,
      (evalCode interpretation false (List.ofFn x) (gates n S R sp)).getD
          (qWire n S r u.val v.val a.val b.val) false = true ↔ B.Eval (.orQ ⟨r, by omega⟩ u v a b))
    (u v a b : Fin S)
    (hB : B.Eval (.orQ ⟨r + 1, hr⟩ u v a b) ↔
      (∃ c1 c2 : Fin S, B.Eval (.orQ ⟨r, by omega⟩ u v c1 c2) ∧
        B.Eval (.orQ ⟨r, by omega⟩ c1 c2 a b)) ∨
      (∃ w : Fin S, B.Eval (.orP ⟨r, by omega⟩ u w) ∧ B.Eval (.orQ ⟨r, by omega⟩ w v a b)) ∨
      (∃ w : Fin S, B.Eval (.orQ ⟨r, by omega⟩ u w a b) ∧ B.Eval (.orP ⟨r, by omega⟩ w v))) :
    (evalCode interpretation false (List.ofFn x) (gates n S R sp)).getD
        (qWire n S (r + 1) u.val v.val a.val b.val) false = true ↔
      B.Eval (.orQ ⟨r + 1, hr⟩ u v a b) := by
  have hts_sub := treeSize_sub_one_eq hS
  have hM_lt : S * S + 2 * S < 2 ^ treeHeight S := lt_treeLeaves S
  set base := baseSize S + r * roundSize S + roundPSize S +
    quadIdx S u.val v.val a.val b.val * treeSize S
  have htree := eval_rheapOrTree_eq_true_iff (h := treeHeight S) (base := base) x hwf
    (P := fun j =>
      (∃ hj : j < S * S,
        B.Eval (.orQ ⟨r, by omega⟩ u v ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩) ∧
        B.Eval (.orQ ⟨r, by omega⟩ ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩ a b)) ∨
      (∃ hj : S * S ≤ j ∧ j < S * S + S,
        B.Eval (.orP ⟨r, by omega⟩ u ⟨j - S * S, by omega⟩) ∧
        B.Eval (.orQ ⟨r, by omega⟩ ⟨j - S * S, by omega⟩ v a b)) ∨
      (∃ hj : S * S + S ≤ j ∧ j < S * S + 2 * S,
        B.Eval (.orQ ⟨r, by omega⟩ u ⟨j - (S * S + S), by omega⟩ a b) ∧
        B.Eval (.orP ⟨r, by omega⟩ ⟨j - (S * S + S), by omega⟩ v)))
    (fun j hj => by
      have hjts : j < treeSize S := by dsimp only [treeSize, treeLeaves]; omega
      have hg := getElem?_gates_roundQ (n := n) (sp := sp) hrl u.isLt v.isLt a.isLt b.isLt hjts
      rw [ite_eq_left (show j < treeLeaves S from hj)] at hg
      by_cases hj1 : j < S * S
      · rw [ite_eq_left hj1] at hg
        rw [evalCode_and_iff x hwf hg,
          ihQ u v ⟨j / S, Nat.div_lt_of_lt_mul hj1⟩ ⟨j % S, Nat.mod_lt _ hS⟩,
          ihQ ⟨j / S, Nat.div_lt_of_lt_mul hj1⟩ ⟨j % S, Nat.mod_lt _ hS⟩ a b]
        exact ⟨fun h => Or.inl ⟨hj1, h⟩, fun
          | Or.inl ⟨_, h⟩ => h
          | Or.inr (Or.inl ⟨h, _⟩) => by omega
          | Or.inr (Or.inr ⟨h, _⟩) => by omega⟩
      · rw [ite_eq_right hj1] at hg
        by_cases hj2 : j < S * S + S
        · rw [ite_eq_left hj2] at hg
          rw [evalCode_and_iff x hwf hg,
            ihP u ⟨j - S * S, by omega⟩, ihQ ⟨j - S * S, by omega⟩ v a b]
          exact ⟨fun h => Or.inr (Or.inl ⟨⟨Nat.not_lt.mp hj1, hj2⟩, h⟩), fun
            | Or.inl ⟨h, _⟩ => absurd h hj1
            | Or.inr (Or.inl ⟨_, h⟩) => h
            | Or.inr (Or.inr ⟨h, _⟩) => by omega⟩
        · rw [ite_eq_right hj2] at hg
          by_cases hj3 : j < S * S + 2 * S
          · rw [ite_eq_left hj3] at hg
            rw [evalCode_and_iff x hwf hg,
              ihQ u ⟨j - (S * S + S), by omega⟩ a b, ihP ⟨j - (S * S + S), by omega⟩ v]
            exact ⟨fun h => Or.inr (Or.inr ⟨⟨Nat.not_lt.mp hj2, hj3⟩, h⟩), fun
              | Or.inl ⟨h, _⟩ => absurd h hj1
              | Or.inr (Or.inl ⟨h, _⟩) => absurd h.2 hj2
              | Or.inr (Or.inr ⟨_, h⟩) => h⟩
          · rw [ite_eq_right hj3] at hg
            exact ⟨fun h => absurd h (evalCode_const_false_ne x hwf hg), fun
              | Or.inl ⟨h, _⟩ => absurd h hj1
              | Or.inr (Or.inl ⟨h, _⟩) => absurd h.2 hj2
              | Or.inr (Or.inr ⟨h, _⟩) => absurd h.2 hj3⟩)
    (fun j hge hjlt => by
      have h := getElem?_gates_roundQ (n := n) (sp := sp) hrl u.isLt v.isLt a.isLt b.isLt hjlt
      rw [ite_eq_right (show ¬ j < treeLeaves S from Nat.not_lt.mpr hge)] at h
      simpa only [base, treeLeaves, Nat.add_assoc] using h)
  rw [← hts_sub] at htree
  rw [show qWire n S (r + 1) u.val v.val a.val b.val = n + (base + (treeSize S - 1)) by
      simp only [qWire, qGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, base], htree, hB]
  constructor
  · rintro ⟨j, -, (⟨hj1, h1, h2⟩ | ⟨hj2, h1, h2⟩ | ⟨hj3, h1, h2⟩)⟩
    · exact Or.inl ⟨⟨j / S, Nat.div_lt_of_lt_mul hj1⟩, ⟨j % S, Nat.mod_lt _ hS⟩, h1, h2⟩
    · exact Or.inr (Or.inl ⟨⟨j - S * S, by omega⟩, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨⟨j - (S * S + S), by omega⟩, h1, h2⟩)
  · rintro (⟨c1, c2, h1, h2⟩ | ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩)
    · have hj1 : c1.val * S + c2.val < S * S := by nlinarith [c1.isLt, c2.isLt]
      obtain ⟨hc1, hc2⟩ := fin_pair_decode hS hj1
      exact ⟨c1.val * S + c2.val, by omega, Or.inl ⟨hj1, by rwa [hc1, hc2], by rwa [hc1, hc2]⟩⟩
    · have hw : (⟨S * S + w.val - S * S, by have := w.isLt; omega⟩ : Fin S) = w :=
        Fin.ext (Nat.add_sub_cancel_left (S * S) w.val)
      exact ⟨S * S + w.val, by have := w.isLt; omega,
        Or.inr (Or.inl ⟨⟨by omega, by have := w.isLt; omega⟩, by rwa [hw], by rwa [hw]⟩)⟩
    · have hw : (⟨S * S + S + w.val - (S * S + S), by have := w.isLt; omega⟩ : Fin S) = w :=
        Fin.ext (Nat.add_sub_cancel_left (S * S + S) w.val)
      exact ⟨S * S + S + w.val, by have := w.isLt; omega,
        Or.inr (Or.inr ⟨⟨by omega, by have := w.isLt; omega⟩, by rwa [hw], by rwa [hw]⟩)⟩

/-- **Exact evaluation semantics of `BalancedContraction.circuit`**: agrees identically with
`balancedCircuit.Eval .output` for any `stay`/`pushPop` relations matching the base truth tables
on input `x`. -/
theorem eval_circuit_eq_true_iff (n S R : ℕ) (sp : Spec) (hS : 1 ≤ S) (hstart : sp.start < S)
    (x : BitString n) (stay : Fin S → Fin S → Prop) (pp : Fin S → Fin S → Fin S → Fin S → Prop)
    (hP0 : ∀ u v : Fin S,
      (if (List.ofFn x).getD (sp.pQuery u.val v.val) false
        then sp.pTruth u.val v.val true else sp.pTruth u.val v.val false) = true ↔
        u = v ∨ stay u v)
    (hQ0 : ∀ u v a b : Fin S,
      (if (List.ofFn x).getD (sp.qQuery1 u.val v.val a.val b.val) false then
          (if (List.ofFn x).getD (sp.qQuery2 u.val v.val a.val b.val) false
            then sp.qTruth u.val v.val a.val b.val true true
            else sp.qTruth u.val v.val a.val b.val true false)
        else
          (if (List.ofFn x).getD (sp.qQuery2 u.val v.val a.val b.val) false
            then sp.qTruth u.val v.val a.val b.val false true
            else sp.qTruth u.val v.val a.val b.val false false)) = true ↔
        (u = a ∧ v = b) ∨ pp u a b v) :
    (circuit n S R sp hS hstart).eval interpretation x 0 = true ↔
      (balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true)
        stay pp R).Eval .output := by
  let B := balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true) stay pp R
  set gs := gates n S R sp
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hS hstart
  have hround : ∀ r (hr : r < R + 1),
      (∀ u v : Fin S,
        (evalCode interpretation false (List.ofFn x) gs).getD (pWire n S r u.val v.val) false =
          true ↔ B.Eval (.orP ⟨r, hr⟩ u v)) ∧
      (∀ u v a b : Fin S,
        (evalCode interpretation false (List.ofFn x) gs).getD
          (qWire n S r u.val v.val a.val b.val) false = true ↔ B.Eval (.orQ ⟨r, hr⟩ u v a b)) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun u v => ?_, fun u v a b => ?_⟩
      · have hev := eval_oneBitGate x hwf (getElem?_gates_baseP (R := R) (sp := sp) u.isLt v.isLt)
        rw [show pWire n S 0 u.val v.val = n + (u.val * S + v.val) from rfl, hev,
          balancedCircuit_eval_orP_zero]
        exact hP0 u v
      · have hev := eval_twoBitGate x hwf fun off hoff =>
          getElem?_gates_baseQ (R := R) (sp := sp) u.isLt v.isLt a.isLt b.isLt hoff
        rw [show qWire n S 0 u.val v.val a.val b.val =
            n + (S * S + quadIdx S u.val v.val a.val b.val * 6 + 5) from rfl,
          hev, balancedCircuit_eval_orQ_zero]
        exact hQ0 u v a b
    | succ r ih =>
      obtain ⟨ihP, ihQ⟩ := ih (by omega)
      exact ⟨fun u v => eval_roundP_iff hS hwf x (by omega) hr ihP ihQ u v
          (balancedCircuit_eval_orP_succ hr u v),
        fun u v a b => eval_roundQ_iff hS hwf x (by omega) hr ihP ihQ u v a b
          (balancedCircuit_eval_orQ_succ hr u v a b)⟩
  have hP2 : 2 ≤ treeLeaves S := two_le_treeLeaves hS
  have hM_lt : S * S + 2 * S < 2 ^ treeHeight S := lt_treeLeaves S
  rw [Circuit.eval_eq_getD _ interpretation false x 0,
    circuit_outputs_zero_toNat (code_circuit n S R sp hS hstart),
    congrArg Prod.fst (code_circuit n S R sp hS hstart),
    show outWire n S R = n + (outOffset S R + (2 * 2 ^ treeHeight S - 2)) by
      dsimp only [outWire, treeSize, treeLeaves]; omega]
  rw [eval_rheapOrTree_eq_true_iff (h := treeHeight S) (base := outOffset S R) x hwf
    (P := fun j => ∃ hj : j < S,
      sp.accept j = true ∧ B.Eval (.orP (Fin.last R) ⟨sp.start, hstart⟩ ⟨j, hj⟩))
    (fun j hj => by
      have hjts : j < treeSize S := by dsimp only [treeSize, treeLeaves]; omega
      have hg := getElem?_gates_out (n := n) (R := R) (sp := sp) hjts
      rw [ite_eq_left (show j < treeLeaves S from hj)] at hg
      by_cases hjS : j < S
      · rw [ite_eq_left hjS] at hg
        by_cases hacc : sp.accept j = true
        · rw [ite_eq_left hacc] at hg
          rw [evalCode_or_self_iff x hwf hg,
            (hround R (Nat.lt_succ_self R)).1 ⟨sp.start, hstart⟩ ⟨j, hjS⟩]
          exact ⟨fun h => ⟨hjS, hacc, h⟩, fun ⟨_, _, h⟩ => h⟩
        · rw [ite_eq_right hacc] at hg
          exact ⟨fun h => absurd h (evalCode_const_false_ne x hwf hg),
            fun ⟨_, h, _⟩ => absurd h hacc⟩
      · rw [ite_eq_right hjS] at hg
        exact ⟨fun h => absurd h (evalCode_const_false_ne x hwf hg), fun ⟨h, _⟩ => absurd h hjS⟩)
    (fun j hge hjlt => by
      have h := getElem?_gates_out (n := n) (R := R) (sp := sp) hjlt
      rw [ite_eq_right (show ¬ j < treeLeaves S from Nat.not_lt.mpr hge)] at h
      simpa only [treeLeaves, Nat.add_assoc] using h),
    balancedCircuit_eval_output_iff]
  constructor
  · rintro ⟨j, -, hjS, hacc, hp⟩
    exact ⟨⟨j, hjS⟩, hacc, hp⟩
  · rintro ⟨v, hacc, hp⟩
    exact ⟨v.val, by have := v.isLt; omega, v.isLt, hacc, hp⟩

/-! ### Linear-workspace certificates for `BalancedContraction` -/

section Space

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem unaryGate_inSpace (op : Op) {a : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x => (op, [a x])) encIn encGate Bs :=
  budget_prod (budget_const (encB := encOp) op)
    ((budget_comp_linear (ComputableInSpace.delimit encNat) ha).of_enc_eq fun _ => by
      simp only [encList_cons, encList_nil, List.append_nil, encBits_apply])

private theorem oneBitGate_inSpace {n q : α → ℕ} {f0 f1 : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hq : ComputableInSpace q encIn encNat Bs)
    (hf0 : ComputableInSpace f0 encIn encBool Bs)
    (hf1 : ComputableInSpace f1 encIn encBool Bs) :
    ComputableInSpace (fun x => oneBitGate (n x) (q x) (f0 x) (f1 x)) encIn encGate Bs := by
  have hlt := budget_natLt hq hn
  have hT : ComputableInSpace (fun _ : α => (Op.const true, ([] : List ℕ))) encIn encGate Bs :=
    budget_const _
  have hF : ComputableInSpace (fun _ : α => (Op.const false, ([] : List ℕ))) encIn encGate Bs :=
    budget_const _
  simpa only [oneBitGate, decide_eq_true_eq] using
    budget_ite hf0 (budget_ite hf1 hT (budget_ite hlt (unaryGate_inSpace .not hq) hT))
      (budget_ite hf1 (budget_ite hlt (binaryGate_inSpace .or hq hq) hF) hF)

private theorem twoBitGate_inSpace {n base q1 q2 off : α → ℕ} {f00 f01 f10 f11 : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hbase : ComputableInSpace base encIn encNat Bs)
    (hq1 : ComputableInSpace q1 encIn encNat Bs)
    (hq2 : ComputableInSpace q2 encIn encNat Bs)
    (hf00 : ComputableInSpace f00 encIn encBool Bs)
    (hf01 : ComputableInSpace f01 encIn encBool Bs)
    (hf10 : ComputableInSpace f10 encIn encBool Bs)
    (hf11 : ComputableInSpace f11 encIn encBool Bs)
    (hoff : ComputableInSpace off encIn encNat Bs) :
    ComputableInSpace
      (fun x => twoBitGate (n x) (base x) (q1 x) (q2 x) (f00 x) (f01 x) (f10 x) (f11 x) (off x))
      encIn encGate Bs := by
  have hnb := budget_natAdd hn hbase
  have hlt := budget_natLt hq1 hn
  simpa only [twoBitGate, decide_eq_true_eq] using
    budget_ite (budget_natEq hoff (budget_const 0)) (oneBitGate_inSpace hn hq2 hf00 hf01)
      (budget_ite (budget_natEq hoff (budget_const 1)) (oneBitGate_inSpace hn hq2 hf10 hf11)
        (budget_ite (budget_natEq hoff (budget_const 2))
          (budget_ite hlt (unaryGate_inSpace .not hq1)
            (budget_const (encB := encGate) (Op.const true, [])))
          (budget_ite (budget_natEq hoff (budget_const 3))
            (binaryGate_inSpace .and
              (budget_natAdd hnb (budget_const 2)) (budget_natAdd hnb (budget_const 0)))
            (budget_ite (budget_natEq hoff (budget_const 4))
              (budget_ite hlt (binaryGate_inSpace .and hq1 (budget_natAdd hnb (budget_const 1)))
                (budget_const (encB := encGate) (Op.const false, [])))
              (binaryGate_inSpace .or
                (budget_natAdd hnb (budget_const 3)) (budget_natAdd hnb (budget_const 4)))))))

private theorem treeHeight_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => treeHeight (S x)) encIn encNat Bs := by
  unfold treeHeight maxFanIn
  exact budget_comp_linear natSize
    (budget_natAdd (budget_natMul hS hS) (budget_natMul (budget_const 2) hS))

private theorem treeLeaves_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => treeLeaves (S x)) encIn encNat Bs := by
  obtain ⟨c, hc⟩ :=
    (budget_natAdd (budget_natMul hS hS) (budget_natMul (budget_const 2) hS)).length_le
  refine budget_natPow_variable (budget_const 2) (treeHeight_inSpace hS) ⟨3 * c + 4, fun x => ?_⟩
  have hle : treeHeight (S x) ≤ c * (Bs x + 1) := by
    simpa only [treeHeight, maxFanIn, length_encNat_eq_size] using hc x
  have hsize_le : (encNat (treeHeight (S x))).length ≤ treeHeight (S x) := by
    rw [length_encNat_eq_size]; exact Nat.size_le_self _
  rw [show (encNat 2).length = 2 by decide]
  nlinarith

private theorem treeSize_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => treeSize (S x)) encIn encNat Bs :=
  budget_natSub (budget_natMul (budget_const 2) (treeLeaves_inSpace hS)) (budget_const 1)

private theorem baseSize_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => baseSize (S x)) encIn encNat Bs :=
  have hS2 := budget_natMul hS hS
  budget_natAdd hS2 (budget_natMul (budget_const 6) (budget_natMul hS2 hS2))

private theorem roundPSize_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => roundPSize (S x)) encIn encNat Bs :=
  budget_natMul (budget_natMul hS hS) (treeSize_inSpace hS)

private theorem roundQSize_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => roundQSize (S x)) encIn encNat Bs :=
  have hS2 := budget_natMul hS hS
  budget_natMul (budget_natMul hS2 hS2) (treeSize_inSpace hS)

private theorem roundSize_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => roundSize (S x)) encIn encNat Bs :=
  budget_natAdd (roundPSize_inSpace hS) (roundQSize_inSpace hS)

private theorem outOffset_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => outOffset (S x) (R x)) encIn encNat Bs :=
  budget_natAdd (baseSize_inSpace hS) (budget_natMul hR (roundSize_inSpace hS))

private theorem numGates_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => numGates (S x) (R x)) encIn encNat Bs :=
  budget_natAdd (outOffset_inSpace hS hR) (treeSize_inSpace hS)

private theorem outWire_inSpace {n S R : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => outWire (n x) (S x) (R x)) encIn encNat Bs :=
  budget_natAdd (budget_natAdd hn (outOffset_inSpace hS hR))
    (budget_natSub (treeSize_inSpace hS) (budget_const 1))

private theorem quadIdx_inSpace {S u v x y : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hx : ComputableInSpace x encIn encNat Bs)
    (hy : ComputableInSpace y encIn encNat Bs) :
    ComputableInSpace (fun a => quadIdx (S a) (u a) (v a) (x a) (y a)) encIn encNat Bs :=
  budget_natAdd
    (budget_natMul
      (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hu hS) hv) hS) hx) hS) hy

private theorem quadDecode_inSpace {S q : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hq : ComputableInSpace q encIn encNat Bs) :
    ComputableInSpace (fun x => ((q x / S x) / S x) / S x) encIn encNat Bs ∧
    ComputableInSpace (fun x => ((q x / S x) / S x) % S x) encIn encNat Bs ∧
    ComputableInSpace (fun x => (q x / S x) % S x) encIn encNat Bs ∧
    ComputableInSpace (fun x => q x % S x) encIn encNat Bs :=
  let hq1 := budget_natDiv hq hS
  let hq2 := budget_natDiv hq1 hS
  ⟨budget_natDiv hq2 hS, budget_natMod hq2 hS, budget_natMod hq1 hS, budget_natMod hq hS⟩

private theorem rheapOrGate_inSpace {base j tl : α → ℕ}
    (hbase : ComputableInSpace base encIn encNat Bs) (hj : ComputableInSpace j encIn encNat Bs)
    (htl : ComputableInSpace tl encIn encNat Bs) :
    ComputableInSpace
      (fun a => (Op.or, [base a + 2 * (j a - tl a), base a + 2 * (j a - tl a) + 1]))
      encIn encGate Bs :=
  have hw := budget_natAdd hbase (budget_natMul (budget_const 2) (budget_natSub hj htl))
  binaryGate_inSpace .or hw (budget_natAdd hw (budget_const 1))

private theorem pWire_inSpace {n S r u v : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hS : ComputableInSpace S encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x => pWire (n x) (S x) (r x) (u x) (v x)) encIn encNat Bs := by
  have huv := budget_natAdd (budget_natMul hu hS) hv
  have hts := treeSize_inSpace hS
  have hsucc := budget_natAdd
    (budget_natAdd
      (budget_natAdd (baseSize_inSpace hS)
        (budget_natMul (budget_natSub hr (budget_const 1)) (roundSize_inSpace hS)))
      (budget_natMul huv hts))
    (budget_natSub hts (budget_const 1))
  have hidx : ComputableInSpace (fun x => pGateIdx (S x) (r x) (u x) (v x)) encIn encNat Bs := by
    simpa only [pGateIdx, decide_eq_true_eq] using
      budget_ite (budget_natEq hr (budget_const 0)) huv hsucc
  exact budget_natAdd hn hidx

private theorem qWire_inSpace {n S r u v x y : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hS : ComputableInSpace S encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hx : ComputableInSpace x encIn encNat Bs)
    (hy : ComputableInSpace y encIn encNat Bs) :
    ComputableInSpace (fun a => qWire (n a) (S a) (r a) (u a) (v a) (x a) (y a))
      encIn encNat Bs := by
  have hq := quadIdx_inSpace hS hu hv hx hy
  have h0 := budget_natAdd
    (budget_natAdd (budget_natMul hS hS) (budget_natMul hq (budget_const 6))) (budget_const 5)
  have hts := treeSize_inSpace hS
  have hsucc := budget_natAdd
    (budget_natAdd
      (budget_natAdd
        (budget_natAdd (baseSize_inSpace hS)
          (budget_natMul (budget_natSub hr (budget_const 1)) (roundSize_inSpace hS)))
        (roundPSize_inSpace hS))
      (budget_natMul hq hts))
    (budget_natSub hts (budget_const 1))
  have hidx : ComputableInSpace (fun a => qGateIdx (S a) (r a) (u a) (v a) (x a) (y a))
      encIn encNat Bs := by
    simpa only [qGateIdx, decide_eq_true_eq] using
      budget_ite (budget_natEq hr (budget_const 0)) h0 hsucc
  exact budget_natAdd hn hidx

private theorem gateCode_inSpace {n S R i : α → ℕ} {sp : ℕ → Spec}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs)
    (hi : ComputableInSpace i encIn encNat Bs)
    (hstart : ComputableInSpace (fun a => (sp (n a)).start) encIn encNat Bs)
    (haccept : ∀ {v : α → ℕ}, ComputableInSpace v encIn encNat Bs →
      ComputableInSpace (fun a => (sp (n a)).accept (v a)) encIn encBool Bs)
    (hpQ : ∀ {u v : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs →
      ComputableInSpace (fun a => (sp (n a)).pQuery (u a) (v a)) encIn encNat Bs)
    (hpT : ∀ (b : Bool) {u v : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs →
      ComputableInSpace (fun a => (sp (n a)).pTruth (u a) (v a) b) encIn encBool Bs)
    (hqQ1 : ∀ {u v x y : α → ℕ},
      ComputableInSpace u encIn encNat Bs → ComputableInSpace v encIn encNat Bs →
      ComputableInSpace x encIn encNat Bs → ComputableInSpace y encIn encNat Bs →
      ComputableInSpace (fun a => (sp (n a)).qQuery1 (u a) (v a) (x a) (y a)) encIn encNat Bs)
    (hqQ2 : ∀ {u v x y : α → ℕ},
      ComputableInSpace u encIn encNat Bs → ComputableInSpace v encIn encNat Bs →
      ComputableInSpace x encIn encNat Bs → ComputableInSpace y encIn encNat Bs →
      ComputableInSpace (fun a => (sp (n a)).qQuery2 (u a) (v a) (x a) (y a)) encIn encNat Bs)
    (hqT : ∀ (b1 b2 : Bool) {u v x y : α → ℕ},
      ComputableInSpace u encIn encNat Bs → ComputableInSpace v encIn encNat Bs →
      ComputableInSpace x encIn encNat Bs → ComputableInSpace y encIn encNat Bs →
      ComputableInSpace (fun a => (sp (n a)).qTruth (u a) (v a) (x a) (y a) b1 b2)
        encIn encBool Bs) :
    ComputableInSpace (fun a => gateCode (n a) (S a) (R a) (sp (n a)) (i a)) encIn encGate Bs := by
  have hSS := budget_natMul hS hS
  have hBS := baseSize_inSpace hS
  have hOO := outOffset_inSpace hS hR
  have hRS := roundSize_inSpace hS
  have hRP := roundPSize_inSpace hS
  have hTS := treeSize_inSpace hS
  have hTL := treeLeaves_inSpace hS
  have hF : ComputableInSpace (fun _ : α => (Op.const false, ([] : List ℕ))) encIn encGate Bs :=
    budget_const _
  -- Branch 1: base P
  have hu1 := budget_natDiv hi hS
  have hv1 := budget_natMod hi hS
  have hb1 := oneBitGate_inSpace hn (hpQ hu1 hv1) (hpT false hu1 hv1) (hpT true hu1 hv1)
  -- Branch 2: base Q
  have hi'2 := budget_natSub hi hSS
  have hqIdx2 := budget_natDiv hi'2 (budget_const 6)
  obtain ⟨hu2, hv2, hx2, hy2⟩ := quadDecode_inSpace hS hqIdx2
  have hb2 := twoBitGate_inSpace hn (budget_natAdd hSS (budget_natMul hqIdx2 (budget_const 6)))
    (hqQ1 hu2 hv2 hx2 hy2) (hqQ2 hu2 hv2 hx2 hy2)
    (hqT false false hu2 hv2 hx2 hy2) (hqT false true hu2 hv2 hx2 hy2)
    (hqT true false hu2 hv2 hx2 hy2) (hqT true true hu2 hv2 hx2 hy2)
    (budget_natMod hi'2 (budget_const 6))
  -- Branch 3: rounds
  have hi'3 := budget_natSub hi hBS
  have hr3 := budget_natDiv hi'3 hRS
  have hrem3 := budget_natMod hi'3 hRS
  have hbase3 := budget_natAdd (budget_natAdd hn hBS) (budget_natMul hr3 hRS)
  -- Branch 3a: round P
  have hpair3 := budget_natDiv hrem3 hTS
  have hj3a := budget_natMod hrem3 hTS
  have hja := budget_natDiv hj3a hS
  have hjb := budget_natMod hj3a hS
  have hb3a := budget_ite (budget_natLt hj3a hTL)
    (budget_ite (budget_natLt hj3a hSS)
      (binaryGate_inSpace .and
        (qWire_inSpace hn hS hr3 (budget_natDiv hpair3 hS) (budget_natMod hpair3 hS) hja hjb)
        (pWire_inSpace hn hS hr3 hja hjb)) hF)
    (rheapOrGate_inSpace (budget_natAdd hbase3 (budget_natMul hpair3 hTS)) hj3a hTL)
  -- Branch 3b: round Q
  have hremQ := budget_natSub hrem3 hRP
  have hqIdx3 := budget_natDiv hremQ hTS
  have hj3b := budget_natMod hremQ hTS
  obtain ⟨hu3, hv3, hx3, hy3⟩ := quadDecode_inSpace hS hqIdx3
  have hwL := budget_natSub hj3b hSS
  have hSSS := budget_natAdd hSS hS
  have hwR := budget_natSub hj3b hSSS
  have hb3b := budget_ite (budget_natLt hj3b hTL)
    (budget_ite (budget_natLt hj3b hSS)
      (binaryGate_inSpace .and
        (qWire_inSpace hn hS hr3 hu3 hv3 (budget_natDiv hj3b hS) (budget_natMod hj3b hS))
        (qWire_inSpace hn hS hr3 (budget_natDiv hj3b hS) (budget_natMod hj3b hS) hx3 hy3))
      (budget_ite (budget_natLt hj3b hSSS)
        (binaryGate_inSpace .and (pWire_inSpace hn hS hr3 hu3 hwL)
          (qWire_inSpace hn hS hr3 hwL hv3 hx3 hy3))
        (budget_ite (budget_natLt hj3b (budget_natAdd hSS (budget_natMul (budget_const 2) hS)))
          (binaryGate_inSpace .and (qWire_inSpace hn hS hr3 hu3 hwR hx3 hy3)
            (pWire_inSpace hn hS hr3 hwR hv3)) hF)))
    (rheapOrGate_inSpace
      (budget_natAdd (budget_natAdd hbase3 hRP) (budget_natMul hqIdx3 hTS)) hj3b hTL)
  -- Branch 4: output tree
  have hj4 := budget_natSub hi hOO
  have hp4 := pWire_inSpace hn hS hR hstart hj4
  have hb4 := budget_ite (budget_natLt hj4 hTL)
    (budget_ite (budget_natLt hj4 hS)
      (budget_ite (haccept hj4) (binaryGate_inSpace .or hp4 hp4) hF) hF)
    (rheapOrGate_inSpace (budget_natAdd hn hOO) hj4 hTL)
  simpa only [gateCode, decide_eq_true_eq] using
    budget_ite (budget_natLt hi hSS) hb1
      (budget_ite (budget_natLt hi hBS) hb2
        (budget_ite (budget_natLt hi hOO) (budget_ite (budget_natLt hrem3 hRP) hb3a hb3b) hb4))

end Space

end BalancedContraction

/-! ### Unbounded fan-in (`AC`) balanced tree-contraction circuit -/

section UnboundedContraction

private def toUnbGate (g : Op × List ℕ) : Unbounded.Op × List ℕ :=
  (Unbounded.deMorganOp g.1, g.2)

private theorem toUnbGate_wf {n k : ℕ} {g : Op × List ℕ}
    (h : g.2.length = signature.Arity g.1 ∧ ∀ w ∈ g.2, w < n + k) :
    (toUnbGate g).2.length = Unbounded.signature.Arity (toUnbGate g).1 ∧
      ∀ w ∈ (toUnbGate g).2, w < n + k := by
  rcases g with ⟨op, args⟩
  refine ⟨h.1.trans ?_, h.2⟩
  cases op with
  | const b => cases b <;> rfl
  | not | and | or => rfl

private theorem circuit_depth_eq_getD_evalCode {σ : Signature} {n : ℕ} (c : Circuit σ n 1) :
    c.depth =
      (evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) c.code.1).getD
        (c.outputs 0).toNat 0 := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_eq_sup]
  have hsup : (Finset.univ.sup fun j : Fin 1 => c.program.wireDepthsWith 1 (c.outputs j)) =
      c.program.wireDepthsWith 1 (c.outputs 0) :=
    le_antisymm (Finset.sup_le fun j _ => by fin_cases j; exact le_rfl)
      (Finset.le_sup (f := fun j : Fin 1 => c.program.wireDepthsWith 1 (c.outputs j))
        (Finset.mem_univ 0))
  rw [hsup, Circuit.code, Program.wireDepthsWith_one]
  have hev := c.program.evalCode_code (depthInterpretation (σ := σ) 1) 0 (fun _ => 0)
  rw [List.ofFn_const] at hev
  rw [hev, ← List.ofFn_const, Wire.getD_append_toNat]
  rw [← Program.wireDepthsWith_one]
  rfl

private def acRoundSize (S : ℕ) : ℕ :=
  let S2 := S * S
  let S4 := S2 * S2
  S4 + S2 + S4 * S2 + S4 * S + S4 * S + S4

private def acOutOffset (S R : ℕ) : ℕ :=
  BalancedContraction.baseSize S + R * acRoundSize S

private def acNumGates (S R : ℕ) : ℕ :=
  acOutOffset S R + S + 1

private def acPGateIdx (S r u v : ℕ) : ℕ :=
  if r = 0 then u * S + v
  else
    let S2 := S * S
    let S4 := S2 * S2
    BalancedContraction.baseSize S + (r - 1) * acRoundSize S + S4 + (u * S + v)

private def acQGateIdx (S r u v x y : ℕ) : ℕ :=
  if r = 0 then S * S + BalancedContraction.quadIdx S u v x y * 6 + 5
  else
    let S2 := S * S
    let S4 := S2 * S2
    BalancedContraction.baseSize S + (r - 1) * acRoundSize S +
      (S4 + S2 + S4 * S2 + S4 * S + S4 * S) + BalancedContraction.quadIdx S u v x y

private def acPWire (n S r u v : ℕ) : ℕ := n + acPGateIdx S r u v

private def acQWire (n S r u v x y : ℕ) : ℕ := n + acQGateIdx S r u v x y

private def acOutWire (n S R : ℕ) : ℕ := n + acOutOffset S R + S

private theorem acPGateIdx_lt_round {S r u v : ℕ} (hu : u < S) (hv : v < S) :
    acPGateIdx S r u v < BalancedContraction.baseSize S + r * acRoundSize S := by
  cases r with
  | zero =>
    simp only [acPGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero, BalancedContraction.baseSize]
    nlinarith
  | succ r =>
    simp only [acPGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have huv : u * S + v < S * S := by nlinarith
    have hr : (r + 1) * acRoundSize S = r * acRoundSize S + acRoundSize S := by
      rw [Nat.add_mul, Nat.one_mul]
    dsimp only [acRoundSize] at hr ⊢
    omega

private theorem acQGateIdx_lt_round {S r u v x y : ℕ}
    (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    acQGateIdx S r u v x y < BalancedContraction.baseSize S + r * acRoundSize S := by
  have hq := BalancedContraction.quadIdx_lt hu hv hx hy
  cases r with
  | zero =>
    simp only [acQGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero, BalancedContraction.baseSize]
    omega
  | succ r =>
    simp only [acQGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hr : (r + 1) * acRoundSize S = r * acRoundSize S + acRoundSize S := by
      rw [Nat.add_mul, Nat.one_mul]
    dsimp only [acRoundSize] at hr ⊢
    omega

private def acGateCode (n S R : ℕ) (sp : BalancedContraction.Spec) (i : ℕ) :
    Unbounded.Op × List ℕ :=
  let S2 := S * S
  let S4 := S2 * S2
  if i < S2 then
    toUnbGate (oneBitGate n (sp.pQuery (i / S) (i % S))
      (sp.pTruth (i / S) (i % S) false) (sp.pTruth (i / S) (i % S) true))
  else if i < BalancedContraction.baseSize S then
    let i' := i - S2
    let qIdx := i' / 6
    let off := i' % 6
    let base := S2 + qIdx * 6
    let y := qIdx % S
    let q1 := qIdx / S
    let x := q1 % S
    let q2 := q1 / S
    let v := q2 % S
    let u := q2 / S
    toUnbGate (twoBitGate n base (sp.qQuery1 u v x y) (sp.qQuery2 u v x y)
      (sp.qTruth u v x y false false) (sp.qTruth u v x y false true)
      (sp.qTruth u v x y true false) (sp.qTruth u v x y true true) off)
  else if i < acOutOffset S R then
    let i' := i - BalancedContraction.baseSize S
    let r := i' / acRoundSize S
    let rem := i' % acRoundSize S
    let rBase := n + BalancedContraction.baseSize S + r * acRoundSize S
    if rem < S4 then
      let y := rem % S
      let q1 := rem / S
      let x := q1 % S
      let q2 := q1 / S
      let v := q2 % S
      let u := q2 / S
      (.and 2, [acQWire n S r u v x y, acPWire n S r x y])
    else if rem < S4 + S2 then
      let pairIdx := rem - S4
      (.or S2, (List.range S2).map fun j => rBase + pairIdx * S2 + j)
    else if rem < S4 + S2 + S4 * S2 then
      let idx := rem - (S4 + S2)
      let qIdx := idx / S2
      let ab := idx % S2
      let y := qIdx % S
      let q1 := qIdx / S
      let x := q1 % S
      let q2 := q1 / S
      let v := q2 % S
      let u := q2 / S
      let a := ab / S
      let b := ab % S
      (.and 2, [acQWire n S r u v a b, acQWire n S r a b x y])
    else if rem < S4 + S2 + S4 * S2 + S4 * S then
      let idx := rem - (S4 + S2 + S4 * S2)
      let qIdx := idx / S
      let w := idx % S
      let y := qIdx % S
      let q1 := qIdx / S
      let x := q1 % S
      let q2 := q1 / S
      let v := q2 % S
      let u := q2 / S
      (.and 2, [acPWire n S r u w, acQWire n S r w v x y])
    else if rem < S4 + S2 + S4 * S2 + S4 * S + S4 * S then
      let idx := rem - (S4 + S2 + S4 * S2 + S4 * S)
      let qIdx := idx / S
      let w := idx % S
      let y := qIdx % S
      let q1 := qIdx / S
      let x := q1 % S
      let q2 := q1 / S
      let v := q2 % S
      let u := q2 / S
      (.and 2, [acQWire n S r u w x y, acPWire n S r w v])
    else
      let qIdx := rem - (S4 + S2 + S4 * S2 + S4 * S + S4 * S)
      let oC := rBase + S4 + S2 + qIdx * S2
      let oL := rBase + S4 + S2 + S4 * S2 + qIdx * S
      let oR := rBase + S4 + S2 + S4 * S2 + S4 * S + qIdx * S
      (.or (S2 + S + S),
        ((List.range S2).map (oC + ·)) ++ ((List.range S).map (oL + ·)) ++
          ((List.range S).map (oR + ·)))
  else
    let j := i - acOutOffset S R
    if j < S then
      if sp.accept j then (.and 2, [acPWire n S R sp.start j, acPWire n S R sp.start j])
      else (.or 0, [])
    else
      (.or S, (List.range S).map fun v => n + acOutOffset S R + v)

private def acGates (n S R : ℕ) (sp : BalancedContraction.Spec) :
    List (Unbounded.Op × List ℕ) :=
  (List.range (acNumGates S R)).map (acGateCode n S R sp)

private theorem unb_wf_and2 {w1 w2 k : ℕ} (h1 : w1 < k) (h2 : w2 < k) :
    [w1, w2].length = Unbounded.signature.Arity (.and 2) ∧ ∀ w ∈ [w1, w2], w < k :=
  ⟨rfl, fun _ hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption⟩

private theorem unb_wf_or_range {m k : ℕ} {f : ℕ → ℕ} (hf : ∀ j < m, f j < k) :
    ((List.range m).map f).length = Unbounded.signature.Arity (.or m) ∧
      ∀ w ∈ (List.range m).map f, w < k :=
  ⟨by simp, fun _ hw => by
    simp only [List.mem_map, List.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩
    exact hf j hj⟩

private theorem isCodeFrom_acGates_round {n S R i : ℕ} {sp : BalancedContraction.Spec} (hS : 1 ≤ S)
    (h1 : ¬ i < S * S) (h2 : ¬ i < BalancedContraction.baseSize S) (h3 : i < acOutOffset S R) :
    (acGateCode n S R sp i).2.length = (acGateCode n S R sp i).1.arity ∧
      ∀ w ∈ (acGateCode n S R sp i).2, w < n + i := by
  dsimp only [acGateCode]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have hS2pos : 0 < S * S := Nat.mul_pos hS hS
  have hS4pos : 0 < (S * S) * (S * S) := Nat.mul_pos hS2pos hS2pos
  have hrs : 0 < acRoundSize S := by
    dsimp only [acRoundSize]
    omega
  set i' := i - BalancedContraction.baseSize S
  set r := i' / acRoundSize S
  set rem := i' % acRoundSize S
  have hrem_lt : rem < acRoundSize S := Nat.mod_lt i' hrs
  have hi_decomp : i = BalancedContraction.baseSize S + r * acRoundSize S + rem := by
    have h1' : r * acRoundSize S + rem = i' := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod i' (acRoundSize S)
    omega
  have hpW {u v : ℕ} (hu : u < S) (hv : v < S) : acPWire n S r u v < n + i := by
    have := acPGateIdx_lt_round (r := r) hu hv
    dsimp only [acPWire]
    omega
  have hqW {u v x y : ℕ} (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
      acQWire n S r u v x y < n + i := by
    have := acQGateIdx_lt_round (r := r) hu hv hx hy
    dsimp only [acQWire]
    omega
  by_cases hr1 : rem < (S * S) * (S * S)
  · rw [ite_eq_left hr1]
    obtain ⟨hy, hx, hv, hu⟩ := BalancedContraction.quadIdx_decomp_lt hS hr1
    exact unb_wf_and2 (hqW hu hv hx hy) (hpW hx hy)
  · rw [ite_eq_right hr1]
    by_cases hr2 : rem < (S * S) * (S * S) + S * S
    · rw [ite_eq_left hr2]
      exact unb_wf_or_range fun j hj => by
        have hp : rem - (S * S) * (S * S) < S * S := by omega
        have hmul : (rem - (S * S) * (S * S)) * (S * S) + j < (S * S) * (S * S) := by nlinarith
        omega
    · rw [ite_eq_right hr2]
      by_cases hr3 : rem < (S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S)
      · rw [ite_eq_left hr3]
        set idx := rem - ((S * S) * (S * S) + S * S)
        have hidx : idx < (S * S) * (S * S) * (S * S) := by omega
        have hqIdx : idx / (S * S) < (S * S) * (S * S) :=
          Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hidx)
        have hab : idx % (S * S) < S * S := Nat.mod_lt _ hS2pos
        obtain ⟨hy, hx, hv, hu⟩ := BalancedContraction.quadIdx_decomp_lt hS hqIdx
        exact unb_wf_and2 (hqW hu hv (Nat.div_lt_of_lt_mul hab) (Nat.mod_lt _ hS))
          (hqW (Nat.div_lt_of_lt_mul hab) (Nat.mod_lt _ hS) hx hy)
      · rw [ite_eq_right hr3]
        by_cases hr4 : rem < (S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
            (S * S) * (S * S) * S
        · rw [ite_eq_left hr4]
          set idx := rem - ((S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S))
          have hqIdx : idx / S < (S * S) * (S * S) :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          obtain ⟨hy, hx, hv, hu⟩ := BalancedContraction.quadIdx_decomp_lt hS hqIdx
          exact unb_wf_and2 (hpW hu (Nat.mod_lt idx hS)) (hqW (Nat.mod_lt idx hS) hv hx hy)
        · rw [ite_eq_right hr4]
          by_cases hr5 : rem < (S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
              (S * S) * (S * S) * S + (S * S) * (S * S) * S
          · rw [ite_eq_left hr5]
            set idx := rem - ((S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
              (S * S) * (S * S) * S)
            have hqIdx : idx / S < (S * S) * (S * S) :=
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            obtain ⟨hy, hx, hv, hu⟩ := BalancedContraction.quadIdx_decomp_lt hS hqIdx
            exact unb_wf_and2 (hqW hu (Nat.mod_lt idx hS) hx hy) (hpW (Nat.mod_lt idx hS) hv)
          · rw [ite_eq_right hr5]
            set qIdx := rem - ((S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
              (S * S) * (S * S) * S + (S * S) * (S * S) * S)
            have hqIdx : qIdx < (S * S) * (S * S) := by
              dsimp only [acRoundSize] at hrem_lt
              omega
            refine ⟨by simp only [List.length_append, List.length_map, List.length_range],
              fun w hw => ?_⟩
            simp only [List.mem_append, List.mem_map, List.mem_range] at hw
            rcases hw with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · have : qIdx * (S * S) + j < (S * S) * (S * S) * (S * S) := by nlinarith
              omega
            · have : qIdx * S + j < (S * S) * (S * S) * S := by nlinarith
              omega
            · have : qIdx * S + j < (S * S) * (S * S) * S := by nlinarith
              omega

private theorem isCodeFrom_acGates {n S R : ℕ} {sp : BalancedContraction.Spec} (hS : 1 ≤ S)
    (hstart : sp.start < S) :
    Program.IsCodeFrom Unbounded.signature n 0 (acGates n S R sp) := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  simp only [acGates, List.length_map, List.length_range] at hi
  simp only [acGates, List.getElem_map, List.getElem_range, Nat.add_zero]
  by_cases h1 : i < S * S
  · dsimp only [acGateCode]
    rw [ite_eq_left h1]
    exact toUnbGate_wf BalancedContraction.basePGate_wf
  · by_cases h2 : i < BalancedContraction.baseSize S
    · dsimp only [acGateCode]
      rw [ite_eq_right h1, ite_eq_left h2]
      exact toUnbGate_wf (BalancedContraction.baseQGate_wf h1)
    · by_cases h3 : i < acOutOffset S R
      · exact isCodeFrom_acGates_round hS h1 h2 h3
      · dsimp only [acGateCode]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        by_cases hjS : i - acOutOffset S R < S
        · rw [ite_eq_left hjS]
          by_cases hacc : sp.accept (i - acOutOffset S R) = true
          · rw [ite_eq_left hacc]
            have hp := acPGateIdx_lt_round (r := R) hstart hjS
            have hpW : acPWire n S R sp.start (i - acOutOffset S R) < n + i := by
              dsimp only [acPWire, acOutOffset] at hp h3 ⊢
              omega
            exact unb_wf_and2 hpW hpW
          · rw [ite_eq_right hacc]
            exact ⟨rfl, fun _ h => by cases h⟩
        · rw [ite_eq_right hjS]
          exact unb_wf_or_range fun v hv => by omega

private def acCircuit (n S R : ℕ) (sp : BalancedContraction.Spec) (hS : 1 ≤ S)
    (hstart : sp.start < S) : Circuit Unbounded.signature n 1 :=
  (Circuit.ofCode n 1 (acGates n S R sp, [acOutWire n S R])).get <| by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_acGates hS hstart, rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [acGates, List.length_map, List.length_range, acOutWire, acNumGates]
    omega

private theorem code_acCircuit (n S R : ℕ) (sp : BalancedContraction.Spec) (hS : 1 ≤ S)
    (hstart : sp.start < S) :
    (acCircuit n S R sp hS hstart).code = (acGates n S R sp, [acOutWire n S R]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private theorem size_acCircuit (n S R : ℕ) (sp : BalancedContraction.Spec) (hS : 1 ≤ S)
    (hstart : sp.start < S) :
    (acCircuit n S R sp hS hstart).size = acNumGates S R := by
  rw [← Circuit.length_code_fst, code_acCircuit]
  simp only [acGates, List.length_map, List.length_range]

private theorem getElem?_acGates {n S R : ℕ} {sp : BalancedContraction.Spec} {i : ℕ}
    (hi : i < acNumGates S R) :
    (acGates n S R sp)[i]? = some (acGateCode n S R sp i) := by
  simp only [acGates, List.getElem?_map, List.getElem?_range hi, Option.map_some]

private theorem deMorganOp_arity (op : Op) :
    Unbounded.signature.Arity (Unbounded.deMorganOp op) = signature.Arity op := by
  cases op with
  | const b => cases b <;> rfl
  | not | and | or => rfl

private theorem deMorganOp_interp : ∀ (op : Op)
    (vs : Fin (Unbounded.signature.Arity (Unbounded.deMorganOp op)) → Bool),
    Unbounded.interpretation (Unbounded.deMorganOp op) vs =
      interpretation op fun a => vs (Fin.cast (deMorganOp_arity op).symm a)
  | .const false, vs => (Unbounded.interpretation_or 0 vs).trans (by simp [interpretation])
  | .const true, vs => (Unbounded.interpretation_and 0 vs).trans (by simp [interpretation])
  | .not, _ => rfl
  | .and, vs => by
    let vs' : Fin 2 → Bool := vs
    refine (Unbounded.interpretation_and 2 vs').trans ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Fin.forall_fin_two]
    exact (Bool.and_eq_true _ _).symm.to_iff
  | .or, vs => by
    let vs' : Fin 2 → Bool := vs
    refine (Unbounded.interpretation_or 2 vs').trans ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Fin.exists_fin_two]
    exact (Bool.or_eq_true _ _).symm.to_iff

private theorem unb_eval_oneBit {n q : ℕ} {f0 f1 : Bool} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)} (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    {idx : ℕ} (hget : gs[idx]? = some (toUnbGate (oneBitGate n q f0 f1))) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + idx) false =
      if (List.ofFn x).getD q false then f1 else f0 :=
  eval_oneBitGate_gen Unbounded.interpretation Unbounded.deMorganOp deMorganOp_arity
    deMorganOp_interp x hwf hget

private theorem unb_eval_twoBit {n base q1 q2 : ℕ} {f00 f01 f10 f11 : Bool} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)} (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : ∀ off < 6,
      gs[base + off]? = some (toUnbGate (twoBitGate n base q1 q2 f00 f01 f10 f11 off))) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + (base + 5)) false =
      if (List.ofFn x).getD q1 false then
        (if (List.ofFn x).getD q2 false then f11 else f10)
      else
        (if (List.ofFn x).getD q2 false then f01 else f00) :=
  eval_twoBitGate_gen Unbounded.interpretation Unbounded.deMorganOp deMorganOp_arity
    deMorganOp_interp x hwf hget

private theorem ac_round_lt_out {S R r rem : ℕ} (hr : r < R) (hrem : rem < acRoundSize S) :
    BalancedContraction.baseSize S + r * acRoundSize S + rem < acOutOffset S R := by
  have hstep : (r + 1) * acRoundSize S ≤ R * acRoundSize S := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.one_mul] at hstep
  dsimp only [acOutOffset]; omega

private theorem getElem?_acGates_round_eq {n S R r rem : ℕ} {sp : BalancedContraction.Spec}
    (hr : r < R) (hrem : rem < acRoundSize S) :
    (acGates n S R sp)[BalancedContraction.baseSize S + r * acRoundSize S + rem]? =
      some (let S2 := S * S; let S4 := S2 * S2
        let rBase := n + BalancedContraction.baseSize S + r * acRoundSize S
        if rem < S4 then
          let y := rem % S; let x := (rem / S) % S; let v := ((rem / S) / S) % S
          let u := ((rem / S) / S) / S
          (.and 2, [acQWire n S r u v x y, acPWire n S r x y])
        else if rem < S4 + S2 then
          (.or S2, (List.range S2).map fun j => rBase + (rem - S4) * S2 + j)
        else if rem < S4 + S2 + S4 * S2 then
          let idx := rem - (S4 + S2); let qIdx := idx / S2; let ab := idx % S2
          let y := qIdx % S; let x := (qIdx / S) % S; let v := ((qIdx / S) / S) % S
          let u := ((qIdx / S) / S) / S
          (.and 2, [acQWire n S r u v (ab / S) (ab % S), acQWire n S r (ab / S) (ab % S) x y])
        else if rem < S4 + S2 + S4 * S2 + S4 * S then
          let idx := rem - (S4 + S2 + S4 * S2); let qIdx := idx / S; let w := idx % S
          let y := qIdx % S; let x := (qIdx / S) % S; let v := ((qIdx / S) / S) % S
          let u := ((qIdx / S) / S) / S
          (.and 2, [acPWire n S r u w, acQWire n S r w v x y])
        else if rem < S4 + S2 + S4 * S2 + S4 * S + S4 * S then
          let idx := rem - (S4 + S2 + S4 * S2 + S4 * S); let qIdx := idx / S; let w := idx % S
          let y := qIdx % S; let x := (qIdx / S) % S; let v := ((qIdx / S) / S) % S
          let u := ((qIdx / S) / S) / S
          (.and 2, [acQWire n S r u w x y, acPWire n S r w v])
        else
          let qIdx := rem - (S4 + S2 + S4 * S2 + S4 * S + S4 * S)
          (.or (S2 + S + S),
            ((List.range S2).map (rBase + S4 + S2 + qIdx * S2 + ·)) ++
            ((List.range S).map (rBase + S4 + S2 + S4 * S2 + qIdx * S + ·)) ++
            ((List.range S).map (rBase + S4 + S2 + S4 * S2 + S4 * S + qIdx * S + ·)))) := by
  have hlt := ac_round_lt_out hr hrem
  rw [getElem?_acGates (by dsimp only [acNumGates]; omega)]
  dsimp only [acGateCode]
  rw [ite_eq_right (by dsimp only [BalancedContraction.baseSize]; omega),
    ite_eq_right (by omega), ite_eq_left hlt,
    show BalancedContraction.baseSize S + r * acRoundSize S + rem -
      BalancedContraction.baseSize S = r * acRoundSize S + rem by omega,
    Nat.mul_add_div_of_lt _ hrem, Nat.mul_add_mod_of_lt hrem]

private theorem getElem?_acGates_baseP {n S R : ℕ} {sp : BalancedContraction.Spec} {u v : ℕ}
    (hu : u < S) (hv : v < S) :
    (acGates n S R sp)[u * S + v]? =
      some (toUnbGate (oneBitGate n (sp.pQuery u v)
        (sp.pTruth u v false) (sp.pTruth u v true))) := by
  have hlt : u * S + v < S * S := by nlinarith
  rw [getElem?_acGates (by
    dsimp only [acNumGates, acOutOffset, BalancedContraction.baseSize]; omega)]
  dsimp only [acGateCode]
  rw [ite_eq_left hlt, Nat.mul_add_div_of_lt _ hv, Nat.mul_add_mod_of_lt hv]

private theorem getElem?_acGates_baseQ {n S R : ℕ} {sp : BalancedContraction.Spec}
    {u v x y off : ℕ} (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) (hoff : off < 6) :
    (acGates n S R sp)[S * S + BalancedContraction.quadIdx S u v x y * 6 + off]? =
      some (toUnbGate (twoBitGate n (S * S + BalancedContraction.quadIdx S u v x y * 6)
        (sp.qQuery1 u v x y) (sp.qQuery2 u v x y)
        (sp.qTruth u v x y false false) (sp.qTruth u v x y false true)
        (sp.qTruth u v x y true false) (sp.qTruth u v x y true true) off)) := by
  have hq := BalancedContraction.quadIdx_lt hu hv hx hy
  have hlt : S * S + BalancedContraction.quadIdx S u v x y * 6 + off <
      BalancedContraction.baseSize S := by dsimp only [BalancedContraction.baseSize]; omega
  rw [getElem?_acGates (by dsimp only [acNumGates, acOutOffset]; omega)]
  dsimp only [acGateCode]
  rw [ite_eq_right (by omega), ite_eq_left hlt,
    show S * S + BalancedContraction.quadIdx S u v x y * 6 + off - S * S =
      BalancedContraction.quadIdx S u v x y * 6 + off by omega,
    Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff]
  obtain ⟨h1, h2, h3, h4⟩ := BalancedContraction.quadIdx_decode hu hv hx hy
  rw [h1, h2, h3, h4]

private theorem getElem?_acGates_andP {n S R : ℕ} {sp : BalancedContraction.Spec} {r u v j : ℕ}
    (hS : 1 ≤ S) (hr : r < R) (hu : u < S) (hv : v < S) (hj : j < S * S) :
    (acGates n S R sp)[BalancedContraction.baseSize S + r * acRoundSize S +
        ((u * S + v) * (S * S) + j)]? =
      some (.and 2, [acQWire n S r u v (j / S) (j % S), acPWire n S r (j / S) (j % S)]) := by
  have huv : u * S + v < S * S := by nlinarith
  have hrem : (u * S + v) * (S * S) + j < (S * S) * (S * S) := by nlinarith
  rw [getElem?_acGates_round_eq hr (by dsimp only [acRoundSize]; omega)]
  dsimp only
  rw [ite_eq_left hrem]
  have hqeq : (u * S + v) * (S * S) + j = BalancedContraction.quadIdx S u v (j / S) (j % S) := by
    have := Nat.div_add_mod j S; rw [Nat.mul_comm] at this
    dsimp only [BalancedContraction.quadIdx]; nlinarith
  rw [hqeq]
  obtain ⟨h1, h2, h3, h4⟩ := BalancedContraction.quadIdx_decode hu hv
    (Nat.div_lt_of_lt_mul hj) (Nat.mod_lt _ hS)
  rw [h1, h2, h3, h4]

private theorem getElem?_acGates_orP {n S R : ℕ} {sp : BalancedContraction.Spec} {r u v : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) :
    (acGates n S R sp)[BalancedContraction.baseSize S + r * acRoundSize S +
        ((S * S) * (S * S) + (u * S + v))]? =
      some (.or (S * S), (List.range (S * S)).map fun j =>
        n + BalancedContraction.baseSize S + r * acRoundSize S + (u * S + v) * (S * S) + j) := by
  have huv : u * S + v < S * S := by nlinarith
  rw [getElem?_acGates_round_eq hr (by dsimp only [acRoundSize]; omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem getElem?_acGates_andQC {n S R : ℕ} {sp : BalancedContraction.Spec}
    {r u v x y j : ℕ} (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S)
    (hj : j < S * S) :
    (acGates n S R sp)[BalancedContraction.baseSize S + r * acRoundSize S +
        ((S * S) * (S * S) + S * S + (BalancedContraction.quadIdx S u v x y * (S * S) + j))]? =
      some (.and 2, [acQWire n S r u v (j / S) (j % S), acQWire n S r (j / S) (j % S) x y]) := by
  have hq := BalancedContraction.quadIdx_lt hu hv hx hy
  have hdec := BalancedContraction.quadIdx_decode hu hv hx hy
  have hltC : BalancedContraction.quadIdx S u v x y * (S * S) + j <
      (S * S) * (S * S) * (S * S) := by nlinarith
  rw [getElem?_acGates_round_eq hr (by dsimp only [acRoundSize]; omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hj, Nat.mul_add_mod_of_lt hj,
    hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2]

private theorem getElem?_acGates_andQL {n S R : ℕ} {sp : BalancedContraction.Spec}
    {r u v x y w : ℕ} (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S)
    (hw : w < S) :
    (acGates n S R sp)[BalancedContraction.baseSize S + r * acRoundSize S +
        ((S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
          (BalancedContraction.quadIdx S u v x y * S + w))]? =
      some (.and 2, [acPWire n S r u w, acQWire n S r w v x y]) := by
  have hq := BalancedContraction.quadIdx_lt hu hv hx hy
  have hdec := BalancedContraction.quadIdx_decode hu hv hx hy
  have hltL : BalancedContraction.quadIdx S u v x y * S + w < (S * S) * (S * S) * S := by nlinarith
  rw [getElem?_acGates_round_eq hr (by dsimp only [acRoundSize]; omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hw,
    Nat.mul_add_mod_of_lt hw, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2]

private theorem getElem?_acGates_andQR {n S R : ℕ} {sp : BalancedContraction.Spec}
    {r u v x y w : ℕ} (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S)
    (hw : w < S) :
    (acGates n S R sp)[BalancedContraction.baseSize S + r * acRoundSize S +
        ((S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) + (S * S) * (S * S) * S +
          (BalancedContraction.quadIdx S u v x y * S + w))]? =
      some (.and 2, [acQWire n S r u w x y, acPWire n S r w v]) := by
  have hq := BalancedContraction.quadIdx_lt hu hv hx hy
  have hdec := BalancedContraction.quadIdx_decode hu hv hx hy
  have hltR : BalancedContraction.quadIdx S u v x y * S + w < (S * S) * (S * S) * S := by nlinarith
  rw [getElem?_acGates_round_eq hr (by dsimp only [acRoundSize]; omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
    Nat.mul_add_div_of_lt _ hw, Nat.mul_add_mod_of_lt hw,
    hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2]

private theorem getElem?_acGates_orQ {n S R : ℕ} {sp : BalancedContraction.Spec}
    {r u v x y : ℕ} (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    let qIdx := BalancedContraction.quadIdx S u v x y
    let rBase := n + BalancedContraction.baseSize S + r * acRoundSize S
    (acGates n S R sp)[BalancedContraction.baseSize S + r * acRoundSize S +
        ((S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
          (S * S) * (S * S) * S + (S * S) * (S * S) * S + qIdx)]? =
      some (.or (S * S + S + S),
        ((List.range (S * S)).map (rBase + (S * S) * (S * S) + S * S + qIdx * (S * S) + ·)) ++
        ((List.range S).map (rBase + (S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
          qIdx * S + ·)) ++
        ((List.range S).map (rBase + (S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
          (S * S) * (S * S) * S + qIdx * S + ·))) := by
  intro qIdx rBase
  have hq := BalancedContraction.quadIdx_lt hu hv hx hy
  rw [getElem?_acGates_round_eq hr (by dsimp only [acRoundSize]; omega)]
  dsimp only [qIdx, rBase]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem getElem?_acGates_andAcc {n S R : ℕ} {sp : BalancedContraction.Spec} {v : ℕ}
    (hv : v < S) :
    (acGates n S R sp)[acOutOffset S R + v]? =
      some (if sp.accept v then (.and 2, [acPWire n S R sp.start v, acPWire n S R sp.start v])
        else (.or 0, [])) := by
  rw [getElem?_acGates (by dsimp only [acNumGates]; omega)]
  dsimp only [acGateCode]
  rw [ite_eq_right (by dsimp only [acOutOffset, BalancedContraction.baseSize]; omega),
    ite_eq_right (by dsimp only [acOutOffset]; omega), ite_eq_right (by omega),
    Nat.add_sub_cancel_left, ite_eq_left hv]

private theorem getElem?_acGates_out {n S R : ℕ} {sp : BalancedContraction.Spec} :
    (acGates n S R sp)[acOutOffset S R + S]? =
      some (.or S, (List.range S).map fun v => n + acOutOffset S R + v) := by
  rw [getElem?_acGates (by dsimp only [acNumGates]; omega)]
  dsimp only [acGateCode]
  rw [ite_eq_right (by dsimp only [acOutOffset, BalancedContraction.baseSize]; omega),
    ite_eq_right (by dsimp only [acOutOffset]; omega), ite_eq_right (by omega),
    Nat.add_sub_cancel_left, ite_eq_right (by omega)]

private theorem getElem?_range_map_append3 {m1 m2 m3 j : ℕ} {f1 f2 f3 : ℕ → ℕ}
    (hj : j < m1 + m2 + m3) :
    (((List.range m1).map f1 ++ (List.range m2).map f2) ++ (List.range m3).map f3)[j]? =
      some (if j < m1 then f1 j
        else if j < m1 + m2 then f2 (j - m1)
        else f3 (j - (m1 + m2))) := by
  by_cases h1 : j < m1
  · rw [ite_eq_left h1, List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_map, List.getElem?_range h1, Option.map_some]
  · rw [ite_eq_right h1]
    by_cases h2 : j < m1 + m2
    · rw [ite_eq_left h2, List.append_assoc, List.getElem?_append_right (by simp; omega),
        List.length_map, List.length_range, List.getElem?_append_left (by simp; omega),
        List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
    · rw [ite_eq_right h2, List.append_assoc, List.getElem?_append_right (by simp; omega),
        List.length_map, List.length_range, List.getElem?_append_right (by simp; omega),
        List.length_map, List.length_range, List.getElem?_map,
        List.getElem?_range (by omega), Option.map_some]
      congr 2; omega

private theorem depth_acCircuit_le (n S R : ℕ) (sp : BalancedContraction.Spec) (hS : 1 ≤ S)
    (hstart : sp.start < S) :
    (acCircuit n S R sp hS hstart).depth ≤ 2 * R + 5 := by
  rw [circuit_depth_eq_getD_evalCode,
    BalancedContraction.circuit_outputs_zero_toNat (code_acCircuit n S R sp hS hstart),
    congrArg Prod.fst (code_acCircuit n S R sp hS hstart)]
  set gs := acGates n S R sp
  set wd := evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0) gs
  have hwf : Program.IsCodeFrom Unbounded.signature n 0 gs := isCodeFrom_acGates hS hstart
  have hand2 {idx w1 w2 D : ℕ} (hg : gs[idx]? = some (.and 2, [w1, w2]))
      (h1 : wd.getD w1 0 ≤ D) (h2 : wd.getD w2 0 ≤ D) : wd.getD (n + idx) 0 ≤ D + 1 :=
    wireDepthsCode_step_le hwf hg fun b => by fin_cases b <;> assumption
  have hround : ∀ r ≤ R,
      (∀ u < S, ∀ v < S, wd.getD (acPWire n S r u v) 0 ≤ 2 * r + 3) ∧
      (∀ u < S, ∀ v < S, ∀ x < S, ∀ y < S, wd.getD (acQWire n S r u v x y) 0 ≤ 2 * r + 3) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun u hu v hv =>
          (depth_oneBitGate_gen_le Unbounded.deMorganOp hwf (getElem?_acGates_baseP hu hv)).trans
            (by decide),
        fun u hu v hv x hx y hy =>
          depth_twoBitGate_gen_le Unbounded.deMorganOp hwf fun off hoff =>
            getElem?_acGates_baseQ hu hv hx hy hoff⟩
    | succ r ih =>
      obtain ⟨ihP, ihQ⟩ := ih (Nat.le_of_succ_le hr)
      have hrl : r < R := hr
      refine ⟨fun u hu v hv => ?_, fun u hu v hv x hx y hy => ?_⟩
      · have hres := wireDepthsCode_step_le (D := 2 * r + 4) hwf (getElem?_acGates_orP hrl hu hv)
          fun a => by
            simp only [List.getElem?_map, List.getElem?_range a.isLt, Option.map_some,
              Option.elim_some]
            simpa only [Nat.add_assoc] using hand2 (getElem?_acGates_andP hS hrl hu hv a.isLt)
              (ihQ u hu v hv (a.val / S) (Nat.div_lt_of_lt_mul a.isLt)
                (a.val % S) (Nat.mod_lt _ hS))
              (ihP (a.val / S) (Nat.div_lt_of_lt_mul a.isLt) (a.val % S) (Nat.mod_lt _ hS))
        simpa only [acPWire, acPGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.add_assoc] using hres.trans (by omega)
      · have hres := wireDepthsCode_step_le (D := 2 * r + 4) hwf
          (getElem?_acGates_orQ hrl hu hv hx hy) fun a => by
            rw [getElem?_range_map_append3 a.isLt, Option.elim_some]
            by_cases ha1 : a.val < S * S
            · rw [ite_eq_left ha1]
              simpa only [Nat.add_assoc] using hand2 (getElem?_acGates_andQC hrl hu hv hx hy ha1)
                (ihQ u hu v hv (a.val / S) (Nat.div_lt_of_lt_mul ha1) (a.val % S) (Nat.mod_lt _ hS))
                (ihQ (a.val / S) (Nat.div_lt_of_lt_mul ha1) (a.val % S) (Nat.mod_lt _ hS) x hx y hy)
            · rw [ite_eq_right ha1]
              by_cases ha2 : a.val < S * S + S
              · rw [ite_eq_left ha2]
                have hw : a.val - S * S < S := by omega
                simpa only [Nat.add_assoc] using hand2 (getElem?_acGates_andQL hrl hu hv hx hy hw)
                  (ihP u hu (a.val - S * S) hw) (ihQ (a.val - S * S) hw v hv x hx y hy)
              · rw [ite_eq_right ha2]
                have haLt : a.val < S * S + S + S := a.isLt
                have hw : a.val - (S * S + S) < S := by omega
                simpa only [Nat.add_assoc] using hand2 (getElem?_acGates_andQR hrl hu hv hx hy hw)
                  (ihQ u hu (a.val - (S * S + S)) hw x hx y hy) (ihP (a.val - (S * S + S)) hw v hv)
        simpa only [acQWire, acQGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.add_assoc] using hres.trans (by omega)
  have hout_le := wireDepthsCode_step_le (D := 2 * R + 4) hwf getElem?_acGates_out fun a => by
    simp only [List.getElem?_map, List.getElem?_range a.isLt, Option.map_some, Option.elim_some]
    have hgetV := getElem?_acGates_andAcc (n := n) (R := R) (sp := sp) a.isLt
    by_cases hacc : sp.accept a.val = true
    · rw [ite_eq_left hacc] at hgetV
      have hp := (hround R le_rfl).1 sp.start hstart a.val a.isLt
      simpa only [Nat.add_assoc] using hand2 hgetV hp hp
    · rw [ite_eq_right hacc] at hgetV
      simpa only [Nat.add_assoc] using
        wireDepthsCode_step_le (D := 2 * R + 3) hwf hgetV fun b => Fin.elim0 b
  simpa only [acOutWire, Nat.add_assoc] using hout_le

private theorem eval_acRoundQ_iff {n S R r : ℕ} {sp : BalancedContraction.Spec} (hS : 1 ≤ S)
    (x : BitString n) {B : LayeredSemiUnboundedCircuit (BalancedGate (Fin S) R)}
    (hrl : r < R) (hr : r + 1 < R + 1)
    (hbinAnd : ∀ idx w1 w2, (acGates n S R sp)[idx]? = some (.and 2, [w1, w2]) →
      ((evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
          (n + idx) false = true ↔
        (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
          w1 false = true ∧
        (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
          w2 false = true))
    (hor : ∀ {idx m : ℕ} {ws : List ℕ}, (acGates n S R sp)[idx]? = some (.or m, ws) →
      ((evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
          (n + idx) false = true ↔
        ∃ j : Fin m, (ws[j.val]?.elim false fun w =>
          (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
            w false) = true))
    (ihP : ∀ u v : Fin S,
      (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
          (acPWire n S r u.val v.val) false = true ↔ B.Eval (.orP ⟨r, by omega⟩ u v))
    (ihQ : ∀ u v a b : Fin S,
      (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
          (acQWire n S r u.val v.val a.val b.val) false = true ↔
        B.Eval (.orQ ⟨r, by omega⟩ u v a b))
    (u v a b : Fin S)
    (hB : B.Eval (.orQ ⟨r + 1, hr⟩ u v a b) ↔
      (∃ c1 c2 : Fin S, B.Eval (.orQ ⟨r, by omega⟩ u v c1 c2) ∧
        B.Eval (.orQ ⟨r, by omega⟩ c1 c2 a b)) ∨
      (∃ w : Fin S, B.Eval (.orP ⟨r, by omega⟩ u w) ∧ B.Eval (.orQ ⟨r, by omega⟩ w v a b)) ∨
      (∃ w : Fin S, B.Eval (.orQ ⟨r, by omega⟩ u w a b) ∧ B.Eval (.orP ⟨r, by omega⟩ w v))) :
    (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
        (acQWire n S (r + 1) u.val v.val a.val b.val) false = true ↔
      B.Eval (.orQ ⟨r + 1, hr⟩ u v a b) := by
  set ev := evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)
  rw [show acQWire n S (r + 1) u.val v.val a.val b.val =
        n + (BalancedContraction.baseSize S + r * acRoundSize S +
          ((S * S) * (S * S) + S * S + (S * S) * (S * S) * (S * S) +
            (S * S) * (S * S) * S + (S * S) * (S * S) * S +
            BalancedContraction.quadIdx S u.val v.val a.val b.val)) by
          simp only [acQWire, acQGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel, Nat.add_assoc],
      hor (getElem?_acGates_orQ hrl u.isLt v.isLt a.isLt b.isLt), hB]
  have hC (j : Fin (S * S)) :
      ev.getD (n + BalancedContraction.baseSize S + r * acRoundSize S + (S * S) * (S * S) +
          S * S + BalancedContraction.quadIdx S u.val v.val a.val b.val * (S * S) + j.val)
          false = true ↔
        B.Eval (.orQ ⟨r, by omega⟩ u v ⟨j.val / S, Nat.div_lt_of_lt_mul j.isLt⟩
          ⟨j.val % S, Nat.mod_lt _ hS⟩) ∧
        B.Eval (.orQ ⟨r, by omega⟩ ⟨j.val / S, Nat.div_lt_of_lt_mul j.isLt⟩
          ⟨j.val % S, Nat.mod_lt _ hS⟩ a b) := by
    simpa only [Nat.add_assoc,
      ihQ u v ⟨j.val / S, Nat.div_lt_of_lt_mul j.isLt⟩ ⟨j.val % S, Nat.mod_lt _ hS⟩,
      ihQ ⟨j.val / S, Nat.div_lt_of_lt_mul j.isLt⟩ ⟨j.val % S, Nat.mod_lt _ hS⟩ a b] using
      hbinAnd _ _ _ (getElem?_acGates_andQC hrl u.isLt v.isLt a.isLt b.isLt j.isLt)
  have hL (w : Fin S) :
      ev.getD (n + BalancedContraction.baseSize S + r * acRoundSize S + (S * S) * (S * S) +
          S * S + (S * S) * (S * S) * (S * S) +
          BalancedContraction.quadIdx S u.val v.val a.val b.val * S + w.val) false = true ↔
        B.Eval (.orP ⟨r, by omega⟩ u w) ∧ B.Eval (.orQ ⟨r, by omega⟩ w v a b) := by
    simpa only [Nat.add_assoc, ihP u w, ihQ w v a b] using
      hbinAnd _ _ _ (getElem?_acGates_andQL hrl u.isLt v.isLt a.isLt b.isLt w.isLt)
  have hR' (w : Fin S) :
      ev.getD (n + BalancedContraction.baseSize S + r * acRoundSize S + (S * S) * (S * S) +
          S * S + (S * S) * (S * S) * (S * S) + (S * S) * (S * S) * S +
          BalancedContraction.quadIdx S u.val v.val a.val b.val * S + w.val) false = true ↔
        B.Eval (.orQ ⟨r, by omega⟩ u w a b) ∧ B.Eval (.orP ⟨r, by omega⟩ w v) := by
    simpa only [Nat.add_assoc, ihQ u w a b, ihP w v] using
      hbinAnd _ _ _ (getElem?_acGates_andQR hrl u.isLt v.isLt a.isLt b.isLt w.isLt)
  constructor
  · rintro ⟨j, hj⟩
    rw [getElem?_range_map_append3 j.isLt, Option.elim_some] at hj
    by_cases hj1 : j.val < S * S
    · rw [ite_eq_left hj1] at hj
      exact Or.inl ⟨_, _, (hC ⟨j.val, hj1⟩).mp hj⟩
    · rw [ite_eq_right hj1] at hj
      by_cases hj2 : j.val < S * S + S
      · rw [ite_eq_left hj2] at hj
        exact Or.inr (Or.inl ⟨⟨j.val - S * S, by omega⟩, (hL ⟨j.val - S * S, by omega⟩).mp hj⟩)
      · have hjLt : j.val < S * S + S + S := j.isLt
        rw [ite_eq_right hj2] at hj
        exact Or.inr (Or.inr ⟨⟨j.val - (S * S + S), by omega⟩,
          (hR' ⟨j.val - (S * S + S), by omega⟩).mp hj⟩)
  · rintro (⟨c1, c2, h1, h2⟩ | ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩)
    · have hj1 : c1.val * S + c2.val < S * S := by nlinarith [c1.isLt, c2.isLt]
      obtain ⟨hc1, hc2⟩ := BalancedContraction.fin_pair_decode hS hj1
      refine ⟨⟨c1.val * S + c2.val, by omega⟩, ?_⟩
      rw [getElem?_range_map_append3 (by omega), Option.elim_some, ite_eq_left hj1,
        hC ⟨c1.val * S + c2.val, hj1⟩]
      exact ⟨by rwa [hc1, hc2], by rwa [hc1, hc2]⟩
    · refine ⟨⟨S * S + w.val, by have := w.isLt; omega⟩, ?_⟩
      dsimp only
      rw [getElem?_range_map_append3 (by have := w.isLt; omega), Option.elim_some,
        ite_eq_right (by omega), ite_eq_left (by have := w.isLt; omega), Nat.add_sub_cancel_left]
      exact (hL w).mpr ⟨h1, h2⟩
    · refine ⟨⟨S * S + S + w.val, by have := w.isLt; omega⟩, ?_⟩
      dsimp only
      rw [getElem?_range_map_append3 (by have := w.isLt; omega), Option.elim_some,
        ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact (hR' w).mpr ⟨h1, h2⟩

private theorem eval_acCircuit_eq_true_iff (n S R : ℕ) (sp : BalancedContraction.Spec) (hS : 1 ≤ S)
    (hstart : sp.start < S) (x : BitString n)
    (stay : Fin S → Fin S → Prop) (pp : Fin S → Fin S → Fin S → Fin S → Prop)
    (hP0 : ∀ u v : Fin S,
      (if (List.ofFn x).getD (sp.pQuery u.val v.val) false
        then sp.pTruth u.val v.val true else sp.pTruth u.val v.val false) = true ↔
        u = v ∨ stay u v)
    (hQ0 : ∀ u v a b : Fin S,
      (if (List.ofFn x).getD (sp.qQuery1 u.val v.val a.val b.val) false then
          (if (List.ofFn x).getD (sp.qQuery2 u.val v.val a.val b.val) false
            then sp.qTruth u.val v.val a.val b.val true true
            else sp.qTruth u.val v.val a.val b.val true false)
        else
          (if (List.ofFn x).getD (sp.qQuery2 u.val v.val a.val b.val) false
            then sp.qTruth u.val v.val a.val b.val false true
            else sp.qTruth u.val v.val a.val b.val false false)) = true ↔
        (u = a ∧ v = b) ∨ pp u a b v) :
    (acCircuit n S R sp hS hstart).eval Unbounded.interpretation x 0 = true ↔
      (balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true)
        stay pp R).Eval .output := by
  let B := balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true) stay pp R
  set gs := acGates n S R sp
  set ev := evalCode Unbounded.interpretation false (List.ofFn x) gs
  have hwf : Program.IsCodeFrom Unbounded.signature n 0 gs := isCodeFrom_acGates hS hstart
  have hwf' : Program.IsCodeFrom Unbounded.signature (List.ofFn x).length 0 gs := by
    simpa only [List.length_ofFn] using hwf
  have hbinAnd (idx w1 w2 : ℕ) (hget : gs[idx]? = some (.and 2, [w1, w2])) :
      ev.getD (n + idx) false = true ↔ ev.getD w1 false = true ∧ ev.getD w2 false = true := by
    have hg := getD_evalCode Unbounded.interpretation false (List.ofFn x) hwf' hget
    rw [List.length_ofFn] at hg
    change ev.getD (n + idx) false = true ↔ _
    rw [hg, Unbounded.interpretation_and, decide_eq_true_eq, Fin.forall_fin_two]
    rfl
  have hor {idx m : ℕ} {ws : List ℕ} (hget : gs[idx]? = some (.or m, ws)) :
      ev.getD (n + idx) false = true ↔
        ∃ j : Fin m, (ws[j.val]?.elim false (ev.getD · false)) = true := by
    have hg := getD_evalCode Unbounded.interpretation false (List.ofFn x) hwf' hget
    rw [List.length_ofFn] at hg
    change ev.getD (n + idx) false = true ↔ _
    rw [hg, Unbounded.interpretation_or, decide_eq_true_eq]
  have hround : ∀ r (hr : r < R + 1),
      (∀ u v : Fin S,
        ev.getD (acPWire n S r u.val v.val) false = true ↔ B.Eval (.orP ⟨r, hr⟩ u v)) ∧
      (∀ u v a b : Fin S,
        ev.getD (acQWire n S r u.val v.val a.val b.val) false = true ↔
          B.Eval (.orQ ⟨r, hr⟩ u v a b)) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun u v => ?_, fun u v a b => ?_⟩
      · have hev := unb_eval_oneBit x hwf (getElem?_acGates_baseP (R := R) (sp := sp) u.isLt v.isLt)
        rw [show acPWire n S 0 u.val v.val = n + (u.val * S + v.val) from rfl, hev,
          BalancedContraction.balancedCircuit_eval_orP_zero]
        exact hP0 u v
      · have hev := unb_eval_twoBit
          (base := S * S + BalancedContraction.quadIdx S u.val v.val a.val b.val * 6) x hwf
          fun off hoff =>
            getElem?_acGates_baseQ (R := R) (sp := sp) u.isLt v.isLt a.isLt b.isLt hoff
        rw [show acQWire n S 0 u.val v.val a.val b.val =
            n + (S * S + BalancedContraction.quadIdx S u.val v.val a.val b.val * 6 + 5) from rfl,
          hev, BalancedContraction.balancedCircuit_eval_orQ_zero]
        exact hQ0 u v a b
    | succ r ih =>
      obtain ⟨ihP, ihQ⟩ := ih (by omega)
      have hrl : r < R := by omega
      refine ⟨fun u v => ?_, fun u v a b =>
        eval_acRoundQ_iff hS x hrl hr hbinAnd hor ihP ihQ u v a b
          (BalancedContraction.balancedCircuit_eval_orQ_succ hr u v a b)⟩
      rw [show acPWire n S (r + 1) u.val v.val =
            n + (BalancedContraction.baseSize S + r * acRoundSize S +
              ((S * S) * (S * S) + (u.val * S + v.val))) by
              simp only [acPWire, acPGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                ↓reduceIte, Nat.add_sub_cancel, Nat.add_assoc],
          hor (getElem?_acGates_orP hrl u.isLt v.isLt),
          BalancedContraction.balancedCircuit_eval_orP_succ hr]
      have hleaf (j : Fin (S * S)) :
          ev.getD (n + BalancedContraction.baseSize S + r * acRoundSize S +
            (u.val * S + v.val) * (S * S) + j.val) false = true ↔
            B.Eval (.orQ ⟨r, by omega⟩ u v ⟨j.val / S, Nat.div_lt_of_lt_mul j.isLt⟩
              ⟨j.val % S, Nat.mod_lt _ hS⟩) ∧
            B.Eval (.orP ⟨r, by omega⟩ ⟨j.val / S, Nat.div_lt_of_lt_mul j.isLt⟩
              ⟨j.val % S, Nat.mod_lt _ hS⟩) := by
        simpa only [Nat.add_assoc,
          ihQ u v ⟨j.val / S, Nat.div_lt_of_lt_mul j.isLt⟩ ⟨j.val % S, Nat.mod_lt _ hS⟩,
          ihP ⟨j.val / S, Nat.div_lt_of_lt_mul j.isLt⟩ ⟨j.val % S, Nat.mod_lt _ hS⟩] using
          hbinAnd _ _ _ (getElem?_acGates_andP hS hrl u.isLt v.isLt j.isLt)
      constructor
      · rintro ⟨j, hj⟩
        simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
          Option.elim_some] at hj
        exact ⟨_, _, (hleaf j).mp hj⟩
      · rintro ⟨c1, c2, hq, hp⟩
        have hjlt : c1.val * S + c2.val < S * S := by nlinarith [c1.isLt, c2.isLt]
        obtain ⟨hc1, hc2⟩ := BalancedContraction.fin_pair_decode hS hjlt
        refine ⟨⟨c1.val * S + c2.val, hjlt⟩, ?_⟩
        simp only [List.getElem?_map, List.getElem?_range hjlt, Option.map_some, Option.elim_some]
        rw [hleaf ⟨c1.val * S + c2.val, hjlt⟩]
        exact ⟨by rwa [hc1, hc2], by rwa [hc1, hc2]⟩
  -- Output gate
  rw [Circuit.eval_eq_getD _ Unbounded.interpretation false x 0,
    BalancedContraction.circuit_outputs_zero_toNat (code_acCircuit n S R sp hS hstart),
    congrArg Prod.fst (code_acCircuit n S R sp hS hstart),
    show acOutWire n S R = n + (acOutOffset S R + S) by dsimp only [acOutWire]; omega,
    hor getElem?_acGates_out, BalancedContraction.balancedCircuit_eval_output_iff]
  refine exists_congr fun v => ?_
  simp only [List.getElem?_map, List.getElem?_range v.isLt, Option.map_some, Option.elim_some]
  have hgetV := getElem?_acGates_andAcc (n := n) (R := R) (sp := sp) v.isLt
  rw [Nat.add_assoc]
  by_cases hacc : sp.accept v.val = true
  · rw [ite_eq_left hacc] at hgetV
    rw [hbinAnd _ _ _ hgetV, and_self, (hround R (Nat.lt_succ_self R)).1 ⟨sp.start, hstart⟩ v]
    exact ⟨fun h => ⟨hacc, h⟩, fun ⟨_, h⟩ => h⟩
  · rw [ite_eq_right hacc] at hgetV
    rw [hor hgetV]
    exact ⟨fun ⟨b, _⟩ => Fin.elim0 b, fun ⟨h, _⟩ => absurd h hacc⟩

/-- Semi-unbounded NNF property for a serialized `Unbounded` gate: every `.and m` has `m ≤ 2`,
and every `.not` reads a single input wire `< n`. -/
private def isSemiUnbNNFGate (n : ℕ) (g : Unbounded.Op × List ℕ) : Prop :=
  match g.1 with
  | .and m => m ≤ 2
  | .not => ∃ q < n, g.2 = [q]
  | .or _ => True

private theorem isSemiUnbNNFGate_oneBit (n q : ℕ) (f0 f1 : Bool) :
    isSemiUnbNNFGate n (toUnbGate (oneBitGate n q f0 f1)) := by
  unfold oneBitGate toUnbGate isSemiUnbNNFGate
  cases f0 <;> cases f1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · trivial
  · split_ifs <;> trivial
  · split_ifs with hq
    · exact ⟨q, hq, rfl⟩
    · exact Nat.zero_le 2
  · exact Nat.zero_le 2

private theorem isSemiUnbNNFGate_twoBit (n base q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) (off : ℕ) :
    isSemiUnbNNFGate n (toUnbGate (twoBitGate n base q1 q2 f00 f01 f10 f11 off)) := by
  unfold twoBitGate
  match off with
  | 0 => simpa only [↓reduceIte] using isSemiUnbNNFGate_oneBit n q2 f00 f01
  | 1 => simpa only [Nat.one_ne_zero, ↓reduceIte] using isSemiUnbNNFGate_oneBit n q2 f10 f11
  | 2 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    by_cases hq : q1 < n <;>
      simp only [hq, ↓reduceIte, toUnbGate, isSemiUnbNNFGate, Unbounded.deMorganOp]
    · exact ⟨q1, hq, rfl⟩
    · exact Nat.zero_le 2
  | 3 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    exact le_rfl
  | 4 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    split_ifs <;> first | exact le_rfl | trivial
  | off + 5 =>
    simp only [show off + 5 ≠ 0 by omega, show off + 5 ≠ 1 by omega, show off + 5 ≠ 2 by omega,
      show off + 5 ≠ 3 by omega, show off + 5 ≠ 4 by omega, ↓reduceIte]
    trivial

private theorem isSemiUnbNNFGate_acGateCode (n S R : ℕ) (sp : BalancedContraction.Spec) (i : ℕ) :
    isSemiUnbNNFGate n (acGateCode n S R sp i) := by
  dsimp only [acGateCode]
  by_cases h1 : i < S * S
  · rw [ite_eq_left h1]; exact isSemiUnbNNFGate_oneBit ..
  · rw [ite_eq_right h1]
    by_cases h2 : i < BalancedContraction.baseSize S
    · rw [ite_eq_left h2]; exact isSemiUnbNNFGate_twoBit ..
    · rw [ite_eq_right h2]
      by_cases h3 : i < acOutOffset S R
      · rw [ite_eq_left h3]
        split_ifs <;> first | exact le_rfl | trivial
      · rw [ite_eq_right h3]
        split_ifs <;> first | exact le_rfl | trivial

/-- Every gate of `acCircuit` is semi-unbounded (`and` arity `≤ 2`) and in negation-normal form
(`.not` gates read input wires directly). -/
private theorem isSemiUnboundedNNF_acCircuit (n S R : ℕ) (sp : BalancedContraction.Spec)
    (hS : 1 ≤ S) (hstart : sp.start < S) (k : Fin (acCircuit n S R sp hS hstart).size) :
    match ((acCircuit n S R sp hS hstart).program.lines k).op with
    | .and m => m ≤ 2
    | .not => ∀ a, ∃ i : Fin n, ((acCircuit n S R sp hS hstart).program.lines k).wires a = .input i
    | .or _ => True := by
  have hcode : (acCircuit n S R sp hS hstart).code.1 = acGates n S R sp :=
    congrArg Prod.fst (code_acCircuit n S R sp hS hstart)
  have hsize : (acCircuit n S R sp hS hstart).size = acNumGates S R :=
    size_acCircuit n S R sp hS hstart
  have hk_lt : k.val < acNumGates S R := hsize ▸ k.isLt
  have hline_code : ((acCircuit n S R sp hS hstart).program.lines k).code =
      acGateCode n S R sp k.val := by
    have hget : (acCircuit n S R sp hS hstart).code.1[k.val]? = some (acGateCode n S R sp k.val) :=
      by rw [hcode]; exact getElem?_acGates hk_lt
    have hprog : (acCircuit n S R sp hS hstart).code.1 =
        List.ofFn fun j : Fin (acCircuit n S R sp hS hstart).size =>
          ((acCircuit n S R sp hS hstart).program.lines j).code :=
      Program.code_eq_ofFn_lines (acCircuit n S R sp hS hstart).program
    rw [hprog, List.getElem?_ofFn] at hget
    simp only [k.isLt, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  have hnnf := isSemiUnbNNFGate_acGateCode n S R sp k.val
  rw [← hline_code] at hnnf
  unfold isSemiUnbNNFGate Line.code at hnnf
  generalize ((acCircuit n S R sp hS hstart).program.lines k) = line at hnnf ⊢
  rcases line with ⟨op, wires⟩
  dsimp only at hnnf ⊢
  cases op with
  | and m => exact hnnf
  | or m => trivial
  | not =>
    obtain ⟨q, hq, hws⟩ := hnnf
    intro a
    have ha0 : a.val = 0 := Nat.lt_one_iff.mp a.isLt
    have h0 : (wires a).toNat = q := by
      have hget0 := congrArg (fun l => l[0]?) hws
      simp only [List.getElem?_ofFn, List.getElem?_cons_zero] at hget0
      have har : 0 < Unbounded.signature.Arity Unbounded.Op.not := by decide
      simp only [har, ↓reduceDIte, Option.some.injEq] at hget0
      have ha_eq : a = ⟨0, har⟩ := Fin.ext ha0
      rwa [ha_eq]
    cases hw : wires a with
    | input i => exact ⟨i, rfl⟩
    | gate g => rw [hw, Wire.toNat_gate] at h0; omega

/-- Decode `(tag, arity)` into an `Unbounded.Op`: `0 ↦ .not`, `1 ↦ .and ar`, `_ ↦ .or ar`. -/
private def acOpOfTag (tag ar : ℕ) : Unbounded.Op :=
  if tag = 0 then .not else if tag = 1 then .and ar else .or ar

/-- Maximum number of `WriterSpec` slots per gate of `acCircuit` (for unary op code + wires). -/
private def acMaxSlot (S : ℕ) : ℕ :=
  3 * (S * S + 2 * S) + 12

private def oneBitOpTagArity (n q : ℕ) (f0 f1 : Bool) : ℕ × ℕ :=
  if f0 then (if f1 then (1, 0) else if q < n then (0, 1) else (1, 0))
  else if f1 then (if q < n then (2, 2) else (2, 0)) else (2, 0)

private theorem toUnbGate_oneBit_eq (n q : ℕ) (f0 f1 : Bool) :
    toUnbGate (oneBitGate n q f0 f1) =
      (acOpOfTag (oneBitOpTagArity n q f0 f1).1 (oneBitOpTagArity n q f0 f1).2,
        (List.range (oneBitOpTagArity n q f0 f1).2).map fun _ => q) := by
  dsimp only [toUnbGate, oneBitGate, oneBitOpTagArity]
  cases f0 <;> cases f1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rfl
  · by_cases hq : q < n <;> simp only [hq, ↓reduceIte] <;> rfl
  · by_cases hq : q < n <;> simp only [hq, ↓reduceIte] <;> rfl
  · rfl

private def twoBitOpTagArity (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) (off : ℕ) : ℕ × ℕ :=
  if off = 0 then oneBitOpTagArity n q2 f00 f01
  else if off = 1 then oneBitOpTagArity n q2 f10 f11
  else if off = 2 then if q1 < n then (0, 1) else (1, 0)
  else if off = 3 then (1, 2)
  else if off = 4 then if q1 < n then (1, 2) else (2, 0)
  else (2, 2)

private def twoBitWireAt (n base q1 q2 : ℕ) (off wIdx : ℕ) : ℕ :=
  if off = 0 then q2
  else if off = 1 then q2
  else if off = 2 then q1
  else if off = 3 then if wIdx = 0 then n + base + 2 else n + base
  else if off = 4 then if wIdx = 0 then q1 else n + base + 1
  else if wIdx = 0 then n + base + 3 else n + base + 4

private theorem toUnbGate_twoBit_eq (n base q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) (off : ℕ) :
    toUnbGate (twoBitGate n base q1 q2 f00 f01 f10 f11 off) =
      (acOpOfTag (twoBitOpTagArity n q1 q2 f00 f01 f10 f11 off).1
          (twoBitOpTagArity n q1 q2 f00 f01 f10 f11 off).2,
        (List.range (twoBitOpTagArity n q1 q2 f00 f01 f10 f11 off).2).map
          (twoBitWireAt n base q1 q2 off)) := by
  unfold twoBitGate twoBitOpTagArity twoBitWireAt
  match off with
  | 0 => simpa only [↓reduceIte] using toUnbGate_oneBit_eq n q2 f00 f01
  | 1 => simpa only [Nat.one_ne_zero, ↓reduceIte] using toUnbGate_oneBit_eq n q2 f10 f11
  | 2 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    split_ifs <;> rfl
  | 3 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    rfl
  | 4 =>
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    split_ifs <;> rfl
  | off + 5 =>
    simp only [show off + 5 ≠ 0 by omega, show off + 5 ≠ 1 by omega, show off + 5 ≠ 2 by omega,
      show off + 5 ≠ 3 by omega, show off + 5 ≠ 4 by omega, ↓reduceIte]
    rfl

private def acOpTagArity (n S R : ℕ) (sp : BalancedContraction.Spec) (i : ℕ) : ℕ × ℕ :=
  let S2 := S * S
  let S4 := S2 * S2
  if i < S2 then
    oneBitOpTagArity n (sp.pQuery (i / S) (i % S)) (sp.pTruth (i / S) (i % S) false)
      (sp.pTruth (i / S) (i % S) true)
  else if i < BalancedContraction.baseSize S then
    let i' := i - S2
    let qIdx := i' / 6
    let off := i' % 6
    let y := qIdx % S; let q1 := qIdx / S; let x := q1 % S
    let q2 := q1 / S; let v := q2 % S; let u := q2 / S
    twoBitOpTagArity n (sp.qQuery1 u v x y) (sp.qQuery2 u v x y)
      (sp.qTruth u v x y false false) (sp.qTruth u v x y false true)
      (sp.qTruth u v x y true false) (sp.qTruth u v x y true true) off
  else if i < acOutOffset S R then
    let rem := (i - BalancedContraction.baseSize S) % acRoundSize S
    if rem < S4 then (1, 2)
    else if rem < S4 + S2 then (2, S2)
    else if rem < S4 + S2 + S4 * S2 then (1, 2)
    else if rem < S4 + S2 + S4 * S2 + S4 * S then (1, 2)
    else if rem < S4 + S2 + S4 * S2 + S4 * S + S4 * S then (1, 2)
    else (2, S2 + S + S)
  else
    let j := i - acOutOffset S R
    if j < S then if sp.accept j then (1, 2) else (2, 0) else (2, S)

private def acOpTag (n S R : ℕ) (sp : BalancedContraction.Spec) (i : ℕ) : ℕ :=
  (acOpTagArity n S R sp i).1

private def acArity (n S R : ℕ) (sp : BalancedContraction.Spec) (i : ℕ) : ℕ :=
  (acOpTagArity n S R sp i).2

private def acWireAt (n S R : ℕ) (sp : BalancedContraction.Spec) (i wIdx : ℕ) : ℕ :=
  let S2 := S * S
  let S4 := S2 * S2
  if i < S2 then
    sp.pQuery (i / S) (i % S)
  else if i < BalancedContraction.baseSize S then
    let i' := i - S2
    let qIdx := i' / 6
    let off := i' % 6
    let base := S2 + qIdx * 6
    let y := qIdx % S; let q1 := qIdx / S; let x := q1 % S
    let q2 := q1 / S; let v := q2 % S; let u := q2 / S
    twoBitWireAt n base (sp.qQuery1 u v x y) (sp.qQuery2 u v x y) off wIdx
  else if i < acOutOffset S R then
    let i' := i - BalancedContraction.baseSize S
    let r := i' / acRoundSize S
    let rem := i' % acRoundSize S
    let rBase := n + BalancedContraction.baseSize S + r * acRoundSize S
    if rem < S4 then
      let y := rem % S; let q1 := rem / S; let x := q1 % S
      let q2 := q1 / S; let v := q2 % S; let u := q2 / S
      if wIdx = 0 then acQWire n S r u v x y else acPWire n S r x y
    else if rem < S4 + S2 then
      let pairIdx := rem - S4
      rBase + pairIdx * S2 + wIdx
    else if rem < S4 + S2 + S4 * S2 then
      let idx := rem - (S4 + S2)
      let qIdx := idx / S2; let ab := idx % S2
      let y := qIdx % S; let q1 := qIdx / S; let x := q1 % S
      let q2 := q1 / S; let v := q2 % S; let u := q2 / S
      let a := ab / S; let b := ab % S
      if wIdx = 0 then acQWire n S r u v a b else acQWire n S r a b x y
    else if rem < S4 + S2 + S4 * S2 + S4 * S then
      let idx := rem - (S4 + S2 + S4 * S2)
      let qIdx := idx / S; let w := idx % S
      let y := qIdx % S; let q1 := qIdx / S; let x := q1 % S
      let q2 := q1 / S; let v := q2 % S; let u := q2 / S
      if wIdx = 0 then acPWire n S r u w else acQWire n S r w v x y
    else if rem < S4 + S2 + S4 * S2 + S4 * S + S4 * S then
      let idx := rem - (S4 + S2 + S4 * S2 + S4 * S)
      let qIdx := idx / S; let w := idx % S
      let y := qIdx % S; let q1 := qIdx / S; let x := q1 % S
      let q2 := q1 / S; let v := q2 % S; let u := q2 / S
      if wIdx = 0 then acQWire n S r u w x y else acPWire n S r w v
    else
      let qIdx := rem - (S4 + S2 + S4 * S2 + S4 * S + S4 * S)
      let oC := rBase + S4 + S2 + qIdx * S2
      let oL := rBase + S4 + S2 + S4 * S2 + qIdx * S
      let oR := rBase + S4 + S2 + S4 * S2 + S4 * S + qIdx * S
      if wIdx < S2 then oC + wIdx
      else if wIdx < S2 + S then oL + (wIdx - S2)
      else oR + (wIdx - (S2 + S))
  else
    let j := i - acOutOffset S R
    if j < S then acPWire n S R sp.start j else n + acOutOffset S R + wIdx

private theorem acGateCode_eq_spec (n S R : ℕ) (sp : BalancedContraction.Spec) (i : ℕ) :
    acGateCode n S R sp i =
      (acOpOfTag (acOpTag n S R sp i) (acArity n S R sp i),
        (List.range (acArity n S R sp i)).map (acWireAt n S R sp i)) := by
  change acGateCode n S R sp i =
    (acOpOfTag (acOpTag n S R sp i) (acArity n S R sp i),
      (List.range (acArity n S R sp i)).map fun wIdx => acWireAt n S R sp i wIdx)
  dsimp only [acGateCode, acOpTag, acArity, acOpTagArity, acWireAt]
  by_cases h1 : i < S * S
  · simp only [h1, ↓reduceIte]; exact toUnbGate_oneBit_eq ..
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i < BalancedContraction.baseSize S
    · simp only [h2, ↓reduceIte]; exact toUnbGate_twoBit_eq ..
    · simp only [h2, ↓reduceIte]
      by_cases h3 : i < acOutOffset S R
      · simp only [h3, ↓reduceIte]
        set rem := (i - BalancedContraction.baseSize S) % acRoundSize S
        split_ifs
        any_goals rfl
        refine Prod.ext rfl (List.ext_getElem (by simp [Nat.add_assoc]) fun j hj₁ hj₂ => ?_)
        simp only [List.length_map, List.length_range] at hj₂
        simp only [List.getElem_map, List.getElem_range]
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem, getElem?_range_map_append3 hj₂])
      · simp only [h3, ↓reduceIte]
        split_ifs <;> rfl

private theorem acSlot_bound (n S R : ℕ) (sp : BalancedContraction.Spec) (i : ℕ) :
    (if acOpTag n S R sp i = 0 then 0
      else if acOpTag n S R sp i = 1 then 2 * acArity n S R sp i + 1
      else 2 * acArity n S R sp i + 2) + acArity n S R sp i + 2 ≤ acMaxSlot S := by
  have h1bit : ∀ q f0 f1, (oneBitOpTagArity n q f0 f1).2 ≤ 2 := fun q f0 f1 => by
    dsimp only [oneBitOpTagArity]
    cases f0 <;> cases f1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | decide | (split_ifs <;> decide)
  have h2bit : ∀ q1 q2 f00 f01 f10 f11 off,
      (twoBitOpTagArity n q1 q2 f00 f01 f10 f11 off).2 ≤ 2 := by
    intro q1 q2 f00 f01 f10 f11 off
    dsimp only [twoBitOpTagArity]
    split_ifs <;> first | exact h1bit .. | decide
  have har : acArity n S R sp i ≤ S * S + 2 * S + 2 := by
    dsimp only [acArity, acOpTagArity]
    split_ifs <;> first | exact (h1bit ..).trans (by omega) | exact (h2bit ..).trans (by omega) |
      (dsimp only; omega)
  dsimp only [acMaxSlot]
  split_ifs <;> omega

section UnboundedSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem acRoundSize_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => acRoundSize (S x)) encIn encNat Bs := by
  have hS2 := budget_natMul hS hS
  have hS4 := budget_natMul hS2 hS2
  have hS4S := budget_natMul hS4 hS
  exact budget_natAdd
    (budget_natAdd
      (budget_natAdd
        (budget_natAdd (budget_natAdd hS4 hS2) (budget_natMul hS4 hS2)) hS4S) hS4S) hS4

private theorem acOutOffset_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => acOutOffset (S x) (R x)) encIn encNat Bs :=
  budget_natAdd (BalancedContraction.baseSize_inSpace hS)
    (budget_natMul hR (acRoundSize_inSpace hS))

private theorem acNumGates_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => acNumGates (S x) (R x)) encIn encNat Bs :=
  budget_natAdd (budget_natAdd (acOutOffset_inSpace hS hR) hS) (budget_const 1)

private theorem acMaxSlot_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => acMaxSlot (S x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natMul (budget_const 3)
      (budget_natAdd (budget_natMul hS hS) (budget_natMul (budget_const 2) hS)))
    (budget_const 12)

private theorem acOutWire_inSpace {n S R : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => acOutWire (n x) (S x) (R x)) encIn encNat Bs :=
  budget_natAdd (budget_natAdd hn (acOutOffset_inSpace hS hR)) hS

private theorem acPWire_inSpace {n S r u v : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hS : ComputableInSpace S encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x => acPWire (n x) (S x) (r x) (u x) (v x)) encIn encNat Bs := by
  have hS2 := budget_natMul hS hS
  have hS4 := budget_natMul hS2 hS2
  have huv := budget_natAdd (budget_natMul hu hS) hv
  have hpos := budget_natAdd
    (budget_natAdd
      (budget_natAdd (BalancedContraction.baseSize_inSpace hS)
        (budget_natMul (budget_natPred hr) (acRoundSize_inSpace hS))) hS4) huv
  have hidx := budget_ite (budget_natIsZero hr) huv hpos
  simpa only [acPWire, acPGateIdx, decide_eq_true_eq] using budget_natAdd hn hidx

private theorem acQWire_inSpace {n S r u v x y : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hS : ComputableInSpace S encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hx : ComputableInSpace x encIn encNat Bs)
    (hy : ComputableInSpace y encIn encNat Bs) :
    ComputableInSpace (fun a => acQWire (n a) (S a) (r a) (u a) (v a) (x a) (y a))
      encIn encNat Bs := by
  have hS2 := budget_natMul hS hS
  have hS4 := budget_natMul hS2 hS2
  have hS4S := budget_natMul hS4 hS
  have hq := BalancedContraction.quadIdx_inSpace hS hu hv hx hy
  have h0 := budget_natAdd (budget_natAdd hS2 (budget_natMul hq (budget_const 6))) (budget_const 5)
  have hoff := budget_natAdd
    (budget_natAdd (budget_natAdd (budget_natAdd hS4 hS2) (budget_natMul hS4 hS2)) hS4S) hS4S
  have hpos := budget_natAdd
    (budget_natAdd
      (budget_natAdd (BalancedContraction.baseSize_inSpace hS)
        (budget_natMul (budget_natPred hr) (acRoundSize_inSpace hS))) hoff) hq
  have hidx := budget_ite (budget_natIsZero hr) h0 hpos
  simpa only [acQWire, acQGateIdx, decide_eq_true_eq] using budget_natAdd hn hidx

private theorem oneBitOpTagArity_inSpace {n q : α → ℕ} {f0 f1 : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs) (hq : ComputableInSpace q encIn encNat Bs)
    (hf0 : ComputableInSpace f0 encIn encBool Bs) (hf1 : ComputableInSpace f1 encIn encBool Bs) :
    ComputableInSpace (fun x => oneBitOpTagArity (n x) (q x) (f0 x) (f1 x))
      encIn (encProd encNat encNat) Bs := by
  simpa only [oneBitOpTagArity, decide_eq_true_eq] using
    budget_ite hf0
      (budget_ite hf1 (budget_const (1, 0))
        (budget_ite (budget_natLt hq hn) (budget_const (0, 1)) (budget_const (1, 0))))
      (budget_ite hf1
        (budget_ite (budget_natLt hq hn) (budget_const (2, 2)) (budget_const (2, 0)))
        (budget_const (2, 0)))

private theorem twoBitOpTagArity_inSpace {n q1 q2 off : α → ℕ} {f00 f01 f10 f11 : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs) (hq1 : ComputableInSpace q1 encIn encNat Bs)
    (hq2 : ComputableInSpace q2 encIn encNat Bs)
    (hf00 : ComputableInSpace f00 encIn encBool Bs) (hf01 : ComputableInSpace f01 encIn encBool Bs)
    (hf10 : ComputableInSpace f10 encIn encBool Bs) (hf11 : ComputableInSpace f11 encIn encBool Bs)
    (hoff : ComputableInSpace off encIn encNat Bs) :
    ComputableInSpace
      (fun x => twoBitOpTagArity (n x) (q1 x) (q2 x) (f00 x) (f01 x) (f10 x) (f11 x) (off x))
      encIn (encProd encNat encNat) Bs := by
  simpa only [twoBitOpTagArity, decide_eq_true_eq] using
    budget_ite (budget_natIsZero hoff)
      (oneBitOpTagArity_inSpace hn hq2 hf00 hf01)
      (budget_ite (budget_natEq hoff (budget_const 1))
        (oneBitOpTagArity_inSpace hn hq2 hf10 hf11)
        (budget_ite (budget_natEq hoff (budget_const 2))
          (budget_ite (budget_natLt hq1 hn) (budget_const (0, 1)) (budget_const (1, 0)))
          (budget_ite (budget_natEq hoff (budget_const 3)) (budget_const (1, 2))
            (budget_ite (budget_natEq hoff (budget_const 4))
              (budget_ite (budget_natLt hq1 hn) (budget_const (1, 2)) (budget_const (2, 0)))
              (budget_const (2, 2))))))

private theorem twoBitWireAt_inSpace {n base q1 q2 off wIdx : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hbase : ComputableInSpace base encIn encNat Bs)
    (hq1 : ComputableInSpace q1 encIn encNat Bs) (hq2 : ComputableInSpace q2 encIn encNat Bs)
    (hoff : ComputableInSpace off encIn encNat Bs) (hw : ComputableInSpace wIdx encIn encNat Bs) :
    ComputableInSpace
      (fun x => twoBitWireAt (n x) (base x) (q1 x) (q2 x) (off x) (wIdx x)) encIn encNat Bs := by
  have hnb := budget_natAdd hn hbase
  have hw0 := budget_natIsZero hw
  simpa only [twoBitWireAt, decide_eq_true_eq] using
    budget_ite (budget_natIsZero hoff) hq2
      (budget_ite (budget_natEq hoff (budget_const 1)) hq2
        (budget_ite (budget_natEq hoff (budget_const 2)) hq1
          (budget_ite (budget_natEq hoff (budget_const 3))
            (budget_ite hw0 (budget_natAdd hnb (budget_const 2)) hnb)
            (budget_ite (budget_natEq hoff (budget_const 4))
              (budget_ite hw0 hq1 (budget_natAdd hnb (budget_const 1)))
              (budget_ite hw0 (budget_natAdd hnb (budget_const 3))
                (budget_natAdd hnb (budget_const 4)))))))

private theorem acOpTagArity_inSpace {n S R i : α → ℕ} {sp : ℕ → BalancedContraction.Spec}
    (hn : ComputableInSpace n encIn encNat Bs) (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs) (hi : ComputableInSpace i encIn encNat Bs)
    (haccept : ∀ {v : α → ℕ}, ComputableInSpace v encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).accept (v x)) encIn encBool Bs)
    (hpQ : ∀ {u v : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).pQuery (u x) (v x)) encIn encNat Bs)
    (hpT : ∀ (b : Bool) {u v : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).pTruth (u x) (v x) b) encIn encBool Bs)
    (hqQ1 : ∀ {u v a b : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs → ComputableInSpace a encIn encNat Bs →
      ComputableInSpace b encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).qQuery1 (u x) (v x) (a x) (b x)) encIn encNat Bs)
    (hqQ2 : ∀ {u v a b : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs → ComputableInSpace a encIn encNat Bs →
      ComputableInSpace b encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).qQuery2 (u x) (v x) (a x) (b x)) encIn encNat Bs)
    (hqT : ∀ (b1 b2 : Bool) {u v a b : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs → ComputableInSpace a encIn encNat Bs →
      ComputableInSpace b encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).qTruth (u x) (v x) (a x) (b x) b1 b2)
        encIn encBool Bs) :
    ComputableInSpace (fun x => acOpTagArity (n x) (S x) (R x) (sp (n x)) (i x))
      encIn (encProd encNat encNat) Bs := by
  have hS2 := budget_natMul hS hS
  have hS4 := budget_natMul hS2 hS2
  have hS4S := budget_natMul hS4 hS
  have hBS := BalancedContraction.baseSize_inSpace hS
  have hOO := acOutOffset_inSpace hS hR
  have hRS := acRoundSize_inSpace hS
  have hu1 := budget_natDiv hi hS
  have hv1 := budget_natMod hi hS
  have hb1 := oneBitOpTagArity_inSpace hn (hpQ hu1 hv1) (hpT false hu1 hv1) (hpT true hu1 hv1)
  have hi2 := budget_natSub hi hS2
  have hqIdx2 := budget_natDiv hi2 (budget_const 6)
  obtain ⟨hu2, hv2, hx2, hy2⟩ := BalancedContraction.quadDecode_inSpace hS hqIdx2
  have hb2 := twoBitOpTagArity_inSpace hn (hqQ1 hu2 hv2 hx2 hy2) (hqQ2 hu2 hv2 hx2 hy2)
    (hqT false false hu2 hv2 hx2 hy2) (hqT false true hu2 hv2 hx2 hy2)
    (hqT true false hu2 hv2 hx2 hy2) (hqT true true hu2 hv2 hx2 hy2)
    (budget_natMod hi2 (budget_const 6))
  have hrem := budget_natMod (budget_natSub hi hBS) hRS
  have hT1 := budget_natAdd hS4 hS2
  have hT2 := budget_natAdd hT1 (budget_natMul hS4 hS2)
  have hT3 := budget_natAdd hT2 hS4S
  have hT4 := budget_natAdd hT3 hS4S
  let encNN := encProd encNat encNat
  have h12 : ComputableInSpace (fun _ : α => (1, 2)) encIn encNN Bs := budget_const (1, 2)
  have h20 : ComputableInSpace (fun _ : α => (2, 0)) encIn encNN Bs := budget_const (2, 0)
  have hb3 := budget_ite (budget_natLt hrem hS4) h12
    (budget_ite (budget_natLt hrem hT1) (budget_prod (budget_const 2) hS2)
      (budget_ite (budget_natLt hrem hT2) h12
        (budget_ite (budget_natLt hrem hT3) h12
          (budget_ite (budget_natLt hrem hT4) h12
            (budget_prod (budget_const 2) (budget_natAdd (budget_natAdd hS2 hS) hS))))))
  have hj4 := budget_natSub hi hOO
  have hb4 := budget_ite (budget_natLt hj4 hS)
    (budget_ite (haccept hj4) h12 h20)
    (budget_prod (budget_const 2) hS)
  simpa only [acOpTagArity, decide_eq_true_eq] using
    budget_ite (budget_natLt hi hS2) hb1
      (budget_ite (budget_natLt hi hBS) hb2 (budget_ite (budget_natLt hi hOO) hb3 hb4))

private theorem acWireAt_inSpace {n S R i wIdx : α → ℕ} {sp : ℕ → BalancedContraction.Spec}
    (hn : ComputableInSpace n encIn encNat Bs) (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs) (hi : ComputableInSpace i encIn encNat Bs)
    (hw : ComputableInSpace wIdx encIn encNat Bs)
    (hstart : ComputableInSpace (fun x => (sp (n x)).start) encIn encNat Bs)
    (hpQ : ∀ {u v : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).pQuery (u x) (v x)) encIn encNat Bs)
    (hqQ1 : ∀ {u v a b : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs → ComputableInSpace a encIn encNat Bs →
      ComputableInSpace b encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).qQuery1 (u x) (v x) (a x) (b x)) encIn encNat Bs)
    (hqQ2 : ∀ {u v a b : α → ℕ}, ComputableInSpace u encIn encNat Bs →
      ComputableInSpace v encIn encNat Bs → ComputableInSpace a encIn encNat Bs →
      ComputableInSpace b encIn encNat Bs →
      ComputableInSpace (fun x => (sp (n x)).qQuery2 (u x) (v x) (a x) (b x)) encIn encNat Bs) :
    ComputableInSpace (fun x => acWireAt (n x) (S x) (R x) (sp (n x)) (i x) (wIdx x))
      encIn encNat Bs := by
  have hS2 := budget_natMul hS hS
  have hS4 := budget_natMul hS2 hS2
  have hS4S := budget_natMul hS4 hS
  have hBS := BalancedContraction.baseSize_inSpace hS
  have hOO := acOutOffset_inSpace hS hR
  have hRS := acRoundSize_inSpace hS
  have hb1 := hpQ (budget_natDiv hi hS) (budget_natMod hi hS)
  have hi2 := budget_natSub hi hS2
  have hqIdx2 := budget_natDiv hi2 (budget_const 6)
  obtain ⟨hu2, hv2, hx2, hy2⟩ := BalancedContraction.quadDecode_inSpace hS hqIdx2
  have hw0 := budget_natIsZero hw
  have hb2 := twoBitWireAt_inSpace hn (budget_natAdd hS2 (budget_natMul hqIdx2 (budget_const 6)))
    (hqQ1 hu2 hv2 hx2 hy2) (hqQ2 hu2 hv2 hx2 hy2) (budget_natMod hi2 (budget_const 6)) hw
  have hi3 := budget_natSub hi hBS
  have hr3 := budget_natDiv hi3 hRS
  have hrem := budget_natMod hi3 hRS
  have hrBase := budget_natAdd (budget_natAdd hn hBS) (budget_natMul hr3 hRS)
  have hT1 := budget_natAdd hS4 hS2
  have hT2 := budget_natAdd hT1 (budget_natMul hS4 hS2)
  have hT3 := budget_natAdd hT2 hS4S
  have hT4 := budget_natAdd hT3 hS4S
  obtain ⟨hu3a, hv3a, hx3a, hy3a⟩ := BalancedContraction.quadDecode_inSpace hS hrem
  have hb3a := budget_ite hw0
    (acQWire_inSpace hn hS hr3 hu3a hv3a hx3a hy3a) (acPWire_inSpace hn hS hr3 hx3a hy3a)
  have hb3b := budget_natAdd (budget_natAdd hrBase (budget_natMul (budget_natSub hrem hS4) hS2)) hw
  have hidx3c := budget_natSub hrem hT1
  obtain ⟨hu3c, hv3c, hx3c, hy3c⟩ :=
    BalancedContraction.quadDecode_inSpace hS (budget_natDiv hidx3c hS2)
  have hab3c := budget_natMod hidx3c hS2
  have ha3c := budget_natDiv hab3c hS
  have hb3c_ := budget_natMod hab3c hS
  have hb3c := budget_ite hw0
    (acQWire_inSpace hn hS hr3 hu3c hv3c ha3c hb3c_)
    (acQWire_inSpace hn hS hr3 ha3c hb3c_ hx3c hy3c)
  have hidx3d := budget_natSub hrem hT2
  obtain ⟨hu3d, hv3d, hx3d, hy3d⟩ :=
    BalancedContraction.quadDecode_inSpace hS (budget_natDiv hidx3d hS)
  have hw3d := budget_natMod hidx3d hS
  have hb3d := budget_ite hw0
    (acPWire_inSpace hn hS hr3 hu3d hw3d) (acQWire_inSpace hn hS hr3 hw3d hv3d hx3d hy3d)
  have hidx3e := budget_natSub hrem hT3
  obtain ⟨hu3e, hv3e, hx3e, hy3e⟩ :=
    BalancedContraction.quadDecode_inSpace hS (budget_natDiv hidx3e hS)
  have hw3e := budget_natMod hidx3e hS
  have hb3e := budget_ite hw0
    (acQWire_inSpace hn hS hr3 hu3e hw3e hx3e hy3e) (acPWire_inSpace hn hS hr3 hw3e hv3e)
  have hqIdx3f := budget_natSub hrem hT4
  have hrB1 := budget_natAdd (budget_natAdd hrBase hS4) hS2
  have hrB2 := budget_natAdd hrB1 (budget_natMul hS4 hS2)
  have hrB3 := budget_natAdd hrB2 hS4S
  have hoC := budget_natAdd hrB1 (budget_natMul hqIdx3f hS2)
  have hoL := budget_natAdd hrB2 (budget_natMul hqIdx3f hS)
  have hoR := budget_natAdd hrB3 (budget_natMul hqIdx3f hS)
  have hS2S := budget_natAdd hS2 hS
  have hb3f := budget_ite (budget_natLt hw hS2) (budget_natAdd hoC hw)
    (budget_ite (budget_natLt hw hS2S) (budget_natAdd hoL (budget_natSub hw hS2))
      (budget_natAdd hoR (budget_natSub hw hS2S)))
  have hb3 := budget_ite (budget_natLt hrem hS4) hb3a
    (budget_ite (budget_natLt hrem hT1) hb3b
      (budget_ite (budget_natLt hrem hT2) hb3c
        (budget_ite (budget_natLt hrem hT3) hb3d
          (budget_ite (budget_natLt hrem hT4) hb3e hb3f))))
  have hj4 := budget_natSub hi hOO
  have hb4 := budget_ite (budget_natLt hj4 hS)
    (acPWire_inSpace hn hS hR hstart hj4) (budget_natAdd (budget_natAdd hn hOO) hw)
  simpa only [acWireAt, decide_eq_true_eq] using
    budget_ite (budget_natLt hi hS2) hb1
      (budget_ite (budget_natLt hi hBS) hb2 (budget_ite (budget_natLt hi hOO) hb3 hb4))

end UnboundedSpace

end UnboundedContraction

/-! ### Venkateswaran–Ruzzo inclusions: `AC¹`, `LogspaceUniformNC 2`, and `LogCFL ⊂ PolyL` -/

section MainTheorems

/-- The `BalancedContraction.Spec` of an `AuxPDA` at input length `n` and window `s`. -/
private noncomputable def auxPDASpec {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (M : AuxPDA k Bool StackSym State') (n s : ℕ) :
    BalancedContraction.Spec where
  pQuery u _ := surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u
  pTruth u v b := decide (u = v) || staySurfBool M n s u v b
  qQuery1 u _ _ _ := surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u
  qQuery2 _ _ _ y := surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s y
  qTruth u v a b b1 b2 :=
    (decide (u = a) && decide (v = b)) || pushPopSurfBool M n s u a b v b1 b2
  start := startSurfID M n s
  accept v := acceptSurfBool (k := k) (StackSym := StackSym) (State' := State') n s v


private theorem auxPDASpec_hP0 {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M : AuxPDA k Bool StackSym State') (n s : ℕ) (x : BitString n)
    (u v : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s)) :
    (if (List.ofFn x).getD ((auxPDASpec M n s).pQuery u.val v.val) false
      then (auxPDASpec M n s).pTruth u.val v.val true
      else (auxPDASpec M n s).pTruth u.val v.val false) = true ↔
      u = v ∨ staySurfBool M n s u.val v.val
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          n s u.val) false) = true := by
  let b := (List.ofFn x).getD
    (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u.val) false
  change (if b = true then decide (u.val = v.val) || staySurfBool M n s u.val v.val true
    else decide (u.val = v.val) || staySurfBool M n s u.val v.val false) = true ↔
    u = v ∨ staySurfBool M n s u.val v.val b = true
  cases b <;> simp [Fin.ext_iff]

private theorem auxPDASpec_hQ0 {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M : AuxPDA k Bool StackSym State') (n s : ℕ) (x : BitString n)
    (u v a b : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s)) :
    (if (List.ofFn x).getD ((auxPDASpec M n s).qQuery1 u.val v.val a.val b.val) false then
        (if (List.ofFn x).getD ((auxPDASpec M n s).qQuery2 u.val v.val a.val b.val) false
          then (auxPDASpec M n s).qTruth u.val v.val a.val b.val true true
          else (auxPDASpec M n s).qTruth u.val v.val a.val b.val true false)
      else
        (if (List.ofFn x).getD ((auxPDASpec M n s).qQuery2 u.val v.val a.val b.val) false
          then (auxPDASpec M n s).qTruth u.val v.val a.val b.val false true
          else (auxPDASpec M n s).qTruth u.val v.val a.val b.val false false)) = true ↔
      (u = a ∧ v = b) ∨ pushPopSurfBool M n s u.val a.val b.val v.val
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          n s u.val) false)
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          n s b.val) false) = true := by
  let b1 := (List.ofFn x).getD
    (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u.val) false
  let b2 := (List.ofFn x).getD
    (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s b.val) false
  change (if b1 = true then
      if b2 = true then (decide (u.val = a.val) && decide (v.val = b.val)) ||
        pushPopSurfBool M n s u.val a.val b.val v.val true true
      else (decide (u.val = a.val) && decide (v.val = b.val)) ||
        pushPopSurfBool M n s u.val a.val b.val v.val true false
    else
      if b2 = true then (decide (u.val = a.val) && decide (v.val = b.val)) ||
        pushPopSurfBool M n s u.val a.val b.val v.val false true
      else (decide (u.val = a.val) && decide (v.val = b.val)) ||
        pushPopSurfBool M n s u.val a.val b.val v.val false false) = true ↔
    (u = a ∧ v = b) ∨ pushPopSurfBool M n s u.val a.val b.val v.val b1 b2 = true
  cases b1 <;> cases b2 <;> simp [Fin.ext_iff]

private theorem mem_LogCFL_contraction_spec {A : Language Bool}
    (hA : (A : Set (List Bool)) ∈ LogCFL encBits) :
    ∃ (S R : ℕ → ℕ) (sp : ℕ → BalancedContraction.Spec) (Kr : ℕ)
      (_ : ∀ n, 1 ≤ S n) (hstart : ∀ n, (sp n).start < S n),
      PolynomiallyBounded S ∧ PolynomiallyBounded R ∧
      (∀ n, R n ≤ Kr * (Nat.log 2 n + 1)) ∧
      (∀ n (x : BitString n),
        ∃ (stay : Fin (S n) → Fin (S n) → Prop)
          (pp : Fin (S n) → Fin (S n) → Fin (S n) → Fin (S n) → Prop),
          (∀ u v : Fin (S n),
            (if (List.ofFn x).getD ((sp n).pQuery u.val v.val) false
              then (sp n).pTruth u.val v.val true else (sp n).pTruth u.val v.val false) = true ↔
              u = v ∨ stay u v) ∧
          (∀ u v a b : Fin (S n),
            (if (List.ofFn x).getD ((sp n).qQuery1 u.val v.val a.val b.val) false then
                (if (List.ofFn x).getD ((sp n).qQuery2 u.val v.val a.val b.val) false
                  then (sp n).qTruth u.val v.val a.val b.val true true
                  else (sp n).qTruth u.val v.val a.val b.val true false)
              else
                (if (List.ofFn x).getD ((sp n).qQuery2 u.val v.val a.val b.val) false
                  then (sp n).qTruth u.val v.val a.val b.val false true
                  else (sp n).qTruth u.val v.val a.val b.val false false)) = true ↔
              (u = a ∧ v = b) ∨ pp u a b v) ∧
          ((balancedCircuit (⟨(sp n).start, hstart n⟩ : Fin (S n))
              (fun v => (sp n).accept v.val = true) stay pp (R n)).Eval .output ↔
            List.ofFn x ∈ A)) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2.1)
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2.2)
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => S p.1.2.1)
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => R p.1.2.1)
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => (sp p.1.2.1).start)
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      (∀ {v : (ℕ × ℕ × ℕ) × Bool → ℕ},
        ComputableInSpace v WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace (fun p => (sp p.1.2.1).accept (v p))
          WriterSpec.encStepIn encBool (fun p => wBudget p.1)) ∧
      (∀ {u v : (ℕ × ℕ × ℕ) × Bool → ℕ},
        ComputableInSpace u WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace v WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace (fun p => (sp p.1.2.1).pQuery (u p) (v p))
          WriterSpec.encStepIn encNat (fun p => wBudget p.1)) ∧
      (∀ (b : Bool) {u v : (ℕ × ℕ × ℕ) × Bool → ℕ},
        ComputableInSpace u WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace v WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace (fun p => (sp p.1.2.1).pTruth (u p) (v p) b)
          WriterSpec.encStepIn encBool (fun p => wBudget p.1)) ∧
      (∀ {u v x y : (ℕ × ℕ × ℕ) × Bool → ℕ},
        ComputableInSpace u WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace v WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace x WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace y WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace (fun p => (sp p.1.2.1).qQuery1 (u p) (v p) (x p) (y p))
          WriterSpec.encStepIn encNat (fun p => wBudget p.1)) ∧
      (∀ {u v x y : (ℕ × ℕ × ℕ) × Bool → ℕ},
        ComputableInSpace u WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace v WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace x WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace y WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace (fun p => (sp p.1.2.1).qQuery2 (u p) (v p) (x p) (y p))
          WriterSpec.encStepIn encNat (fun p => wBudget p.1)) ∧
      (∀ (b1 b2 : Bool) {u v x y : (ℕ × ℕ × ℕ) × Bool → ℕ},
        ComputableInSpace u WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace v WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace x WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace y WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
        ComputableInSpace (fun p => (sp p.1.2.1).qTruth (u p) (v p) (x p) (y p) b1 b2)
          WriterSpec.encStepIn encBool (fun p => wBudget p.1)) := by
  classical
  obtain ⟨k, StackSym, State, hfinStack, hfinState, M, cs, t, hpolyT, hdec⟩ := hA
  let := Fintype.ofFinite StackSym
  let := Fintype.ofFinite State
  obtain ⟨At, Dt, htLe⟩ := hpolyT.exists_le
  let M' := M.withEmptyStackHalt
  let sFn (n : ℕ) := cs * (Nat.log2 n + 1)
  let tFn (n : ℕ) := At * (n + 1) ^ Dt
  let S (n : ℕ) := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n (sFn n)
  let R (n : ℕ) := roundsForSize (4 * tFn n + 3)
  let sp (n : ℕ) := auxPDASpec M' n (sFn n)
  obtain ⟨Kr, hKr⟩ := rounds_le_mul_log At Dt
  have hS_poly : PolynomiallyBounded S :=
    polynomiallyBounded_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) cs
  have hR_poly : PolynomiallyBounded R :=
    (show PolynomiallyBounded fun n => Kr * (n + 1) by fun_prop).mono_of_le fun n =>
      (hKr n).trans (Nat.mul_le_mul_left Kr (Nat.succ_le_succ (Nat.log_le_self 2 n)))
  have hs := (ComputableInSpace.fst encNat3 encBool).weaken (S₁ := fun p => wBudget p.1)
    (.of_le_linear 2 0 fun p => by
      simp only [length_encProd, encBool_apply, wBudget]
      enc_len [encNat_apply, zero_add, add_zero, Order.add_one_le_iff])
  have hn := fst' (snd' hs)
  have ht_sp := budget_natMul (budget_const At)
    (budget_natPow (budget_natAdd hn (budget_const 1)) Dt)
  have hR_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => R p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
    (budget_natMul (budget_const 6)
      (log2_add_one_inSpace (budget_natAdd (budget_natMul (budget_const 4) ht_sp)
        (budget_const 3)))).of_enc_eq fun _ => rfl
  refine ⟨S, R, sp, Kr, fun n => surfBound_pos k _ _ n (sFn n),
    fun n => startSurfID_lt M' n (sFn n), hS_poly, hR_poly, hKr, fun n x => ?_,
    hn, snd' (snd' hs),
    surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) cs hn, hR_sp,
    startSurfID_inSpace M' cs hn,
    fun hv => acceptSurfBool_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
      cs hn hv,
    fun hu _ => surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
      cs hn hu,
    fun b _ _ hu hv =>
      budget_boolOr (budget_natEq hu hv) (staySurfBool_inSpace M' cs b hn hu hv),
    fun hu _ _ _ => surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
      cs hn hu,
    fun _ _ _ hy => surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
      cs hn hy,
    fun b1 b2 _ _ _ _ hu hv ha hb =>
      budget_boolOr (budget_boolAnd (budget_natEq hu ha) (budget_natEq hv hb))
        (pushPopSurfBool_inSpace M' cs b1 b2 hn hu ha hb hv)⟩
  obtain ⟨hs', ht', hacc⟩ := hdec (List.ofFn x)
  exact ⟨_, _, auxPDASpec_hP0 M' n (sFn n) x, auxPDASpec_hQ0 M' n (sFn n) x,
    (auxPDA_balancedCircuit_iff M x
      (by simpa only [encBits_apply, List.length_ofFn, sFn] using hs')
      (ht'.mono (by simpa only [encBits_apply, List.length_ofFn, tFn] using htLe (List.ofFn x)))
      ).trans hacc.symm⟩

/-- Logspace semi-unbounded balanced-contraction specification for any language `A ∈ LogCFL`:
packages the `O(log n)`-depth semi-unbounded NNF circuit family `acCircuit` together with
linear-workspace (`wBudget`) slot-level accessors ready for `WriterSpec` emission into
`Unbounded.encCircuit 1`. -/
theorem BalancedContraction.exists_logSpace_semiUnbounded_spec_of_mem_LogCFL
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ LogCFL encBits) :
    ∃ (C : ∀ n, Circuit Unbounded.signature n 1) (c : ℕ)
      (numG maxSlot outW : ℕ → ℕ)
      (opTag arity : ℕ → ℕ → ℕ) (wireAt : ℕ → ℕ → ℕ → ℕ),
      PolynomiallyBounded numG ∧
      PolynomiallyBounded maxSlot ∧
      (∀ n, 1 ≤ maxSlot n ∧
        (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
        (C n).depth ≤ c * (Nat.log 2 n + 1) ∧
        (∀ k : Fin (C n).size, match ((C n).program.lines k).op with
          | .and m => m ≤ 2
          | .not => ∀ a, ∃ i : Fin n, ((C n).program.lines k).wires a = .input i
          | .or _ => True) ∧
        (C n).code = ((List.range (numG n)).map fun i =>
          (if opTag n i = 0 then .not else if opTag n i = 1 then .and (arity n i)
            else .or (arity n i),
          (List.range (arity n i)).map (wireAt n i)), [outW n]) ∧
        ∀ i < numG n,
          (if opTag n i = 0 then 0 else if opTag n i = 1 then 2 * arity n i + 1
            else 2 * arity n i + 2) + arity n i + 2 ≤ maxSlot n) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => numG p.1.2.1)
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => maxSlot p.1.2.1)
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => outW p.1.2.1)
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool =>
          opTag p.1.2.1 (p.1.2.2 / maxSlot p.1.2.1))
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool =>
          arity p.1.2.1 (p.1.2.2 / maxSlot p.1.2.1))
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool =>
          let n := p.1.2.1
          let ms := maxSlot n
          let i := p.1.2.2 / ms
          let slot := p.1.2.2 % ms
          let oN := if opTag n i = 0 then 0 else if opTag n i = 1 then 2 * arity n i + 1
            else 2 * arity n i + 2
          wireAt n i (slot - (oN + 1)))
        WriterSpec.encStepIn encNat (fun p => wBudget p.1) := by
  obtain ⟨S, R, sp, Kr, hS, hstart, hS_poly, hR_poly, hKr, hEval,
      hn, hidx, hS_sp, hR_sp, hst, hacc, hpQ, hpT, hqQ1, hqQ2, hqT⟩ :=
    mem_LogCFL_contraction_spec hL
  have hNumG_poly : PolynomiallyBounded fun n => acNumGates (S n) (R n) := by
    unfold acNumGates acOutOffset acRoundSize BalancedContraction.baseSize
    dsimp only; fun_prop
  have hSlot_poly : PolynomiallyBounded fun n => acMaxSlot (S n) := by
    unfold acMaxSlot; fun_prop
  have hMS_sp := acMaxSlot_inSpace hS_sp
  have hgi := budget_natDiv hidx hMS_sp
  have hslot := budget_natMod hidx hMS_sp
  have hopAr_sp := acOpTagArity_inSpace (sp := sp) hn hS_sp hR_sp hgi hacc hpQ hpT hqQ1 hqQ2 hqT
  have hopTag_sp : ComputableInSpace (fun p => acOpTag p.1.2.1 (S p.1.2.1) (R p.1.2.1)
      (sp p.1.2.1) (p.1.2.2 / acMaxSlot (S p.1.2.1)))
      WriterSpec.encStepIn encNat fun p => wBudget p.1 := hopAr_sp.fst'
  have harity_sp : ComputableInSpace (fun p => acArity p.1.2.1 (S p.1.2.1) (R p.1.2.1)
      (sp p.1.2.1) (p.1.2.2 / acMaxSlot (S p.1.2.1)))
      WriterSpec.encStepIn encNat fun p => wBudget p.1 := hopAr_sp.snd'
  have hoN_sp := budget_ite (budget_natIsZero hopTag_sp) (budget_const 0)
    (budget_ite (budget_natEq hopTag_sp (budget_const 1))
      (budget_natAdd (budget_natMul (budget_const 2) harity_sp) (budget_const 1))
      (budget_natAdd (budget_natMul (budget_const 2) harity_sp) (budget_const 2)))
  have hwIdx_sp := budget_natSub hslot (budget_natAdd hoN_sp (budget_const 1))
  have hwire_sp := acWireAt_inSpace (sp := sp) hn hS_sp hR_sp hgi hwIdx_sp hst hpQ hqQ1 hqQ2
  refine ⟨fun n => acCircuit n (S n) (R n) (sp n) (hS n) (hstart n),
    2 * Kr + 5, fun n => acNumGates (S n) (R n), fun n => acMaxSlot (S n),
    fun n => acOutWire n (S n) (R n),
    fun n i => acOpTag n (S n) (R n) (sp n) i,
    fun n i => acArity n (S n) (R n) (sp n) i,
    fun n i j => acWireAt n (S n) (R n) (sp n) i j,
    hNumG_poly, hSlot_poly, fun n => ?_,
    acNumGates_inSpace hS_sp hR_sp, hMS_sp, acOutWire_inSpace hn hS_sp hR_sp,
    hopTag_sp, harity_sp, ?_⟩
  · refine ⟨by dsimp only [acMaxSlot]; omega, fun x => ?_, ?_,
      isSemiUnboundedNNF_acCircuit n (S n) (R n) (sp n) (hS n) (hstart n), ?_,
      fun i _ => acSlot_bound n (S n) (R n) (sp n) i⟩
    · funext j; fin_cases j
      obtain ⟨stay, pp, hP0, hQ0, hiff⟩ := hEval n x
      change (acCircuit n (S n) (R n) (sp n) (hS n) (hstart n)).eval Unbounded.interpretation x 0 =
        L.slice n x
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff,
        eval_acCircuit_eq_true_iff n (S n) (R n) (sp n) (hS n) (hstart n) x stay pp hP0 hQ0]
      exact hiff
    · have hd := depth_acCircuit_le n (S n) (R n) (sp n) (hS n) (hstart n)
      have hr := hKr n
      have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
      dsimp only; nlinarith
    · rw [code_acCircuit n (S n) (R n) (sp n) (hS n) (hstart n)]
      exact Prod.ext (List.map_congr_left fun i _ => acGateCode_eq_spec n (S n) (R n) (sp n) i) rfl
  · exact hwire_sp.of_enc_eq fun _ => by simp only [decide_eq_true_eq]

/-- **Non-uniform `LogCFL ⊆ AC¹`** (after [Venkateswaran][Venkateswaran1991]): every language
decided by a logarithmic-space, polynomial-time `AuxPDA` (`Cslib.Complexity.LogCFL`
[Sudborough1978]) is decided by a non-uniform family of polynomial-size, `O(log n)`-depth unbounded
fan-in Boolean circuits (`Cslib.Circuits.Boolean.AC 1`; Venkateswaran's exact characterization uses
uniform semi-unbounded fan-in `SAC¹`). -/
theorem LogCFL_subset_AC_one : LogCFL encBits ⊆ AC 1 := by
  intro A hA
  obtain ⟨C, c, numG, _, _, _, _, _, hNumG_poly, _, hspec, _⟩ :=
    BalancedContraction.exists_logSpace_semiUnbounded_spec_of_mem_LogCFL (L := A) hA
  refine ⟨c, numG, hNumG_poly, fun n => ?_⟩
  obtain ⟨_, hcomp, hdepth, _, hcode, _⟩ := hspec n
  refine ⟨C n, hcomp, by simpa only [pow_one] using hdepth, ?_⟩
  rw [← Circuit.length_code_fst, hcode]
  simp only [List.length_map, List.length_range, le_refl]

/-- **Venkateswaran–Ruzzo `L`-uniform simulation: `LogCFL ⊆ L`-uniform `NC²`**
([Ruzzo][Ruzzo1980], [Venkateswaran][Venkateswaran1991]): every language in `LogCFL` is decided by
an `L`-uniform family of polynomial-size, `O((⌊log₂ n⌋ + 1)²)`-depth fan-in-2 De Morgan circuits
emitted in deterministic logarithmic space via `WriterSpec` (which in particular places `LogCFL` in
`NC 2` via `LogspaceUniformDepthClass.subset_depthClass`). -/
theorem LogCFL_subset_LUniformNC_two : LogCFL encBits ⊆ LogspaceUniformNC 2 := by
  intro A hA
  obtain ⟨S, R, sp, Kr, hS, hstart, hS_poly, hR_poly, hKr, hEval,
      hn, hi, hS_sp, hR_sp, hst, hacc, hpQ, hpT, hqQ1, hqQ2, hqT⟩ :=
    mem_LogCFL_contraction_spec (A := A) hA
  let C (n : ℕ) : Circuit signature n 1 :=
    BalancedContraction.circuit n (S n) (R n) (sp n) (hS n) (hstart n)
  have hM_poly : PolynomiallyBounded fun n => BalancedContraction.maxFanIn (S n) := by
    unfold BalancedContraction.maxFanIn; fun_prop
  obtain ⟨Kh, hKh⟩ := size_poly_le_mul_log hM_poly
  have hNumG_poly : PolynomiallyBounded fun n => BalancedContraction.numGates (S n) (R n) := by
    have hdom : PolynomiallyBounded fun n =>
        BalancedContraction.baseSize (S n) +
          R n * ((S n * S n + (S n * S n) * (S n * S n)) *
            (4 * BalancedContraction.maxFanIn (S n))) +
          4 * BalancedContraction.maxFanIn (S n) := by
      unfold BalancedContraction.baseSize BalancedContraction.maxFanIn
      fun_prop
    refine hdom.mono_of_le fun n => ?_
    have hts : BalancedContraction.treeSize (S n) ≤ 4 * BalancedContraction.maxFanIn (S n) := by
      have htl := BalancedContraction.treeLeaves_le_two_mul (hS n)
      dsimp only [BalancedContraction.treeSize]; omega
    dsimp only [BalancedContraction.numGates, BalancedContraction.outOffset,
      BalancedContraction.roundSize, BalancedContraction.roundPSize,
      BalancedContraction.roundQSize]
    have hmul : (S n * S n * BalancedContraction.treeSize (S n) +
        (S n * S n) * (S n * S n) * BalancedContraction.treeSize (S n)) ≤
        (S n * S n + (S n * S n) * (S n * S n)) * (4 * BalancedContraction.maxFanIn (S n)) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_left _ hts
    have hr := Nat.mul_le_mul_left (R n) hmul
    omega
  -- Logspace uniformity via `MatrixSquaring.computableInLogSpace_encCircuit`
  have hgen : ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) :=
    computableInLogSpace_encCircuit C
      (fun n => BalancedContraction.numGates (S n) (R n))
      (fun n i => BalancedContraction.gateCode n (S n) (R n) (sp n) i)
      (fun n => BalancedContraction.outWire n (S n) (R n))
      (fun n => BalancedContraction.code_circuit n (S n) (R n) (sp n) (hS n) (hstart n))
      hNumG_poly (BalancedContraction.numGates_inSpace hS_sp hR_sp)
      (BalancedContraction.gateCode_inSpace (sp := sp) hn hS_sp hR_sp hi
        hst hacc hpQ hpT hqQ1 hqQ2 hqT)
      (BalancedContraction.outWire_inSpace hn hS_sp hR_sp)
  -- Depth bound `O((⌊log₂ n⌋ + 1)²)`
  let K := 3 + (Kr + 1) * (1 + Kh)
  refine ⟨C, hgen, K, fun n => ⟨fun x => ?_, ?_⟩⟩
  · funext j; fin_cases j
    obtain ⟨stay, pp, hP0, hQ0, hiff⟩ := hEval n x
    let L : Language Bool := A
    change (C n).eval interpretation x 0 = L.slice n x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff,
      show (C n).eval interpretation x 0 =
        (BalancedContraction.circuit n (S n) (R n) (sp n) (hS n) (hstart n)).eval
          interpretation x 0 from rfl,
      BalancedContraction.eval_circuit_eq_true_iff n (S n) (R n) (sp n) (hS n) (hstart n)
        x stay pp hP0 hQ0]
    exact hiff
  · have hd := BalancedContraction.depth_circuit_le n (S n) (R n) (sp n) (hS n) (hstart n)
    have hr := hKr n
    have hh := hKh n
    set L := Nat.log 2 n + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL
    have hL2 : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
    have hmul : (R n + 1) * (1 + BalancedContraction.treeHeight (S n)) ≤
        ((Kr + 1) * L) * ((1 + Kh) * L) :=
      Nat.mul_le_mul (by nlinarith) (by dsimp only [BalancedContraction.treeHeight]; nlinarith)
    have hring : ((Kr + 1) * L) * ((1 + Kh) * L) = (Kr + 1) * (1 + Kh) * L ^ 2 := by ring
    dsimp only [BalancedContraction.depthBound, K, C] at hd ⊢
    change (BalancedContraction.circuit n (S n) (R n) (sp n) (hS n) (hstart n)).depth ≤
      (3 + (Kr + 1) * (1 + Kh)) * L ^ 2
    nlinarith

/-- **`LogCFL ⊆ P ∩ PolyL`**: composing `LogCFL ⊆ LogspaceUniformNC 2` with
`LogspaceUniformNCAll_subset_P` and `LogspaceUniformNCAll_subset_PolyL`. -/
theorem LogCFL_subset_P_inter_PolyL : LogCFL encBits ⊆ P encBits ∩ PolyL encBits :=
  (LogCFL_subset_LUniformNC_two.trans fun _ h => mem_LogspaceUniformNCAll.mpr ⟨2, h⟩).trans
    (Set.subset_inter LogspaceUniformNCAll_subset_P LogspaceUniformNCAll_subset_PolyL)

/-- **`LogCFL ⊊ PolyL`**: deterministic polylogarithmic space strictly contains `LogCFL` (via
`LogCFL ⊆ LogspaceUniformNC 2 ⊆ DSPACE(log₂² n) ⊊ DSPACE(log₂³ n) ⊆ PolyL`). -/
theorem LogCFL_ssubset_PolyL : LogCFL encBits ⊂ PolyL encBits :=
  (Set.ssubset_of_subset_of_ssubset
    (LogCFL_subset_LUniformNC_two.trans
      (LogspaceUniformNC_subset_DSPACE_log2_pow (by decide)))
    (DSPACE_log2_pow_ssubset_DSPACE_log2_pow_succ 1)).trans_subset
    (DSPACE_log2_pow_subset_PolyL 3)

/-- **`LogCFL ⊊ DSPACE(n)`**: deterministic linear space strictly contains `LogCFL` (via
`LogCFL ⊆ LogspaceUniformNC 2 ⊆ PolyL ⊊ DSPACE(n)`). -/
theorem LogCFL_ssubset_DSPACE_id : LogCFL encBits ⊂ DSPACE encBits id :=
  Set.ssubset_of_subset_of_ssubset
    (LogCFL_subset_LUniformNC_two.trans fun _ h => mem_LogspaceUniformNCAll.mpr ⟨2, h⟩)
    LogspaceUniformNCAll_ssubset_DSPACE_id

/-- **`LogCFL ⊊ PSPACE`**: deterministic polynomial space strictly contains `LogCFL` (via
`LogCFL ⊆ LogspaceUniformNC 2 ⊆ PolyL ⊊ PSPACE`). -/
theorem LogCFL_ssubset_PSPACE : LogCFL encBits ⊂ PSPACE encBits :=
  Set.ssubset_of_subset_of_ssubset
    (LogCFL_subset_LUniformNC_two.trans fun _ h => mem_LogspaceUniformNCAll.mpr ⟨2, h⟩)
    LogspaceUniformNCAll_ssubset_PSPACE

end MainTheorems

end Cslib.Circuits.Boolean
