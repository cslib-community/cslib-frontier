/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Communication.DagProtocol
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Consistent `t`-NOT polarity-swap Karchmer–Wigderson DAG protocols

This module formalizes consistent `t`-portal polarity-swap Karchmer–Wigderson (KW) DAG protocols
defined over an underlying unpolarized topological DAG `UnpolDAG`, provides compilers in both
directions between fan-in-2 `{∧, ∨}`, fan-in-1 `{¬}` Boolean circuits (`NotCircuit`) and
consistent `t`-portal KW DAG protocols (`circuitToKw` and `kwToCircuit`, with a one-way gate-level
round-trip `kwToCircuit_circuitToKw_gates` — not a bijection on `ConsistentKwProtocol`, and with
one-way lowering `toDagProtocol` to `Cslib.Communication.DagProtocol`), proves polarity-parity,
odd inversion swap parity, same-`ν` zero-swap termination, decreasing portal chain structure, the
`K_t` live portal-tournament theorem for functions with decrease `≥ 3 * 2 ^ (t - 2)`, and a
monotone formula construction `formulaHPlus` satisfying `leafSize ≤ F.leafSize`, `eval 0 = false`,
and `0 → 1` jump dominance (without any `false`-side soundness bound excluding a trivial variable
disjunction).

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.Polarity`: protocol polarity (`pos` or `neg`) with
  `Polarity.flip`.
* `Cslib.Circuits.Boolean.KtTournament.UnpolNode`, `Cslib.Circuits.Boolean.KtTournament.UnpolDAG`:
  underlying unpolarized topological DAG with injective portal assignment.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol`: consistent `t`-portal polarity-swap
  KW DAG protocol with dual Alice/Bob splits, compatible both-polarity constant rules, and
  disjoint positive/negative rectangles; lowers to canonical `Cslib.Communication.DagProtocol`
  (`toDagProtocol`) and mirrors `onAlice` in `Cslib.Circuits.Formula.kwProtocol` on trees.
* `Cslib.Circuits.Boolean.KtTournament.circuitToKw`: forward compiler from `NotCircuit` to
  `ConsistentKwProtocol`.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit`: converse unpolarized-DAG synthesizer from
  `ConsistentKwProtocol` to `NotCircuit`.
* `Cslib.Circuits.Boolean.KtTournament.pruneConst`: prunes every constant-compatible node to
  `.const`.
* `Cslib.Circuits.Boolean.KtTournament.KwWalk`: valid root-to-leaf walk recording visited swap
  portals.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol.toDagProtocol`: lowering to canonical
  `Cslib.Communication.DagProtocol (BitString n) (BitString n) (Fin n) (2 * size)`.
* `Cslib.Circuits.Boolean.KtTournament.stripToMon`,
  `Cslib.Circuits.Boolean.KtTournament.collectNotRegions`,
  `Cslib.Circuits.Boolean.KtTournament.formulaHPlus`: monotone jump majorizer `H⁺_{y₀}` mapping
  canonical `Cslib.Circuits.Formula Boolean.signature n` to `Formula Monotone.signature n`.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_computes`: synthesized circuit computes `f`
  identically.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_notCount_le`: synthesized circuit uses at most
  `t` negation gates.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_monCount_eq`: synthesized circuit has exact
  monotone gate count `P.dag.monCount`.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_circuitToKw_gates`: one-way gate-level
  round-trip from `NotCircuit` through `circuitToKw` and back via `kwToCircuit` (not a bijection
  on `ConsistentKwProtocol`, since `circuitToKw (kwToCircuit P)` need not preserve `P`'s
  rectangles).
* `Cslib.Circuits.Boolean.KtTournament.exists_kwWalk`: every `(x, y) ∈ f⁻¹(true) × f⁻¹(false)`
  admits a valid root-to-leaf walk.
* `Cslib.Circuits.Boolean.KtTournament.kwWalk_odd_of_le`: every inversion pair `x ≤ y` traverses
  an odd number of swap portals (`≥ 1`).
* `Cslib.Circuits.Boolean.KtTournament.kwWalk_zero_of_nu_eq`: every same-`ν` pair in
  `circuitToKw C` takes `0` swaps and terminates at a positive leaf.
* `Cslib.Circuits.Boolean.KtTournament.kwWalk_portals_chain`: visited portals in `circuitToKw C`
  strictly decrease along edges of `C.directNotDAG`.
* `Cslib.Circuits.Boolean.KtTournament.pruneConst_directNotDAG_eq_completeDAG`: every consistent
  `t`-portal protocol (`t ≥ 2`) for `f` with decrease `≥ 3 * 2 ^ (t - 2)` forces `K_t` on
  `pruneConst P`.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol.toDagProtocol_solves`: every
  `ConsistentKwProtocol` lowers to a canonical `DagProtocol` solving `DiffersAt`.
* `Cslib.Circuits.Boolean.KtTournament.leafCount_formulaHPlus_le`: leaf-size inequality
  `(formulaHPlus F y₀).leafSize ≤ F.leafSize` on canonical `Formula Boolean.signature n`.
* `Cslib.Circuits.Boolean.KtTournament.eval_formulaHPlus_dominates`: `H⁺_{y₀}` outputs `true` on
  every `0 → 1` jump `F(y₀) = false → F(y₀ ∨ z) = true` (together with `eval_formulaHPlus_zero`
  and `leafCount_formulaHPlus_le`, these properties are also satisfied by a trivial disjunction of
  all variables occurring in `F`; no `false`-side soundness bound is proved here).

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* P. Pudlák, *On extracting computations from propositional proofs (a survey)* (2010)
* D. Sokolov, *Dag-like communication and its applications* (2017)
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

open Finset

/-! ### Polarities and underlying unpolarized DAGs -/

/-- Polarity of a node copy `(u, σ)` in a polarity-swap KW DAG protocol. -/
inductive Polarity where
  /-- Positive polarity (`+`): separates `u(x) = true` from `u(y) = false`. -/
  | pos
  /-- Negative polarity (`-`): separates `u(x) = false` from `u(y) = true`. -/
  | neg
  deriving DecidableEq

/-- Invert polarity. -/
@[expose] def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

@[simp]
theorem Polarity.flip_flip (σ : Polarity) : σ.flip.flip = σ := by
  cases σ <;> rfl

/-- Node kind at topological index `k` of an underlying unpolarized DAG `U`. -/
inductive UnpolNode (n t k : ℕ) where
  /-- Primary input leaf reading coordinate `i`. -/
  | leaf (i : Fin n)
  /-- Constant / empty-rectangle node with fixed Boolean value `c`. -/
  | const (c : Bool)
  /-- Dual monotone split: Alice-split at `pos`, Bob-split at `neg` (corresponds to `∨`). -/
  | orSplit (c₁ c₂ : Fin k)
  /-- Dual monotone split: Bob-split at `pos`, Alice-split at `neg` (corresponds to `∧`). -/
  | andSplit (c₁ c₂ : Fin k)
  /-- Polarity-swap portal `p` forwarding `(u, σ)` to `(h, σ.flip)`. -/
  | swap (p : Fin t) (h : Fin k)
  deriving DecidableEq

/-- Underlying finite rooted unpolarized topological DAG `U` with injective portal indices. -/
structure UnpolDAG (n t size : ℕ) where
  /-- Node specification at each topological index `k : Fin size`. -/
  nodes : (k : Fin size) → UnpolNode n t k.val
  /-- Root node index of `U`. -/
  root : Fin size
  /-- Each portal index `p : Fin t` labels at most one underlying swap node. -/
  portal_inj : ∀ (u₁ u₂ : Fin size) (p : Fin t) (h₁ : Fin u₁.val) (h₂ : Fin u₂.val),
    nodes u₁ = .swap p h₁ → nodes u₂ = .swap p h₂ → u₁ = u₂

/-- Trivial 1-node constant unpolarized DAG witnessing inhabitation. -/
@[expose] def trivialUnpolDAG (n t : ℕ) : UnpolDAG n t 1 where
  nodes _ := .const false
  root := ⟨0, Nat.zero_lt_one⟩
  portal_inj _ _ _ _ _ h := by cases h

instance (n t : ℕ) : Inhabited (UnpolDAG n t 1) := ⟨trivialUnpolDAG n t⟩

/-- Number of binary monotone split nodes (`orSplit` or `andSplit`) in `U`. -/
@[expose] def UnpolDAG.monCount {n t size : ℕ} (U : UnpolDAG n t size) : ℕ :=
  ((List.finRange size).filter fun u =>
    match U.nodes u with
    | .orSplit _ _ | .andSplit _ _ => true
    | _ => false).length

/-- Number of swap portal nodes in `U`. -/
@[expose] def UnpolDAG.swapCount {n t size : ℕ} (U : UnpolDAG n t size) : ℕ :=
  ((List.finRange size).filter fun u =>
    match U.nodes u with
    | .swap _ _ => true
    | _ => false).length

/-! ### Consistent `t`-portal polarity-swap KW DAG protocols -/

/-- **Consistent `t`-portal polarity-swap Karchmer–Wigderson DAG protocol** for `f` over an
underlying unpolarized topological DAG `dag`.

Compared with canonical `Cslib.Communication.DagProtocol` (Krajíček's general dag-like protocol
with arbitrary tree-protocol steps and no polarity pairing [Krajicek1997]), a
`ConsistentKwProtocol` pairs each topological vertex `u` into dual positive/negative copies
`(u, pos)` and `(u, neg)` with disjoint Alice/Bob rectangles (`disjoint_A`, `disjoint_B`), 1-bit
dual splits (`orSplit`, `andSplit`), and injective polarity-swap portals `swap p h`. Every
`ConsistentKwProtocol` lowers directly to a canonical `Cslib.Communication.DagProtocol` solving
`Cslib.Communication.DiffersAt` on `{x | f x = true} × {y | f y = false}` with `2 * size` inner
nodes (`ConsistentKwProtocol.toDagProtocol`, `toDagProtocol_solves`). In the tree-structured
(fan-out-1) case, the polarity flag `Polarity.pos` / `Polarity.neg` mirrors the `onAlice : Bool`
flag in `Cslib.Circuits.Formula.kwProtocol`. -/
structure ConsistentKwProtocol (n t size : ℕ) (f : (Fin n → Bool) → Bool) where
  /-- Underlying unpolarized topological DAG `U`. -/
  dag : UnpolDAG n t size
  /-- Alice side `A^σ_u ⊆ f⁻¹(true)` of the combinatorial rectangle at `(u, σ)`. -/
  rectA : Fin size → Polarity → (Fin n → Bool) → Prop
  /-- Bob side `B^σ_u ⊆ f⁻¹(false)` of the combinatorial rectangle at `(u, σ)`. -/
  rectB : Fin size → Polarity → (Fin n → Bool) → Prop
  /-- `A^σ_u ⊆ f⁻¹(true)`. -/
  rectA_sub : ∀ u σ x, rectA u σ x → f x = true
  /-- `B^σ_u ⊆ f⁻¹(false)`. -/
  rectB_sub : ∀ u σ y, rectB u σ y → f y = false
  /-- Root positive rectangle covers all `x ∈ f⁻¹(true)`. -/
  root_cover_A : ∀ x, f x = true → rectA dag.root .pos x
  /-- Root positive rectangle covers all `y ∈ f⁻¹(false)`. -/
  root_cover_B : ∀ y, f y = false → rectB dag.root .pos y
  /-- Pairwise Alice-side disjointness `A⁺_u ∩ A⁻_u = ∅`. -/
  disjoint_A : ∀ u x, ¬(rectA u .pos x ∧ rectA u .neg x)
  /-- Pairwise Bob-side disjointness `B⁺_u ∩ B⁻_u = ∅`. -/
  disjoint_B : ∀ u y, ¬(rectB u .pos y ∧ rectB u .neg y)
  /-- Leaf validity at both polarities. -/
  leaf_valid : ∀ (u : Fin size) (i : Fin n), dag.nodes u = .leaf i →
    (∀ x, rectA u .pos x → x i = true) ∧
    (∀ y, rectB u .pos y → y i = false) ∧
    (∀ x, rectA u .neg x → x i = false) ∧
    (∀ y, rectB u .neg y → y i = true)
  /-- Both-polarity constant/empty compatibility (`c = false` empties `A⁺, B⁻`; `c = true` empties
  `B⁺, A⁻`). -/
  const_valid : ∀ (u : Fin size) (c : Bool), dag.nodes u = .const c →
    match c with
    | false => (∀ x, ¬rectA u .pos x) ∧ (∀ y, ¬rectB u .neg y)
    | true => (∀ y, ¬rectB u .pos y) ∧ (∀ x, ¬rectA u .neg x)
  /-- Dual `orSplit` rule: Alice-split at `pos`, Bob-split at `neg`. -/
  orSplit_valid : ∀ (u : Fin size) (c₁ c₂ : Fin u.val), dag.nodes u = .orSplit c₁ c₂ →
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    let u₂ : Fin size := ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩
    (∀ x, rectA u .pos x → rectA u₁ .pos x ∨ rectA u₂ .pos x) ∧
    (∀ y, rectB u .pos y → rectB u₁ .pos y ∧ rectB u₂ .pos y) ∧
    (∀ x, rectA u .neg x → rectA u₁ .neg x ∧ rectA u₂ .neg x) ∧
    (∀ y, rectB u .neg y → rectB u₁ .neg y ∨ rectB u₂ .neg y)
  /-- Dual `andSplit` rule: Bob-split at `pos`, Alice-split at `neg`. -/
  andSplit_valid : ∀ (u : Fin size) (c₁ c₂ : Fin u.val), dag.nodes u = .andSplit c₁ c₂ →
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    let u₂ : Fin size := ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩
    (∀ x, rectA u .pos x → rectA u₁ .pos x ∧ rectA u₂ .pos x) ∧
    (∀ y, rectB u .pos y → rectB u₁ .pos y ∨ rectB u₂ .pos y) ∧
    (∀ x, rectA u .neg x → rectA u₁ .neg x ∨ rectA u₂ .neg x) ∧
    (∀ y, rectB u .neg y → rectB u₁ .neg y ∧ rectB u₂ .neg y)
  /-- Swap portal rule: `R_{(u, σ)} = R_{(h, σ.flip)}`. -/
  swap_valid : ∀ (u : Fin size) (p : Fin t) (h : Fin u.val), dag.nodes u = .swap p h →
    let uh : Fin size := ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩
    ∀ σ, (∀ x, rectA u σ x ↔ rectA uh σ.flip x) ∧ (∀ y, rectB u σ y ↔ rectB uh σ.flip y)

/-! ### Forward compiler `circuitToKw` -/

/-- Find the portal index `p : Fin C.notCount` of wire `w` when `w` is a negation gate. -/
@[expose] def NotCircuit.findNotPos {n size : ℕ} (C : NotCircuit n size) (w : Fin size) :
    Option (Fin C.notCount) :=
  (List.finRange C.notCount).find? (fun p => decide (C.notGate p = w))

theorem NotCircuit.findNotPos_eq_some_iff {n size : ℕ} (C : NotCircuit n size)
    {w : Fin size} {p : Fin C.notCount} :
    C.findNotPos w = some p ↔ C.notGate p = w := by
  unfold findNotPos
  constructor
  · intro h
    have hp : decide (C.notGate p = w) = true :=
      List.find?_some (p := fun q => decide (C.notGate q = w)) h
    exact of_decide_eq_true hp
  · intro h
    cases hfind : (List.finRange C.notCount).find? (fun q => decide (C.notGate q = w)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind p (List.mem_finRange p)
      simp only [h, decide_true, not_true_eq_false] at hnone
    | some q =>
      have hqd : decide (C.notGate q = w) = true :=
        List.find?_some (p := fun q => decide (C.notGate q = w)) hfind
      have hq : C.notGate q = w := of_decide_eq_true hqd
      have heq : q = p := C.notGate_inj (hq.trans h.symm)
      rw [heq]

theorem NotCircuit.evalWire_eq_gate {n size : ℕ} (C : NotCircuit n size)
    (x : Fin n → Bool) (w : Fin size) :
    C.evalWire x w =
      match C.gates w with
      | .input i => x i
      | .const b => b
      | .and a b => C.evalWire x ⟨a.val, Nat.lt_trans a.isLt w.isLt⟩ &&
          C.evalWire x ⟨b.val, Nat.lt_trans b.isLt w.isLt⟩
      | .or a b => C.evalWire x ⟨a.val, Nat.lt_trans a.isLt w.isLt⟩ ||
          C.evalWire x ⟨b.val, Nat.lt_trans b.isLt w.isLt⟩
      | .not a => !C.evalWire x ⟨a.val, Nat.lt_trans a.isLt w.isLt⟩ :=
  C.evalWire_eq_match x w

/-- Convert gate `g` at index `k` to an unpolarized node using optional portal `op`. -/
def gateToUnpolNode {n t k : ℕ} (op : Option (Fin t)) : Gate n k → UnpolNode n t k
  | .input i => .leaf i
  | .const b => .const b
  | .and a b => .andSplit a b
  | .or a b => .orSplit a b
  | .not a =>
    match op with
    | some p => .swap p a
    | none => .const false

private theorem NotCircuit.findNotPos_isSome_of_not {n size : ℕ} (C : NotCircuit n size)
    {u : Fin size} {a : Fin u.val} (hg : C.gates u = .not a) :
    ∃ p : Fin C.notCount, C.findNotPos u = some p := by
  have his : C.isNotGate u = true := by simp only [NotCircuit.isNotGate, hg]
  obtain ⟨p, hp⟩ := C.exists_notGate_of_isNotGate his
  exact ⟨p, C.findNotPos_eq_some_iff.mpr hp⟩

/-- Underlying unpolarized DAG of a `NotCircuit`. -/
def NotCircuit.toUnpolDAG {n size : ℕ} (C : NotCircuit n size) (out : Fin size) :
    UnpolDAG n C.notCount size where
  nodes k := gateToUnpolNode (C.findNotPos k) (C.gates k)
  root := out
  portal_inj u₁ u₂ p h₁ h₂ hn₁ hn₂ := by
    cases hg₁ : C.gates u₁ with
    | input _ | const _ | and _ _ | or _ _ =>
      simp only [gateToUnpolNode, hg₁] at hn₁; cases hn₁
    | not a₁ =>
      cases hg₂ : C.gates u₂ with
      | input _ | const _ | and _ _ | or _ _ =>
        simp only [gateToUnpolNode, hg₂] at hn₂; cases hn₂
      | not a₂ =>
        obtain ⟨p₁, hf₁⟩ := C.findNotPos_isSome_of_not hg₁
        obtain ⟨p₂, hf₂⟩ := C.findNotPos_isSome_of_not hg₂
        simp only [gateToUnpolNode, hg₁, hf₁] at hn₁
        simp only [gateToUnpolNode, hg₂, hf₂] at hn₂
        cases hn₁; cases hn₂
        rw [← C.findNotPos_eq_some_iff.mp hf₁, ← C.findNotPos_eq_some_iff.mp hf₂]

private theorem toUnpolDAG_leaf_inv {n size : ℕ} (C : NotCircuit n size) (out u : Fin size)
    (i : Fin n) (hu : (C.toUnpolDAG out).nodes u = .leaf i) : C.gates u = .input i := by
  simp only [NotCircuit.toUnpolDAG] at hu
  cases hg : C.gates u <;> simp only [gateToUnpolNode, hg] at hu
  · cases hu; rfl
  · cases hu
  · cases hu
  · cases hu
  · cases hf : C.findNotPos u <;> rw [hf] at hu <;> cases hu

private theorem toUnpolDAG_const_inv {n size : ℕ} (C : NotCircuit n size) (out u : Fin size)
    (c : Bool) (hu : (C.toUnpolDAG out).nodes u = .const c) : C.gates u = .const c := by
  simp only [NotCircuit.toUnpolDAG] at hu
  cases hg : C.gates u <;> simp only [gateToUnpolNode, hg] at hu
  · cases hu
  · cases hu; rfl
  · cases hu
  · cases hu
  · obtain ⟨p, hp⟩ := C.findNotPos_isSome_of_not hg
    rw [hp] at hu; cases hu

private theorem toUnpolDAG_or_inv {n size : ℕ} (C : NotCircuit n size) (out u : Fin size)
    (c₁ c₂ : Fin u.val) (hu : (C.toUnpolDAG out).nodes u = .orSplit c₁ c₂) :
    C.gates u = .or c₁ c₂ := by
  simp only [NotCircuit.toUnpolDAG] at hu
  cases hg : C.gates u <;> simp only [gateToUnpolNode, hg] at hu
  · cases hu
  · cases hu
  · cases hu
  · cases hu; rfl
  · cases hf : C.findNotPos u <;> rw [hf] at hu <;> cases hu

private theorem toUnpolDAG_and_inv {n size : ℕ} (C : NotCircuit n size) (out u : Fin size)
    (c₁ c₂ : Fin u.val) (hu : (C.toUnpolDAG out).nodes u = .andSplit c₁ c₂) :
    C.gates u = .and c₁ c₂ := by
  simp only [NotCircuit.toUnpolDAG] at hu
  cases hg : C.gates u <;> simp only [gateToUnpolNode, hg] at hu
  · cases hu
  · cases hu
  · cases hu; rfl
  · cases hu
  · cases hf : C.findNotPos u <;> rw [hf] at hu <;> cases hu

private theorem toUnpolDAG_swap_inv {n size : ℕ} (C : NotCircuit n size) (out u : Fin size)
    (p : Fin C.notCount) (h : Fin u.val) (hu : (C.toUnpolDAG out).nodes u = .swap p h) :
    C.gates u = .not h ∧ C.notGate p = u := by
  simp only [NotCircuit.toUnpolDAG] at hu
  cases hg : C.gates u <;> simp only [gateToUnpolNode, hg] at hu
  · cases hu
  · cases hu
  · cases hu
  · cases hu
  · obtain ⟨p', hp'⟩ := C.findNotPos_isSome_of_not hg
    rw [hp'] at hu; cases hu
    exact ⟨rfl, C.findNotPos_eq_some_iff.mp hp'⟩

/-- **Forward KW compiler.** Compiles any single-output circuit `C` computing `f` into a
consistent `C.notCount`-portal polarity-swap KW DAG protocol over `C.toUnpolDAG out`. -/
def circuitToKw {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x) :
    ConsistentKwProtocol n C.notCount size f where
  dag := C.toUnpolDAG out
  rectA u σ x := f x = true ∧ C.evalWire x u = match σ with | .pos => true | .neg => false
  rectB u σ y := f y = false ∧ C.evalWire y u = match σ with | .pos => false | .neg => true
  rectA_sub _ _ _ h := h.1
  rectB_sub _ _ _ h := h.1
  root_cover_A x hx := ⟨hx, by rw [NotCircuit.toUnpolDAG, hcomp, hx]⟩
  root_cover_B y hy := ⟨hy, by rw [NotCircuit.toUnpolDAG, hcomp, hy]⟩
  disjoint_A _ _ h := by
    have h1 := h.1.2
    have h2 := h.2.2
    rw [h1] at h2
    cases h2
  disjoint_B _ _ h := by
    have h1 := h.1.2
    have h2 := h.2.2
    rw [h1] at h2
    cases h2
  leaf_valid u i hu := by
    have hg := toUnpolDAG_leaf_inv C out u i hu
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
    · have he := C.evalWire_eq_gate x u; simp only [hg] at he; rw [← he]; exact hx.2
    · have he := C.evalWire_eq_gate y u; simp only [hg] at he; rw [← he]; exact hy.2
    · have he := C.evalWire_eq_gate x u; simp only [hg] at he; rw [← he]; exact hx.2
    · have he := C.evalWire_eq_gate y u; simp only [hg] at he; rw [← he]; exact hy.2
  const_valid u c hu := by
    have hg := toUnpolDAG_const_inv C out u c hu
    cases c
    · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have he := C.evalWire_eq_gate x u; simp only [hg] at he; rw [he] at hx; cases hx.2
      · have he := C.evalWire_eq_gate y u; simp only [hg] at he; rw [he] at hy; cases hy.2
    · refine ⟨fun y hy => ?_, fun x hx => ?_⟩
      · have he := C.evalWire_eq_gate y u; simp only [hg] at he; rw [he] at hy; cases hy.2
      · have he := C.evalWire_eq_gate x u; simp only [hg] at he; rw [he] at hx; cases hx.2
  orSplit_valid u c₁ c₂ hu := by
    have hg := toUnpolDAG_or_inv C out u c₁ c₂ hu
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
    · have he := C.evalWire_eq_gate x u; simp only [hg] at he; rw [he] at hx
      rcases Bool.or_eq_true_iff.mp hx.2 with h1 | h2
      · exact Or.inl ⟨hx.1, h1⟩
      · exact Or.inr ⟨hx.1, h2⟩
    · have he := C.evalWire_eq_gate y u; simp only [hg] at he; rw [he] at hy
      rcases Bool.or_eq_false_iff.mp hy.2 with ⟨h1, h2⟩
      exact ⟨⟨hy.1, h1⟩, ⟨hy.1, h2⟩⟩
    · have he := C.evalWire_eq_gate x u; simp only [hg] at he; rw [he] at hx
      rcases Bool.or_eq_false_iff.mp hx.2 with ⟨h1, h2⟩
      exact ⟨⟨hx.1, h1⟩, ⟨hx.1, h2⟩⟩
    · have he := C.evalWire_eq_gate y u; simp only [hg] at he; rw [he] at hy
      rcases Bool.or_eq_true_iff.mp hy.2 with h1 | h2
      · exact Or.inl ⟨hy.1, h1⟩
      · exact Or.inr ⟨hy.1, h2⟩
  andSplit_valid u c₁ c₂ hu := by
    have hg := toUnpolDAG_and_inv C out u c₁ c₂ hu
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
    · have he := C.evalWire_eq_gate x u; simp only [hg] at he; rw [he] at hx
      rcases Bool.and_eq_true_iff.mp hx.2 with ⟨h1, h2⟩
      exact ⟨⟨hx.1, h1⟩, ⟨hx.1, h2⟩⟩
    · have he := C.evalWire_eq_gate y u; simp only [hg] at he; rw [he] at hy
      rcases Bool.and_eq_false_iff.mp hy.2 with h1 | h2
      · exact Or.inl ⟨hy.1, h1⟩
      · exact Or.inr ⟨hy.1, h2⟩
    · have he := C.evalWire_eq_gate x u; simp only [hg] at he; rw [he] at hx
      rcases Bool.and_eq_false_iff.mp hx.2 with h1 | h2
      · exact Or.inl ⟨hx.1, h1⟩
      · exact Or.inr ⟨hx.1, h2⟩
    · have he := C.evalWire_eq_gate y u; simp only [hg] at he; rw [he] at hy
      rcases Bool.and_eq_true_iff.mp hy.2 with ⟨h1, h2⟩
      exact ⟨⟨hy.1, h1⟩, ⟨hy.1, h2⟩⟩
  swap_valid u p h hu σ := by
    have hg := (toUnpolDAG_swap_inv C out u p h hu).1
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have he := C.evalWire_eq_gate x u; simp only [hg] at he
      cases σ <;> simp only [Polarity.flip, he, Bool.not_eq_true', Bool.not_eq_false']
    · have he := C.evalWire_eq_gate y u; simp only [hg] at he
      cases σ <;> simp only [Polarity.flip, he, Bool.not_eq_true', Bool.not_eq_false']

theorem circuitToKw_monCount_eq {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x) :
    (circuitToKw C out f hcomp).dag.monCount = C.monCount := by
  unfold UnpolDAG.monCount NotCircuit.monCount
  congr 1
  refine List.filter_congr fun u _ => ?_
  simp only [circuitToKw, NotCircuit.toUnpolDAG, NotCircuit.isMonGate]
  cases C.gates u <;> simp only [gateToUnpolNode]
  cases C.findNotPos u <;> rfl

/-! ### Converse synthesizer `kwToCircuit` -/

/-- **Converse KW synthesizer.** Builds one wire per unpolarized node `u` of `P.dag`. -/
@[expose] def kwToCircuit {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) : NotCircuit n size where
  gates k :=
    match P.dag.nodes k with
    | .leaf i => .input i
    | .const c => .const c
    | .orSplit c₁ c₂ => .or c₁ c₂
    | .andSplit c₁ c₂ => .and c₁ c₂
    | .swap _ h => .not h
  outputs := [P.dag.root]

theorem kwToCircuit_monCount_eq {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) :
    (kwToCircuit P).monCount = P.dag.monCount := by
  unfold NotCircuit.monCount UnpolDAG.monCount
  congr 1
  refine List.filter_congr fun u _ => ?_
  simp only [kwToCircuit, NotCircuit.isMonGate]
  cases P.dag.nodes u <;> rfl

private theorem kwToCircuit_gates {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (k : Fin size) :
    (kwToCircuit P).gates k =
      match P.dag.nodes k with
      | .leaf i => .input i
      | .const c => .const c
      | .orSplit c₁ c₂ => .or c₁ c₂
      | .andSplit c₁ c₂ => .and c₁ c₂
      | .swap _ h => .not h := rfl

private def isSwapNode {n t k : ℕ} : UnpolNode n t k → Prop
  | .swap _ _ => True
  | _ => False

private def swapPortal {n t k : ℕ} : (nd : UnpolNode n t k) → isSwapNode nd → Fin t
  | .swap q _, _ => q

private theorem swapPortal_eq {n t k : ℕ} {nd : UnpolNode n t k} {q : Fin t} {h : Fin k}
    (heq : nd = .swap q h) (hs : isSwapNode nd) : swapPortal nd hs = q := by
  subst heq; rfl

theorem kwToCircuit_notCount_le {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) :
    (kwToCircuit P).notCount ≤ t := by
  classical
  have hisSwap : ∀ p : Fin (kwToCircuit P).notCount,
      isSwapNode (P.dag.nodes ((kwToCircuit P).notGate p)) := by
    intro p
    have hi := (kwToCircuit P).isNotGate_notGate p
    cases hn : P.dag.nodes ((kwToCircuit P).notGate p) with
    | swap _ _ => trivial
    | leaf _ | const _ | orSplit _ _ | andSplit _ _ =>
      simp only [NotCircuit.isNotGate, kwToCircuit_gates, hn, Bool.false_eq_true] at hi
  let portalOf : Fin (kwToCircuit P).notCount → Fin t := fun p =>
    swapPortal (P.dag.nodes ((kwToCircuit P).notGate p)) (hisSwap p)
  have hinj : Function.Injective portalOf := by
    intro p₁ p₂ heq
    apply (kwToCircuit P).notGate_inj
    have hi₁ := (kwToCircuit P).isNotGate_notGate p₁
    have hi₂ := (kwToCircuit P).isNotGate_notGate p₂
    cases hn₁ : P.dag.nodes ((kwToCircuit P).notGate p₁) with
    | leaf _ | const _ | orSplit _ _ | andSplit _ _ =>
      simp only [NotCircuit.isNotGate, kwToCircuit_gates, hn₁, Bool.false_eq_true] at hi₁
    | swap q₁ h₁ =>
      cases hn₂ : P.dag.nodes ((kwToCircuit P).notGate p₂) with
      | leaf _ | const _ | orSplit _ _ | andSplit _ _ =>
        simp only [NotCircuit.isNotGate, kwToCircuit_gates, hn₂, Bool.false_eq_true] at hi₂
      | swap q₂ h₂ =>
        have hq : q₁ = q₂ := by
          have hp₁ : portalOf p₁ = q₁ := swapPortal_eq hn₁ (hisSwap p₁)
          have hp₂ : portalOf p₂ = q₂ := swapPortal_eq hn₂ (hisSwap p₂)
          rw [← hp₁, ← hp₂, heq]
        subst hq
        exact P.dag.portal_inj _ _ q₁ h₁ h₂ hn₁ hn₂
  calc (kwToCircuit P).notCount
      = Fintype.card (Fin (kwToCircuit P).notCount) := (Fintype.card_fin _).symm
    _ ≤ Fintype.card (Fin t) := Fintype.card_le_of_injective portalOf hinj
    _ = t := Fintype.card_fin t

/-- Simultaneous both-polarity soundness invariant of `kwToCircuit`. -/
theorem kwToCircuit_evalWire_sound {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) :
    (∀ x, P.rectA u .pos x → (kwToCircuit P).evalWire x u = true) ∧
    (∀ y, P.rectB u .pos y → (kwToCircuit P).evalWire y u = false) ∧
    (∀ x, P.rectA u .neg x → (kwToCircuit P).evalWire x u = false) ∧
    (∀ y, P.rectB u .neg y → (kwToCircuit P).evalWire y u = true) := by
  induction hk : u.val using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    subst hk
    cases hn : P.dag.nodes u with
    | leaf i =>
      rcases P.leaf_valid u i hn with ⟨h1, h2, h3, h4⟩
      refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]; exact h1 x hx
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]; exact h2 y hy
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]; exact h3 x hx
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]; exact h4 y hy
    | const c =>
      have hc := P.const_valid u c hn
      cases c
      · rcases hc with ⟨ha, hb⟩
        refine ⟨fun x hx => absurd hx (ha x), fun _ _ => ?_, fun _ _ => ?_,
          fun y hy => absurd hy (hb y)⟩ <;>
          (rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn])
      · rcases hc with ⟨hb, ha⟩
        refine ⟨fun _ _ => ?_, fun y hy => absurd hy (hb y), fun x hx => absurd hx (ha x),
          fun _ _ => ?_⟩ <;>
          (rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn])
    | orSplit c₁ c₂ =>
      rcases P.orSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
      have ih₁ := ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ rfl
      have ih₂ := ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ rfl
      refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rcases h1 x hx with h | h
        · rw [ih₁.1 x h, Bool.true_or]
        · rw [ih₂.1 x h, Bool.or_true]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rcases h2 y hy with ⟨ha, hb⟩; rw [ih₁.2.1 y ha, ih₂.2.1 y hb, Bool.false_or]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rcases h3 x hx with ⟨ha, hb⟩; rw [ih₁.2.2.1 x ha, ih₂.2.2.1 x hb, Bool.false_or]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rcases h4 y hy with h | h
        · rw [ih₁.2.2.2 y h, Bool.true_or]
        · rw [ih₂.2.2.2 y h, Bool.or_true]
    | andSplit c₁ c₂ =>
      rcases P.andSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
      have ih₁ := ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ rfl
      have ih₂ := ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ rfl
      refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rcases h1 x hx with ⟨ha, hb⟩; rw [ih₁.1 x ha, ih₂.1 x hb, Bool.true_and]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rcases h2 y hy with h | h
        · rw [ih₁.2.1 y h, Bool.false_and]
        · rw [ih₂.2.1 y h, Bool.and_false]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rcases h3 x hx with h | h
        · rw [ih₁.2.2.1 x h, Bool.false_and]
        · rw [ih₂.2.2.1 x h, Bool.and_false]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rcases h4 y hy with ⟨ha, hb⟩; rw [ih₁.2.2.2 y ha, ih₂.2.2.2 y hb, Bool.true_and]
    | swap p h =>
      have hsp := P.swap_valid u p h hn
      have ihh := ih h.val h.isLt ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ rfl
      refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rw [ihh.2.2.1 x ((hsp .pos).1 x |>.mp hx), Bool.not_false]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rw [ihh.2.2.2 y ((hsp .pos).2 y |>.mp hy), Bool.not_true]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rw [ihh.1 x ((hsp .neg).1 x |>.mp hx), Bool.not_true]
      · rw [NotCircuit.evalWire_eq_gate, kwToCircuit_gates, hn]
        dsimp only
        rw [ihh.2.1 y ((hsp .neg).2 y |>.mp hy), Bool.not_false]

/-- The synthesized circuit `kwToCircuit P` computes `f` on every input `x`. -/
theorem kwToCircuit_computes {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (x : Fin n → Bool) :
    (kwToCircuit P).evalWire x P.dag.root = f x := by
  have hs := kwToCircuit_evalWire_sound P P.dag.root
  cases hfx : f x with
  | true => exact hs.1 x (P.root_cover_A x hfx)
  | false => exact hs.2.1 x (P.root_cover_B x hfx)

/-- One-way gate-level round-trip: synthesizing from `circuitToKw C out f hcomp` recovers
`C.gates`. This is one-way only (not a bijection on `ConsistentKwProtocol`, as
`circuitToKw (kwToCircuit P)` need not recover `P`'s rectangle families `rectA`/`rectB`, and no
`DagProtocol → NotCircuit` converse is proved). -/
theorem kwToCircuit_circuitToKw_gates {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x) (k : Fin size) :
    (kwToCircuit (circuitToKw C out f hcomp)).gates k = C.gates k := by
  simp only [kwToCircuit, circuitToKw, NotCircuit.toUnpolDAG]
  cases hg : C.gates k <;> simp only [gateToUnpolNode]
  obtain ⟨p, hp⟩ := C.findNotPos_isSome_of_not hg
  rw [hp]

/-! ### Constant-compatible pruning and `K_t` live portal-tournament theorem -/

/-- Whether node `u` is compatible with `.const false` (`A⁺_u = ∅ ∧ B⁻_u = ∅`). -/
def isFalseCompat {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) : Prop :=
  (∀ x, ¬P.rectA u .pos x) ∧ (∀ y, ¬P.rectB u .neg y)

/-- Whether node `u` is compatible with `.const true` (`B⁺_u = ∅ ∧ A⁻_u = ∅`). -/
def isTrueCompat {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) : Prop :=
  (∀ y, ¬P.rectB u .pos y) ∧ (∀ x, ¬P.rectA u .neg x)

/-- Prune every constant-compatible unpolarized node to `.const false` or `.const true`,
preserving consistency, rectangle invariants, and portal injectivity. -/
noncomputable def pruneConst {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) : ConsistentKwProtocol n t size f where
  dag :=
    { nodes := fun k =>
        letI := Classical.dec (isFalseCompat P k)
        letI := Classical.dec (isTrueCompat P k)
        if isFalseCompat P k then .const false
        else if isTrueCompat P k then .const true
        else P.dag.nodes k
      root := P.dag.root
      portal_inj := fun u₁ u₂ p h₁ h₂ hn₁ hn₂ => by
        by_cases hf₁ : isFalseCompat P u₁
        · simp only [hf₁, ↓reduceIte] at hn₁; cases hn₁
        · by_cases ht₁ : isTrueCompat P u₁
          · simp only [hf₁, ht₁, ↓reduceIte] at hn₁; cases hn₁
          · simp only [hf₁, ht₁, ↓reduceIte] at hn₁
            by_cases hf₂ : isFalseCompat P u₂
            · simp only [hf₂, ↓reduceIte] at hn₂; cases hn₂
            · by_cases ht₂ : isTrueCompat P u₂
              · simp only [hf₂, ht₂, ↓reduceIte] at hn₂; cases hn₂
              · simp only [hf₂, ht₂, ↓reduceIte] at hn₂
                exact P.dag.portal_inj u₁ u₂ p h₁ h₂ hn₁ hn₂ }
  rectA := P.rectA
  rectB := P.rectB
  rectA_sub := P.rectA_sub
  rectB_sub := P.rectB_sub
  root_cover_A := P.root_cover_A
  root_cover_B := P.root_cover_B
  disjoint_A := P.disjoint_A
  disjoint_B := P.disjoint_B
  leaf_valid u i hu := by
    dsimp only at hu
    by_cases hf : isFalseCompat P u
    · simp only [hf, ↓reduceIte] at hu; cases hu
    · by_cases ht : isTrueCompat P u
      · simp only [hf, ht, ↓reduceIte] at hu; cases hu
      · simp only [hf, ht, ↓reduceIte] at hu
        exact P.leaf_valid u i hu
  const_valid u c hu := by
    dsimp only at hu
    by_cases hf : isFalseCompat P u
    · simp only [hf, ↓reduceIte] at hu; cases hu; exact hf
    · by_cases ht : isTrueCompat P u
      · simp only [hf, ht, ↓reduceIte] at hu; cases hu; exact ht
      · simp only [hf, ht, ↓reduceIte] at hu
        exact P.const_valid u c hu
  orSplit_valid u c₁ c₂ hu := by
    dsimp only at hu
    by_cases hf : isFalseCompat P u
    · simp only [hf, ↓reduceIte] at hu; cases hu
    · by_cases ht : isTrueCompat P u
      · simp only [hf, ht, ↓reduceIte] at hu; cases hu
      · simp only [hf, ht, ↓reduceIte] at hu
        exact P.orSplit_valid u c₁ c₂ hu
  andSplit_valid u c₁ c₂ hu := by
    dsimp only at hu
    by_cases hf : isFalseCompat P u
    · simp only [hf, ↓reduceIte] at hu; cases hu
    · by_cases ht : isTrueCompat P u
      · simp only [hf, ht, ↓reduceIte] at hu; cases hu
      · simp only [hf, ht, ↓reduceIte] at hu
        exact P.andSplit_valid u c₁ c₂ hu
  swap_valid u p h hu := by
    dsimp only at hu
    by_cases hf : isFalseCompat P u
    · simp only [hf, ↓reduceIte] at hu; cases hu
    · by_cases ht : isTrueCompat P u
      · simp only [hf, ht, ↓reduceIte] at hu; cases hu
      · simp only [hf, ht, ↓reduceIte] at hu
        exact P.swap_valid u p h hu

/-- **`K_t` live portal-tournament theorem.** For any `t ≥ 2` and any consistent
`t`-portal KW DAG protocol `P` computing `f` with decrease `≥ 3 * 2 ^ (t - 2)` along a monotone
chain `X`, the pruned synthesized circuit `C := kwToCircuit (pruneConst P)` uses all `t` portals
(`C.notCount = t`) and its direct negation-dependency DAG is `completeDAG t`. -/
theorem pruneConst_directNotDAG_eq_completeDAG {n t size m : ℕ} (ht : 2 ≤ t)
    {f : (Fin n → Bool) → Bool} (P : ConsistentKwProtocol n t size f) (X : MonoChain n m)
    (hdec : 3 * 2 ^ (t - 2) ≤ NotCircuit.decreaseOn f X) :
    let C := kwToCircuit (pruneConst P)
    C.notCount = t ∧ C.directNotDAG = completeDAG C.notCount := by
  intro C
  have hcomp : ∀ x, C.evalWire x (pruneConst P).dag.root = f x :=
    kwToCircuit_computes (pruneConst P)
  have hle_t : C.notCount ≤ t := kwToCircuit_notCount_le (pruneConst P)
  have htr : 3 * 2 ^ (t - 2) + 1 ≤ 1 + C.trChain X := by
    have := NotCircuit.decreaseOn_le_trChain C hcomp X
    omega
  have hcap : 1 + C.trChain X ≤ 2 ^ C.notCount :=
    le_trans (C.one_add_trChain_le_phiCap X) (by
      calc C.directNotDAG.phiCap
          ≤ (completeDAG C.notCount).phiCap :=
            TopoDAG.phiCap_mono fun j i h => decide_eq_true (C.directNotDAG.edge_lt j i h)
        _ = 2 ^ C.notCount := TopoDAG.phiCap_completeDAG C.notCount)
  have hcnt : C.notCount = t := by
    by_contra hne
    have hlt : C.notCount ≤ t - 1 := by omega
    have hpow : 2 ^ C.notCount ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) hlt
    have h2 : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by
      rcases t with _ | _ | s
      · omega
      · omega
      · have hs : s + 1 + 1 - 1 = (s + 1 + 1 - 2) + 1 := by omega
        rw [hs, pow_succ]; ring
    have hpos : 1 ≤ 2 ^ (t - 2) := Nat.one_le_two_pow
    omega
  refine ⟨hcnt, NotCircuit.directNotDAG_eq_completeDAG_of_decrease C (by omega) hcomp X ?_⟩
  rwa [hcnt]

/-! ### Protocol walk semantics and polarity-alternation theorems -/

/-- Valid top-down walk in `P` on `(x, y)` starting at `(u, σ)`, visiting swap portals `ps`, and
terminating at leaf `(i, σ_end)`. -/
inductive KwWalk {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (x y : Fin n → Bool) :
    Fin size → Polarity → List (Fin t) → Fin n → Polarity → Prop where
  | leaf {u : Fin size} {σ : Polarity} {i : Fin n}
      (hnode : P.dag.nodes u = .leaf i)
      (hA : P.rectA u σ x) (hB : P.rectB u σ y) :
      KwWalk P x y u σ [] i σ
  | orLeft {u : Fin size} {σ : Polarity} {c₁ c₂ : Fin u.val} {ps : List (Fin t)}
      {i : Fin n} {σe : Polarity}
      (hnode : P.dag.nodes u = .orSplit c₁ c₂)
      (hA : P.rectA u σ x) (hB : P.rectB u σ y)
      (hnext : KwWalk P x y ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ σ ps i σe) :
      KwWalk P x y u σ ps i σe
  | orRight {u : Fin size} {σ : Polarity} {c₁ c₂ : Fin u.val} {ps : List (Fin t)}
      {i : Fin n} {σe : Polarity}
      (hnode : P.dag.nodes u = .orSplit c₁ c₂)
      (hA : P.rectA u σ x) (hB : P.rectB u σ y)
      (hnext : KwWalk P x y ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ σ ps i σe) :
      KwWalk P x y u σ ps i σe
  | andLeft {u : Fin size} {σ : Polarity} {c₁ c₂ : Fin u.val} {ps : List (Fin t)}
      {i : Fin n} {σe : Polarity}
      (hnode : P.dag.nodes u = .andSplit c₁ c₂)
      (hA : P.rectA u σ x) (hB : P.rectB u σ y)
      (hnext : KwWalk P x y ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ σ ps i σe) :
      KwWalk P x y u σ ps i σe
  | andRight {u : Fin size} {σ : Polarity} {c₁ c₂ : Fin u.val} {ps : List (Fin t)}
      {i : Fin n} {σe : Polarity}
      (hnode : P.dag.nodes u = .andSplit c₁ c₂)
      (hA : P.rectA u σ x) (hB : P.rectB u σ y)
      (hnext : KwWalk P x y ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ σ ps i σe) :
      KwWalk P x y u σ ps i σe
  | swap {u : Fin size} {σ : Polarity} {p : Fin t} {h : Fin u.val} {ps : List (Fin t)}
      {i : Fin n} {σe : Polarity}
      (hnode : P.dag.nodes u = .swap p h)
      (hA : P.rectA u σ x) (hB : P.rectB u σ y)
      (hnext : KwWalk P x y ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ σ.flip ps i σe) :
      KwWalk P x y u σ (p :: ps) i σe

private theorem exists_kwWalk_from {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (x y : Fin n → Bool) (u : Fin size) (σ : Polarity)
    (hA : P.rectA u σ x) (hB : P.rectB u σ y) :
    ∃ ps i σe, KwWalk P x y u σ ps i σe := by
  induction hk : u.val using Nat.strong_induction_on generalizing u σ with
  | _ k ih =>
    subst hk
    cases hn : P.dag.nodes u with
    | leaf i => exact ⟨[], i, σ, KwWalk.leaf hn hA hB⟩
    | const c =>
      have hc := P.const_valid u c hn
      cases c <;> cases σ
      · exact absurd hA (hc.1 x)
      · exact absurd hB (hc.2 y)
      · exact absurd hB (hc.1 y)
      · exact absurd hA (hc.2 x)
    | orSplit c₁ c₂ =>
      rcases P.orSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
      cases σ
      · rcases h1 x hA with ha₁ | ha₂
        · obtain ⟨ps, i, σe, hw⟩ := ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ .pos ha₁
            (h2 y hB).1 rfl
          exact ⟨ps, i, σe, KwWalk.orLeft hn hA hB hw⟩
        · obtain ⟨ps, i, σe, hw⟩ := ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ .pos ha₂
            (h2 y hB).2 rfl
          exact ⟨ps, i, σe, KwWalk.orRight hn hA hB hw⟩
      · rcases h4 y hB with hb₁ | hb₂
        · obtain ⟨ps, i, σe, hw⟩ := ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ .neg
            (h3 x hA).1 hb₁ rfl
          exact ⟨ps, i, σe, KwWalk.orLeft hn hA hB hw⟩
        · obtain ⟨ps, i, σe, hw⟩ := ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ .neg
            (h3 x hA).2 hb₂ rfl
          exact ⟨ps, i, σe, KwWalk.orRight hn hA hB hw⟩
    | andSplit c₁ c₂ =>
      rcases P.andSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
      cases σ
      · rcases h2 y hB with hb₁ | hb₂
        · obtain ⟨ps, i, σe, hw⟩ := ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ .pos
            (h1 x hA).1 hb₁ rfl
          exact ⟨ps, i, σe, KwWalk.andLeft hn hA hB hw⟩
        · obtain ⟨ps, i, σe, hw⟩ := ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ .pos
            (h1 x hA).2 hb₂ rfl
          exact ⟨ps, i, σe, KwWalk.andRight hn hA hB hw⟩
      · rcases h3 x hA with ha₁ | ha₂
        · obtain ⟨ps, i, σe, hw⟩ := ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ .neg ha₁
            (h4 y hB).1 rfl
          exact ⟨ps, i, σe, KwWalk.andLeft hn hA hB hw⟩
        · obtain ⟨ps, i, σe, hw⟩ := ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ .neg ha₂
            (h4 y hB).2 rfl
          exact ⟨ps, i, σe, KwWalk.andRight hn hA hB hw⟩
    | swap p h =>
      have hsp := P.swap_valid u p h hn σ
      obtain ⟨ps, i, σe, hw⟩ := ih h.val h.isLt ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ σ.flip
        ((hsp.1 x).mp hA) ((hsp.2 y).mp hB) rfl
      exact ⟨p :: ps, i, σe, KwWalk.swap hn hA hB hw⟩

/-- Every valid input pair `(x, y) ∈ f⁻¹(true) × f⁻¹(false)` admits a root-to-leaf walk. -/
theorem exists_kwWalk {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) {x y : Fin n → Bool}
    (hx : f x = true) (hy : f y = false) :
    ∃ ps i σe, KwWalk P x y P.dag.root .pos ps i σe :=
  exists_kwWalk_from P x y P.dag.root .pos (P.root_cover_A x hx) (P.root_cover_B y hy)

theorem kwWalk_leaf_valid {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    {P : ConsistentKwProtocol n t size f} {x y : Fin n → Bool} {u : Fin size}
    {σ σe : Polarity} {ps : List (Fin t)} {i : Fin n}
    (hw : KwWalk P x y u σ ps i σe) :
    match σe with
    | .pos => x i = true ∧ y i = false
    | .neg => x i = false ∧ y i = true := by
  have haux : (σe = .pos → x i = true ∧ y i = false) ∧
      (σe = .neg → x i = false ∧ y i = true) := by
    induction hw with
    | leaf hnode hA hB =>
      rcases P.leaf_valid _ _ hnode with ⟨h1, h2, h3, h4⟩
      cases ‹Polarity› with
      | pos => exact ⟨fun _ => ⟨h1 x hA, h2 y hB⟩, fun h => (by cases h)⟩
      | neg => exact ⟨fun h => (by cases h), fun _ => ⟨h3 x hA, h4 y hB⟩⟩
    | orLeft _ _ _ _ ih | orRight _ _ _ _ ih | andLeft _ _ _ _ ih | andRight _ _ _ _ ih
      | swap _ _ _ _ ih => exact ih
  cases σe with
  | pos => exact haux.1 rfl
  | neg => exact haux.2 rfl

theorem kwWalk_parity {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    {P : ConsistentKwProtocol n t size f} {x y : Fin n → Bool} {u : Fin size}
    {σ σe : Polarity} {ps : List (Fin t)} {i : Fin n}
    (hw : KwWalk P x y u σ ps i σe) :
    (σe = σ ↔ Even ps.length) ∧ (σe = σ.flip ↔ Odd ps.length) := by
  induction hw with
  | leaf =>
    refine ⟨⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩, ?_⟩
    cases ‹Polarity› <;> simp only [Polarity.flip, List.length_nil, Nat.not_odd_zero, reduceCtorEq]
  | orLeft _ _ _ _ ih | orRight _ _ _ _ ih | andLeft _ _ _ _ ih | andRight _ _ _ _ ih =>
    exact ih
  | @swap _ σ₀ _ _ ps' _ _ _ _ _ _ ih =>
    simp only [List.length_cons, Nat.even_add_one, Nat.odd_add_one]
    rw [Polarity.flip_flip] at ih
    exact ⟨ih.2.trans Nat.not_even_iff_odd.symm, ih.1.trans Nat.not_odd_iff_even.symm⟩

/-- **Odd inversion swap parity.** Any root-to-leaf walk on an inversion pair `x ≤ y` traverses an
odd number of polarity-swap portals (`≥ 1`). -/
theorem kwWalk_odd_of_le {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    {P : ConsistentKwProtocol n t size f} {x y : Fin n → Bool}
    (hle : ∀ k : Fin n, x k ≤ y k) {ps : List (Fin t)} {i : Fin n} {σe : Polarity}
    (hw : KwWalk P x y P.dag.root .pos ps i σe) : Odd ps.length := by
  have hleaf := kwWalk_leaf_valid hw
  cases σe with
  | pos =>
    have hki := hle i
    rw [hleaf.1, hleaf.2] at hki
    exact absurd (hki rfl) Bool.noConfusion
  | neg => exact (kwWalk_parity hw).2.mp rfl

/-- **Same-`ν` zero-swap termination.** In `circuitToKw C`, whenever `C.nu x = C.nu y`, every walk
takes `0` swaps and terminates at a positive leaf. -/
theorem kwWalk_zero_of_nu_eq {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x)
    {x y : Fin n → Bool} (hnu : C.nu x = C.nu y)
    {u : Fin size} {σ σe : Polarity} {ps : List (Fin C.notCount)} {i : Fin n}
    (hw : KwWalk (circuitToKw C out f hcomp) x y u σ ps i σe) :
    ps = [] ∧ σe = σ := by
  induction hw with
  | leaf => exact ⟨rfl, rfl⟩
  | orLeft _ _ _ _ ih | orRight _ _ _ _ ih | andLeft _ _ _ _ ih | andRight _ _ _ _ ih =>
    exact ih
  | @swap u₀ σ₀ p h _ _ _ hnode hA hB _ _ =>
    have hgate_p : C.notGate p = u₀ := (toUnpolDAG_swap_inv C out u₀ p h hnode).2
    have heq : C.evalWire x u₀ = C.evalWire y u₀ := by
      have hp := congrFun hnu p
      simp only [NotCircuit.nu, NotCircuit.evalNot, hgate_p] at hp
      exact hp
    have ha := hA.2
    have hb := hB.2
    cases σ₀ <;> simp only at ha hb <;> rw [ha, hb] at heq <;> cases heq

private theorem kwWalk_head_reachMon {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x)
    {x y : Fin n → Bool} {u : Fin size} {σ σe : Polarity}
    {p : Fin C.notCount} {ps : List (Fin C.notCount)} {i : Fin n}
    (hw : KwWalk (circuitToKw C out f hcomp) x y u σ (p :: ps) i σe) :
    C.reachMonBool u p = true := by
  generalize hlist : (p :: ps) = l at hw
  induction hw with
  | leaf => cases hlist
  | @orLeft u₀ _ c₁ c₂ _ _ _ hnode _ _ _ ih =>
    have hg := toUnpolDAG_or_inv C out u₀ c₁ c₂ hnode
    have hsub := ih hlist
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg, hsub, Bool.true_or]
  | @orRight u₀ _ c₁ c₂ _ _ _ hnode _ _ _ ih =>
    have hg := toUnpolDAG_or_inv C out u₀ c₁ c₂ hnode
    have hsub := ih hlist
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg, hsub, Bool.or_true]
  | @andLeft u₀ _ c₁ c₂ _ _ _ hnode _ _ _ ih =>
    have hg := toUnpolDAG_and_inv C out u₀ c₁ c₂ hnode
    have hsub := ih hlist
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg, hsub, Bool.true_or]
  | @andRight u₀ _ c₁ c₂ _ _ _ hnode _ _ _ ih =>
    have hg := toUnpolDAG_and_inv C out u₀ c₁ c₂ hnode
    have hsub := ih hlist
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg, hsub, Bool.or_true]
  | @swap u₀ _ p₀ h _ _ _ hnode _ _ _ _ =>
    cases hlist
    have hg := toUnpolDAG_swap_inv C out u₀ p h hnode
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg.1, hg.2, decide_true]

/-- **Decreasing portal chain along `G_dir(C)`.** Every consecutive pair `(p₁, p₂)` in the portal
list of a walk in `circuitToKw C` satisfies `p₂ < p₁` and `C.directNotDAG.edge p₂ p₁ = true`. -/
theorem kwWalk_portals_chain {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x)
    {x y : Fin n → Bool} {u : Fin size} {σ σe : Polarity}
    {ps : List (Fin C.notCount)} {i : Fin n}
    (hw : KwWalk (circuitToKw C out f hcomp) x y u σ ps i σe) :
    ps.IsChain (fun p₁ p₂ => p₂.val < p₁.val ∧ C.directNotDAG.edge p₂ p₁ = true) := by
  induction hw with
  | leaf => exact List.IsChain.nil
  | orLeft _ _ _ _ ih | orRight _ _ _ _ ih | andLeft _ _ _ _ ih | andRight _ _ _ _ ih =>
    exact ih
  | @swap u₀ _ p h ps' _ _ hnode _ _ hnext ih =>
    cases ps' with
    | nil => exact List.isChain_singleton p
    | cons p₂ rest =>
      have hreach := kwWalk_head_reachMon C out f hcomp hnext
      rcases toUnpolDAG_swap_inv C out u₀ p h hnode with ⟨hgate, hnp⟩
      subst hnp
      have hedge : C.directNotDAG.edge p₂ p = true := by
        change (match C.gates (C.notGate p) with
          | .not a => C.reachMonBool ⟨a.val, Nat.lt_trans a.isLt (C.notGate p).isLt⟩ p₂
          | _ => false) = true
        rw [hgate]
        exact hreach
      exact List.IsChain.cons_cons ⟨C.directNotDAG.edge_lt p₂ p hedge, hedge⟩ ih

/-! ### Lowering to canonical `Cslib.Communication.DagProtocol` -/

private def polarityBit : Polarity → ℕ
  | .pos => 0
  | .neg => 1

private def bitPolarity (b : ℕ) : Polarity :=
  if b = 0 then .pos else .neg

private theorem bitIdx_lt {k j : ℕ} (h : k < j / 2) (τ : Polarity) :
    2 * k + polarityBit τ < j := by
  have hb : polarityBit τ ≤ 1 := by cases τ <;> decide
  omega

open Classical in
private noncomputable def toDagStep {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (u : Fin size)
    (hu : u.val = j.val / 2) (σ : Polarity) :
    Cslib.Communication.Protocol (BitString n) (BitString n) (Option (Fin j ⊕ Fin n)) :=
  let guard (body : Cslib.Communication.Protocol (BitString n) (BitString n)
      (Option (Fin j ⊕ Fin n))) :
      Cslib.Communication.Protocol (BitString n) (BitString n) (Option (Fin j ⊕ Fin n)) :=
    .alice (fun x => decide (P.rectA u σ x)) (.output none)
      (.bob (fun y => decide (P.rectB u σ y)) (.output none) body)
  match P.dag.nodes u with
  | .leaf i => guard (.output (some (.inr i)))
  | .const _ => .output none
  | .swap _ h =>
    guard (.output (some (.inl ⟨2 * h.val + polarityBit σ.flip, bitIdx_lt (hu ▸ h.isLt) σ.flip⟩)))
  | .orSplit c₁ c₂ =>
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    let n₁ : Option (Fin j ⊕ Fin n) :=
      some (.inl ⟨2 * c₁.val + polarityBit σ, bitIdx_lt (hu ▸ c₁.isLt) σ⟩)
    let n₂ : Option (Fin j ⊕ Fin n) :=
      some (.inl ⟨2 * c₂.val + polarityBit σ, bitIdx_lt (hu ▸ c₂.isLt) σ⟩)
    match σ with
    | .pos =>
      guard (.alice (fun x => decide (P.rectA u₁ .pos x)) (.output n₂) (.output n₁))
    | .neg =>
      guard (.bob (fun y => decide (P.rectB u₁ .neg y)) (.output n₂) (.output n₁))
  | .andSplit c₁ c₂ =>
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    let n₁ : Option (Fin j ⊕ Fin n) :=
      some (.inl ⟨2 * c₁.val + polarityBit σ, bitIdx_lt (hu ▸ c₁.isLt) σ⟩)
    let n₂ : Option (Fin j ⊕ Fin n) :=
      some (.inl ⟨2 * c₂.val + polarityBit σ, bitIdx_lt (hu ▸ c₂.isLt) σ⟩)
    match σ with
    | .pos =>
      guard (.bob (fun y => decide (P.rectB u₁ .pos y)) (.output n₂) (.output n₁))
    | .neg =>
      guard (.alice (fun x => decide (P.rectA u₁ .neg x)) (.output n₂) (.output n₁))

/-- Compile a `ConsistentKwProtocol` with `size` unpolarized vertices into a canonical
`Cslib.Communication.DagProtocol` with `2 * size` inner nodes indexed by `2 * u + polarityBit σ`,
solving `Cslib.Communication.DiffersAt` on `{x | f x = true} × {y | f y = false}`. -/
noncomputable def ConsistentKwProtocol.toDagProtocol {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) :
    Cslib.Communication.DagProtocol (BitString n) (BitString n) (Fin n) (2 * size) where
  step j :=
    toDagStep P j ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ rfl (bitPolarity (j.val % 2))
  root := .inl ⟨2 * P.dag.root.val, by omega⟩

private theorem run_guard_ne_none {X Y α : Type*} (pA : X → Bool) (pB : Y → Bool)
    (body : Cslib.Communication.Protocol X Y (Option α)) (x : X) (y : Y) :
    (Cslib.Communication.Protocol.alice pA (.output none)
      (.bob pB (.output none) body)).run x y ≠ none ↔
      pA x = true ∧ pB y = true ∧ body.run x y ≠ none := by
  cases ha : pA x <;> cases hb : pB y <;>
    simp only [Cslib.Communication.Protocol.run, ha, hb, Bool.cond_true, Bool.cond_false,
      ne_eq, not_true_eq_false, false_and, true_and, Bool.false_eq_true]

private theorem run_guard_eq_some {X Y α : Type*} (pA : X → Bool) (pB : Y → Bool)
    (body : Cslib.Communication.Protocol X Y (Option α)) (x : X) (y : Y) (s : α) :
    (Cslib.Communication.Protocol.alice pA (.output none)
      (.bob pB (.output none) body)).run x y = some s ↔
      pA x = true ∧ pB y = true ∧ body.run x y = some s := by
  cases ha : pA x <;> cases hb : pB y <;>
    simp only [Cslib.Communication.Protocol.run, ha, hb, Bool.cond_true, Bool.cond_false,
      reduceCtorEq, false_and, true_and, Bool.false_eq_true]

private theorem toDagStep_run_ne_none {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (u : Fin size)
    (hu : u.val = j.val / 2) (σ : Polarity) (x y : BitString n) :
    (toDagStep P j u hu σ).run x y ≠ none ↔ P.rectA u σ x ∧ P.rectB u σ y := by
  unfold toDagStep
  have hne : ∀ (b : Bool) {α : Type} (v₁ v₂ : α),
      (cond b (some v₁) (some v₂) : Option α) ≠ none := fun b _ _ _ => by
    cases b <;> simp only [Bool.cond_true, Bool.cond_false, ne_eq, reduceCtorEq, not_false_eq_true]
  cases hn : P.dag.nodes u with
  | leaf i =>
    dsimp only; rw [run_guard_ne_none]
    simp only [decide_eq_true_eq, Cslib.Communication.Protocol.run, ne_eq, reduceCtorEq,
      not_false_eq_true, and_true]
  | const c =>
    have hc := P.const_valid u c hn
    simp only [Cslib.Communication.Protocol.run, ne_eq, not_true_eq_false, false_iff, not_and]
    intro ha hb
    cases c <;> cases σ
    · exact hc.1 x ha
    · exact hc.2 y hb
    · exact hc.1 y hb
    · exact hc.2 x ha
  | swap p h =>
    dsimp only; rw [run_guard_ne_none]
    simp only [decide_eq_true_eq, Cslib.Communication.Protocol.run, ne_eq, reduceCtorEq,
      not_false_eq_true, and_true]
  | orSplit c₁ c₂ | andSplit c₁ c₂ =>
    cases σ <;> (
      dsimp only; rw [run_guard_ne_none]
      simp only [decide_eq_true_eq, Cslib.Communication.Protocol.run]
      exact ⟨fun ⟨ha, hb, _⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨ha, hb, hne _ _ _⟩⟩)

private theorem toDagProtocol_consistent_iff {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (x y : BitString n) :
    P.toDagProtocol.Consistent Cslib.Communication.DiffersAt (.inl j) x y ↔
      P.rectA ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ (bitPolarity (j.val % 2)) x ∧
      P.rectB ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ (bitPolarity (j.val % 2)) y :=
  toDagStep_run_ne_none P j ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ rfl
    (bitPolarity (j.val % 2)) x y

open Classical in
private theorem toDagStep_solves {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (u : Fin size)
    (hu : u.val = j.val / 2) (σ : Polarity) (x y : BitString n) (s : Fin j ⊕ Fin n)
    (hs : (toDagStep P j u hu σ).run x y = some s) :
    P.toDagProtocol.Consistent Cslib.Communication.DiffersAt
      (Cslib.Communication.DagProtocol.node j s) x y := by
  have hcons_mk : ∀ (v : ℕ) (hv : v < size) (τ : Polarity) (hlt : 2 * v + polarityBit τ < j.val),
      P.rectA ⟨v, hv⟩ τ x → P.rectB ⟨v, hv⟩ τ y →
      P.toDagProtocol.Consistent Cslib.Communication.DiffersAt
        (Cslib.Communication.DagProtocol.node j (.inl ⟨2 * v + polarityBit τ, hlt⟩)) x y := by
    intro v hv τ hlt ha hb
    rw [Cslib.Communication.DagProtocol.node_inl, toDagProtocol_consistent_iff]
    cases τ
    · have hd : (⟨(2 * v + 0) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin size) = ⟨v, hv⟩ :=
        Fin.ext (by dsimp only; omega)
      have hm : bitPolarity ((2 * v + 0) % 2) = .pos := by
        simp only [bitPolarity, show (2 * v + 0) % 2 = 0 by omega, ↓reduceIte]
      simpa only [Fin.val_castLE, polarityBit, hd, hm] using And.intro ha hb
    · have hd : (⟨(2 * v + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin size) = ⟨v, hv⟩ :=
        Fin.ext (by dsimp only; omega)
      have hm : bitPolarity ((2 * v + 1) % 2) = .neg := by
        simp only [bitPolarity, show (2 * v + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
      simpa only [Fin.val_castLE, polarityBit, hd, hm] using And.intro ha hb
  have hbranch : ∀ (b : Bool) (c₁ c₂ : ℕ) (h₁ : c₁ < size) (h₂ : c₂ < size)
      (τ : Polarity) (hlt₁ : 2 * c₁ + polarityBit τ < j.val) (hlt₂ : 2 * c₂ + polarityBit τ <
          j.val),
      cond b (some (Sum.inl ⟨2 * c₁ + polarityBit τ, hlt₁⟩))
        (some (Sum.inl ⟨2 * c₂ + polarityBit τ, hlt₂⟩)) = some s →
      (b = true → P.rectA ⟨c₁, h₁⟩ τ x ∧ P.rectB ⟨c₁, h₁⟩ τ y) →
      (b = false → P.rectA ⟨c₂, h₂⟩ τ x ∧ P.rectB ⟨c₂, h₂⟩ τ y) →
      P.toDagProtocol.Consistent Cslib.Communication.DiffersAt
        (Cslib.Communication.DagProtocol.node j s) x y := by
    intro b c₁ c₂ h₁ h₂ τ hlt₁ hlt₂ hcond ht hf
    cases b
    · simp only [Bool.cond_false, Option.some.injEq] at hcond; subst hcond
      exact hcons_mk c₂ h₂ τ hlt₂ (hf rfl).1 (hf rfl).2
    · simp only [Bool.cond_true, Option.some.injEq] at hcond; subst hcond
      exact hcons_mk c₁ h₁ τ hlt₁ (ht rfl).1 (ht rfl).2
  unfold toDagStep at hs
  cases hn : P.dag.nodes u with
  | leaf i =>
    rw [hn] at hs; dsimp only at hs; rw [run_guard_eq_some] at hs
    rcases hs with ⟨ha, hb, hs⟩
    have ha' := @of_decide_eq_true _ _ ha; have hb' := @of_decide_eq_true _ _ hb
    simp only [Cslib.Communication.Protocol.run, Option.some.injEq] at hs; subst hs
    rw [Cslib.Communication.DagProtocol.node_inr, Cslib.Communication.DagProtocol.consistent_inr]
    rcases P.leaf_valid u i hn with ⟨h1, h2, h3, h4⟩
    cases σ
    · change x i ≠ y i; rw [h1 x ha', h2 y hb']; decide
    · change x i ≠ y i; rw [h3 x ha', h4 y hb']; decide
  | const c =>
    rw [hn] at hs; simp only [Cslib.Communication.Protocol.run, reduceCtorEq] at hs
  | swap p h =>
    rw [hn] at hs; dsimp only at hs; rw [run_guard_eq_some] at hs
    rcases hs with ⟨ha, hb, hs⟩
    have ha' := @of_decide_eq_true _ _ ha; have hb' := @of_decide_eq_true _ _ hb
    simp only [Cslib.Communication.Protocol.run, Option.some.injEq] at hs; subst hs
    have hsw := P.swap_valid u p h hn σ
    exact hcons_mk h.val (Nat.lt_trans h.isLt u.isLt) σ.flip _ ((hsw.1 x).mp ha') ((hsw.2 y).mp hb')
  | orSplit c₁ c₂ =>
    rcases P.orSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
    rw [hn] at hs
    cases σ <;> (
      dsimp only at hs; rw [run_guard_eq_some] at hs
      rcases hs with ⟨ha, hb, hs⟩
      have ha' := @of_decide_eq_true _ _ ha; have hb' := @of_decide_eq_true _ _ hb
      simp only [Cslib.Communication.Protocol.run] at hs)
    · exact hbranch _ c₁.val c₂.val (Nat.lt_trans c₁.isLt u.isLt) (Nat.lt_trans c₂.isLt u.isLt) .pos
        _ _ hs
        (fun ht => ⟨@of_decide_eq_true _ _ ht, (h2 y hb').1⟩)
        (fun hf => ⟨(h1 x ha').resolve_left (@of_decide_eq_false _ _ hf), (h2 y hb').2⟩)
    · exact hbranch _ c₁.val c₂.val (Nat.lt_trans c₁.isLt u.isLt) (Nat.lt_trans c₂.isLt u.isLt) .neg
        _ _ hs
        (fun ht => ⟨(h3 x ha').1, @of_decide_eq_true _ _ ht⟩)
        (fun hf => ⟨(h3 x ha').2, (h4 y hb').resolve_left (@of_decide_eq_false _ _ hf)⟩)
  | andSplit c₁ c₂ =>
    rcases P.andSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
    rw [hn] at hs
    cases σ <;> (
      dsimp only at hs; rw [run_guard_eq_some] at hs
      rcases hs with ⟨ha, hb, hs⟩
      have ha' := @of_decide_eq_true _ _ ha; have hb' := @of_decide_eq_true _ _ hb
      simp only [Cslib.Communication.Protocol.run] at hs)
    · exact hbranch _ c₁.val c₂.val (Nat.lt_trans c₁.isLt u.isLt) (Nat.lt_trans c₂.isLt u.isLt) .pos
        _ _ hs
        (fun ht => ⟨(h1 x ha').1, @of_decide_eq_true _ _ ht⟩)
        (fun hf => ⟨(h1 x ha').2, (h2 y hb').resolve_left (@of_decide_eq_false _ _ hf)⟩)
    · exact hbranch _ c₁.val c₂.val (Nat.lt_trans c₁.isLt u.isLt) (Nat.lt_trans c₂.isLt u.isLt) .neg
        _ _ hs
        (fun ht => ⟨@of_decide_eq_true _ _ ht, (h4 y hb').1⟩)
        (fun hf => ⟨(h3 x ha').resolve_left (@of_decide_eq_false _ _ hf), (h4 y hb').2⟩)

/-- Every `ConsistentKwProtocol` for `f` lowers to a canonical `Cslib.Communication.DagProtocol`
solving `Cslib.Communication.DiffersAt` on `{x | f x = true} × {y | f y = false}`. -/
theorem ConsistentKwProtocol.toDagProtocol_solves {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) :
    P.toDagProtocol.Solves Cslib.Communication.DiffersAt
      {x | f x = true} {y | f y = false} := by
  refine ⟨fun x hx y hy => ?_, fun j x _ y _ s hs =>
    toDagStep_solves P j ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ rfl
      (bitPolarity (j.val % 2)) x y s hs⟩
  have hroot : P.toDagProtocol.root = .inl ⟨2 * P.dag.root.val, by omega⟩ := rfl
  rw [hroot, toDagProtocol_consistent_iff]
  have hdiv : (⟨(2 * P.dag.root.val) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin size) =
      P.dag.root := Fin.ext (by dsimp only; omega)
  have hmod : bitPolarity ((2 * P.dag.root.val) % 2) = .pos := by
    simp only [bitPolarity, Nat.mul_mod_right, ↓reduceIte]
  rw [hdiv, hmod]
  exact ⟨P.root_cover_A x hx, P.root_cover_B y hy⟩

/-! ### Monotone formula construction `formulaHPlus` and leaf-size / jump-dominance lemmas -/

private theorem monLeafSize_const {n : ℕ} (b : Bool) :
    (Monotone.const b : Formula Monotone.signature n).leafSize = 0 := rfl

private theorem monLeafSize_and {n : ℕ} (l r : Formula Monotone.signature n) :
    (Monotone.and l r).leafSize = l.leafSize + r.leafSize := Fin.sum_univ_two _

private theorem monLeafSize_or {n : ℕ} (l r : Formula Monotone.signature n) :
    (Monotone.or l r).leafSize = l.leafSize + r.leafSize := Fin.sum_univ_two _

/-- Strip the top monotone region of a canonical De Morgan formula `F` anchored at `y₀`, replacing
immediate `not` children by their constant value on `y₀`. -/
@[expose] def stripToMon {n : ℕ} (y₀ : BitString n) :
    Formula Boolean.signature n → Formula Monotone.signature n
  | .input i => if y₀ i = true then Monotone.const true else .input i
  | .gate op args =>
    match op, args with
    | .const b, _ => Monotone.const b
    | .and, args => Monotone.and (stripToMon y₀ (args 0)) (stripToMon y₀ (args 1))
    | .or, args => Monotone.or (stripToMon y₀ (args 0)) (stripToMon y₀ (args 1))
    | .not, args => Monotone.const (!(args 0).eval Boolean.interpretation y₀)

/-- Disjunction of top monotone regions of all `not` subformulas evaluating to `true` on `y₀`. -/
@[expose] def collectNotRegions {n : ℕ} (y₀ : BitString n) :
    Formula Boolean.signature n → Formula Monotone.signature n
  | .input _ => Monotone.const false
  | .gate op args =>
    match op, args with
    | .const _, _ => Monotone.const false
    | .and, args | .or, args =>
      Monotone.or (collectNotRegions y₀ (args 0)) (collectNotRegions y₀ (args 1))
    | .not, args =>
      if (args 0).eval Boolean.interpretation y₀ = false then
        Monotone.or (stripToMon y₀ (args 0)) (collectNotRegions y₀ (args 0))
      else collectNotRegions y₀ (args 0)

/-- Monotone jump-dominating formula `H⁺_{y₀}` built from a canonical De Morgan formula `F`
anchored at `y₀`. Note: the three properties proved below (`leafCount_formulaHPlus_le`,
`eval_formulaHPlus_zero`, and `eval_formulaHPlus_dominates`) do not bound where `H⁺_{y₀}` outputs
`true` and are already satisfied by a trivial disjunction of the variables occurring in `F`, so
they do not by themselves yield a monotone formula lower-bound reduction. -/
@[expose] def formulaHPlus {n : ℕ} (F : Formula Boolean.signature n) (y₀ : BitString n) :
    Formula Monotone.signature n :=
  if F.eval Boolean.interpretation y₀ = true then Monotone.const false
  else Monotone.or (stripToMon y₀ F) (collectNotRegions y₀ F)

private theorem leafSize_strip_add_collect {n : ℕ} (F : Formula Boolean.signature n)
    (y₀ : BitString n) :
    (stripToMon y₀ F).leafSize + (collectNotRegions y₀ F).leafSize ≤ F.leafSize := by
  induction F with
  | input i =>
    simp only [stripToMon, collectNotRegions, monLeafSize_const, Formula.leafSize_input, add_zero]
    split_ifs <;> simp only [monLeafSize_const, Formula.leafSize_input, Nat.zero_le, le_rfl]
  | gate op args ih =>
    cases op with
    | const b =>
      simp only [stripToMon, collectNotRegions, monLeafSize_const, Formula.leafSize_gate,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, le_rfl]
    | and | or =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [stripToMon, collectNotRegions, monLeafSize_and, monLeafSize_or,
        Formula.leafSize_gate, Fin.sum_univ_two]
      omega
    | not =>
      have h0 := ih 0
      simp only [stripToMon, collectNotRegions, monLeafSize_const, Formula.leafSize_gate,
        Fin.sum_univ_one, zero_add]
      split_ifs
      · rw [monLeafSize_or]; omega
      · omega

/-- Leaf-size bound `(formulaHPlus F y₀).leafSize ≤ F.leafSize` on canonical
`Cslib.Circuits.Formula Boolean.signature n` (see `formulaHPlus` docstring for scope: no
`false`-side soundness property excluding a trivial variable disjunction is proved here). -/
theorem leafCount_formulaHPlus_le {n : ℕ} (F : Formula Boolean.signature n) (y₀ : BitString n) :
    (formulaHPlus F y₀).leafSize ≤ F.leafSize := by
  unfold formulaHPlus
  split_ifs
  · exact Nat.zero_le _
  · rw [monLeafSize_or]; exact leafSize_strip_add_collect F y₀

private theorem eval_stripToMon_zero {n : ℕ} (F : Formula Boolean.signature n) (y₀ : BitString n) :
    (stripToMon y₀ F).eval Monotone.interpretation (fun _ => false) =
      F.eval Boolean.interpretation y₀ := by
  induction F with
  | input i =>
    simp only [stripToMon, Formula.eval_input]
    cases y₀ i <;> simp only [↓reduceIte, Bool.false_eq_true, Monotone.eval_const,
      Formula.eval_input]
  | gate op args ih =>
    cases op with
    | const b => rfl
    | and =>
      simp only [stripToMon, Monotone.eval_and, Formula.eval_gate, Boolean.interpretation,
        ih 0, ih 1]
    | or =>
      simp only [stripToMon, Monotone.eval_or, Formula.eval_gate, Boolean.interpretation,
        ih 0, ih 1]
    | not => rfl

private theorem eval_collectNotRegions_zero {n : ℕ} (F : Formula Boolean.signature n)
    (y₀ : BitString n) :
    (collectNotRegions y₀ F).eval Monotone.interpretation (fun _ => false) = false := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | and | or =>
      simp only [collectNotRegions, Monotone.eval_or, ih 0, ih 1, Bool.false_or]
    | not =>
      simp only [collectNotRegions]
      split_ifs with hs
      · simp only [Monotone.eval_or, eval_stripToMon_zero, hs, ih 0, Bool.false_or]
      · exact ih 0

theorem eval_formulaHPlus_zero {n : ℕ} (F : Formula Boolean.signature n) (y₀ : BitString n) :
    (formulaHPlus F y₀).eval Monotone.interpretation (fun _ => false) = false := by
  unfold formulaHPlus
  split_ifs with h
  · rfl
  · simp only [Monotone.eval_or, eval_stripToMon_zero, eval_collectNotRegions_zero, Bool.or_false]
    exact Bool.eq_false_iff.mpr h

private theorem eval_strip_or_collect {n : ℕ} (F : Formula Boolean.signature n)
    (y₀ z : BitString n) (hcoll : (collectNotRegions y₀ F).eval Monotone.interpretation z = false) :
    F.eval Boolean.interpretation y₀ ≤ F.eval Boolean.interpretation (fun i => y₀ i || z i) ∧
      F.eval Boolean.interpretation (fun i => y₀ i || z i) ≤
        (stripToMon y₀ F).eval Monotone.interpretation z := by
  induction F with
  | input i =>
    simp only [stripToMon, Formula.eval_input]
    cases y₀ i <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_or, Bool.false_or,
      Monotone.eval_const, Formula.eval_input, Bool.le_refl, Bool.false_le, and_self]
  | gate op args ih =>
    cases op with
    | const b => exact ⟨Bool.le_refl b, Bool.le_refl b⟩
    | and | or =>
      simp only [collectNotRegions, Monotone.eval_or, Bool.or_eq_false_iff] at hcoll
      have hl := ih 0 hcoll.1
      have hr := ih 1 hcoll.2
      simp only [stripToMon, Monotone.eval_and, Monotone.eval_or, Formula.eval_gate,
        Boolean.interpretation]
      refine ⟨?_, ?_⟩ <;>
        (revert hl hr;
         cases (args 0).eval Boolean.interpretation y₀ <;>
           cases (args 1).eval Boolean.interpretation y₀ <;>
           cases (args 0).eval Boolean.interpretation (fun i => y₀ i || z i) <;>
           cases (args 1).eval Boolean.interpretation (fun i => y₀ i || z i) <;>
           cases (stripToMon y₀ (args 0)).eval Monotone.interpretation z <;>
           cases (stripToMon y₀ (args 1)).eval Monotone.interpretation z <;> decide)
    | not =>
      simp only [stripToMon, Monotone.eval_const, Formula.eval_gate, Boolean.interpretation]
      cases hs : (args 0).eval Boolean.interpretation y₀ with
      | true =>
        simp only [collectNotRegions, hs, Bool.true_eq_false, ↓reduceIte] at hcoll
        have hup := (ih 0 hcoll).1
        rw [hs] at hup
        have hst : (args 0).eval Boolean.interpretation (fun i => y₀ i || z i) = true := hup rfl
        simp only [hst, Bool.not_true, Bool.le_refl, and_self]
      | false =>
        simp only [collectNotRegions, hs, ↓reduceIte, Monotone.eval_or,
          Bool.or_eq_false_iff] at hcoll
        have hdn := (ih 0 hcoll.2).2
        rw [hcoll.1] at hdn
        have hsf : (args 0).eval Boolean.interpretation (fun i => y₀ i || z i) = false := by
          cases h : (args 0).eval Boolean.interpretation (fun i => y₀ i || z i) with
          | false => rfl
          | true => rw [h] at hdn; exact absurd (hdn rfl) Bool.noConfusion
        simp only [hsf, Bool.not_false, Bool.le_refl, and_self]

/-- `formulaHPlus F y₀` dominates every `0 → 1` jump `F(y₀) = false → F(y₀ ∨ z) = true`. -/
theorem eval_formulaHPlus_dominates {n : ℕ} (F : Formula Boolean.signature n)
    (y₀ z : BitString n)
    (hy : F.eval Boolean.interpretation y₀ = false)
    (hz : F.eval Boolean.interpretation (fun i => y₀ i || z i) = true) :
    (formulaHPlus F y₀).eval Monotone.interpretation z = true := by
  unfold formulaHPlus
  simp only [hy, Bool.false_eq_true, ↓reduceIte, Monotone.eval_or, Bool.or_eq_true]
  by_cases hc : (collectNotRegions y₀ F).eval Monotone.interpretation z = true
  · exact Or.inr hc
  · left
    have hle := (eval_strip_or_collect F y₀ z (Bool.eq_false_iff.mpr hc)).2
    rw [hz] at hle
    exact hle rfl

end Cslib.Circuits.Boolean.KtTournament
