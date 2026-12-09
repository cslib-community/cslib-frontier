/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic
public import CslibFrontier.Computability.Communication.DagProtocol
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card

/-!
# Consistent `t`-NOT polarity-swap Karchmer–Wigderson DAG protocols

This module develops an original specialization using Karchmer–Wigderson games
([KarchmerWigderson1990], §2) and dag-like communication protocols ([Krajicek1997], §2; Pudlák,
FSTTCS 2010, §3; Sokolov, ECCC TR16-202 rev. 1, §3) as background: consistent `t`-portal
polarity-swap Karchmer–Wigderson (KW) DAG protocols over an underlying unpolarized topological DAG
`UnpolDAG`. Compared with general dag-like protocols, every topological vertex `u` is paired into
dual positive/negative copies `(u, pos)` and `(u, neg)` with binary dual splits (`orSplit`,
`andSplit`), compatible both-polarity constant rules, and injective polarity-swap portals
`swap p h`. No `CslibFrontierResults/` inventory claim or `DagProtocol` depth bound is asserted
here; downstream finite-NOT `K_t` tournament arguments
(`NotCircuit.directNotDAG_eq_completeDAG_of_decrease` in `KtTournament.Basic`) consume this
interface.

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.Polarity`: protocol polarity (`pos` or `neg`) with
  `Polarity.flip`.
* `Cslib.Circuits.Boolean.KtTournament.UnpolNode`, `Cslib.Circuits.Boolean.KtTournament.UnpolDAG`:
  underlying unpolarized topological DAG with injective portal assignment.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol`: consistent `t`-portal polarity-swap
  KW DAG protocol with dual Alice/Bob splits, compatible both-polarity constant rules, and
  disjoint positive/negative rectangles; lowers to canonical `Cslib.Communication.DagProtocol`
  (`toDagProtocol`).
* `Cslib.Circuits.Boolean.KtTournament.circuitToKw`: forward compiler from a `NotCircuit` and a
  selected output wire `out` computing `f` (not assuming `C` has only one output) to
  `ConsistentKwProtocol`.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit`: converse unpolarized-DAG synthesizer from
  `ConsistentKwProtocol` to `NotCircuit`.
* `Cslib.Circuits.Boolean.KtTournament.pruneConst`: prunes every constant-compatible node to
  `.const`.
* `Cslib.Circuits.Boolean.KtTournament.KwWalk`: valid root-to-leaf walk recording visited swap
  portals.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol.toDagProtocol`: deterministic
  lowering to canonical
  `Cslib.Communication.DagProtocol (BitString n) (BitString n) (Fin n) (2 * size)`.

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
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_directNotDAG_eq_completeDAG`,
  `Cslib.Circuits.Boolean.KtTournament.pruneConst_directNotDAG_eq_completeDAG`: every consistent
  `t`-portal protocol for `f` with decrease `≥ 3 * 2 ^ (t - 2)` forces `2 ≤ t` and `K_t` on
  `kwToCircuit P` (and on `kwToCircuit (pruneConst P)`).
* `Cslib.Circuits.Boolean.KtTournament.exists_kwWalk`: every `(x, y) ∈ f⁻¹(true) × f⁻¹(false)`
  admits a valid root-to-leaf walk.
* `Cslib.Circuits.Boolean.KtTournament.kwWalk_odd_of_le`: every inversion pair `x ≤ y` traverses
  an odd number of swap portals (`≥ 1`).
* `Cslib.Circuits.Boolean.KtTournament.kwWalk_zero_of_nu_eq`: every same-`ν` pair in
  `circuitToKw C` takes `0` swaps and preserves its starting polarity `σe = σ` (terminating at a
  positive leaf when started at `.pos`).
* `Cslib.Circuits.Boolean.KtTournament.kwWalk_portals_chain`: visited portals in `circuitToKw C`
  strictly decrease along edges of `C.directNotDAG`.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol.toDagProtocol_solves`: every
  `ConsistentKwProtocol` lowers to a canonical `DagProtocol` solving `DiffersAt`.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* P. Pudlák, *On extracting computations from propositional proofs (a survey)*, FSTTCS 2010
* D. Sokolov, *Dag-like communication and its applications*, ECCC TR16-202 rev. 1 (2016)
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

/-- Number of binary monotone split nodes (`orSplit` or `andSplit`) in `U`. -/
@[expose] def UnpolDAG.monCount {n t size : ℕ} (U : UnpolDAG n t size) : ℕ :=
  ((List.finRange size).filter fun u =>
    match U.nodes u with
    | .orSplit _ _ | .andSplit _ _ => true
    | _ => false).length

/-! ### Consistent `t`-portal polarity-swap KW DAG protocols -/

/-- **Consistent `t`-portal polarity-swap Karchmer–Wigderson DAG protocol** for `f` over an
underlying unpolarized topological DAG `dag`.

Each topological vertex `u` is paired into dual positive/negative copies `(u, pos)` and `(u, neg)`
with binary splits (`orSplit`, `andSplit`), compatible both-polarity constant rules, and injective
polarity-swap portals `swap p h` (pairwise rectangle disjointness `disjoint_A` and `disjoint_B`
then follow from synthesis soundness). Lowering via
`ConsistentKwProtocol.toDagProtocol` produces a canonical `Cslib.Communication.DagProtocol` solving
`Cslib.Communication.DiffersAt` on `{x | f x = true} × {y | f y = false}`. -/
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

private def NotCircuit.findNotPos {n size : ℕ} (C : NotCircuit n size) (w : Fin size) :
    Option (Fin C.notCount) :=
  (List.finRange C.notCount).find? (fun p => decide (C.notGate p = w))

private theorem NotCircuit.findNotPos_eq_some_iff {n size : ℕ} (C : NotCircuit n size)
    {w : Fin size} {p : Fin C.notCount} :
    C.findNotPos w = some p ↔ C.notGate p = w := by
  unfold findNotPos
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun q => decide (C.notGate q = w)) h)
  · intro h
    cases hfind : (List.finRange C.notCount).find? (fun q => decide (C.notGate q = w)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind p (List.mem_finRange p)
      simp only [h, decide_true, not_true_eq_false] at hnone
    | some q =>
      have hq : C.notGate q = w :=
        of_decide_eq_true (List.find?_some (p := fun q => decide (C.notGate q = w)) hfind)
      rw [C.notGate_inj (hq.trans h.symm)]

private def gateToUnpolNode {n t k : ℕ} (op : Option (Fin t)) : Gate n k → UnpolNode n t k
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

private theorem toUnpolDAG_portal_inj {n size : ℕ} (C : NotCircuit n size)
    (u₁ u₂ : Fin size) (p : Fin C.notCount) (h₁ : Fin u₁.val) (h₂ : Fin u₂.val)
    (hn₁ : gateToUnpolNode (C.findNotPos u₁) (C.gates u₁) = .swap p h₁)
    (hn₂ : gateToUnpolNode (C.findNotPos u₂) (C.gates u₂) = .swap p h₂) :
    u₁ = u₂ := by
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

private def NotCircuit.toUnpolDAG {n size : ℕ} (C : NotCircuit n size) (out : Fin size) :
    UnpolDAG n C.notCount size where
  nodes k := gateToUnpolNode (C.findNotPos k) (C.gates k)
  root := out
  portal_inj := toUnpolDAG_portal_inj C

private def gateMatchesNode {n size : ℕ} (C : NotCircuit n size) (u : Fin size) :
    UnpolNode n C.notCount u.val → Prop
  | .leaf i => C.gates u = .input i
  | .const c => C.gates u = .const c
  | .orSplit c₁ c₂ => C.gates u = .or c₁ c₂
  | .andSplit c₁ c₂ => C.gates u = .and c₁ c₂
  | .swap p h => C.gates u = .not h ∧ C.notGate p = u

private theorem toUnpolDAG_gate_spec {n size : ℕ} (C : NotCircuit n size) (out u : Fin size) :
    gateMatchesNode C u ((C.toUnpolDAG out).nodes u) := by
  simp only [NotCircuit.toUnpolDAG]
  cases hg : C.gates u with
  | input i => simp only [gateToUnpolNode, gateMatchesNode, hg]
  | const b => simp only [gateToUnpolNode, gateMatchesNode, hg]
  | and a b => simp only [gateToUnpolNode, gateMatchesNode, hg]
  | or a b => simp only [gateToUnpolNode, gateMatchesNode, hg]
  | not a =>
    obtain ⟨p, hp⟩ := C.findNotPos_isSome_of_not hg
    simp only [gateToUnpolNode, hp, gateMatchesNode, hg, C.findNotPos_eq_some_iff.mp hp, and_self]

private def Polarity.expected (isAlice : Bool) : Polarity → Bool
  | .pos => isAlice
  | .neg => !isAlice

private theorem Polarity.expected_flip (isAlice : Bool) (σ : Polarity) :
    σ.flip.expected isAlice = !σ.expected isAlice := by
  cases σ <;> cases isAlice <;> rfl

private theorem circuitToKw_leaf_valid {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (i : Fin n)
    (hu : (C.toUnpolDAG out).nodes u = .leaf i) :
    (∀ x, f x = true ∧ C.evalWire x u = Polarity.expected true .pos → x i = true) ∧
    (∀ y, f y = false ∧ C.evalWire y u = Polarity.expected false .pos → y i = false) ∧
    (∀ x, f x = true ∧ C.evalWire x u = Polarity.expected true .neg → x i = false) ∧
    (∀ y, f y = false ∧ C.evalWire y u = Polarity.expected false .neg → y i = true) := by
  have hg : C.gates u = .input i := by
    simpa [hu, gateMatchesNode] using toUnpolDAG_gate_spec C out u
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · have he := C.evalWire_eq_match x u; simp only [hg] at he; rw [← he]; exact hx.2
  · have he := C.evalWire_eq_match y u; simp only [hg] at he; rw [← he]; exact hy.2
  · have he := C.evalWire_eq_match x u; simp only [hg] at he; rw [← he]; exact hx.2
  · have he := C.evalWire_eq_match y u; simp only [hg] at he; rw [← he]; exact hy.2

private theorem circuitToKw_const_valid {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (c : Bool) :
    (C.toUnpolDAG out).nodes u = .const c →
    match c with
    | false =>
      (∀ x, ¬(f x = true ∧ C.evalWire x u = Polarity.expected true .pos)) ∧
      (∀ y, ¬(f y = false ∧ C.evalWire y u = Polarity.expected false .neg))
    | true =>
      (∀ y, ¬(f y = false ∧ C.evalWire y u = Polarity.expected false .pos)) ∧
      (∀ x, ¬(f x = true ∧ C.evalWire x u = Polarity.expected true .neg)) := by
  intro hu
  have hg : C.gates u = .const c := by
    simpa [hu, gateMatchesNode] using toUnpolDAG_gate_spec C out u
  cases c <;> constructor <;> intro z hz <;>
    (have he := C.evalWire_eq_match z u; simp only [hg] at he; rw [he] at hz; cases hz.2)

private theorem circuitToKw_orSplit_valid {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (c₁ c₂ : Fin u.val)
    (hu : (C.toUnpolDAG out).nodes u = .orSplit c₁ c₂) :
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    let u₂ : Fin size := ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩
    (∀ x, (f x = true ∧ C.evalWire x u = Polarity.expected true .pos) →
      (f x = true ∧ C.evalWire x u₁ = Polarity.expected true .pos) ∨
      (f x = true ∧ C.evalWire x u₂ = Polarity.expected true .pos)) ∧
    (∀ y, (f y = false ∧ C.evalWire y u = Polarity.expected false .pos) →
      (f y = false ∧ C.evalWire y u₁ = Polarity.expected false .pos) ∧
      (f y = false ∧ C.evalWire y u₂ = Polarity.expected false .pos)) ∧
    (∀ x, (f x = true ∧ C.evalWire x u = Polarity.expected true .neg) →
      (f x = true ∧ C.evalWire x u₁ = Polarity.expected true .neg) ∧
      (f x = true ∧ C.evalWire x u₂ = Polarity.expected true .neg)) ∧
    (∀ y, (f y = false ∧ C.evalWire y u = Polarity.expected false .neg) →
      (f y = false ∧ C.evalWire y u₁ = Polarity.expected false .neg) ∨
      (f y = false ∧ C.evalWire y u₂ = Polarity.expected false .neg)) := by
  have hg : C.gates u = .or c₁ c₂ := by
    simpa [hu, gateMatchesNode] using toUnpolDAG_gate_spec C out u
  refine ⟨fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_,
    fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_⟩
  · have he := C.evalWire_eq_match x u; simp only [hg] at he; rw [he] at hx
    rcases Bool.or_eq_true_iff.mp hx with h1 | h2
    · exact Or.inl ⟨hfx, h1⟩
    · exact Or.inr ⟨hfx, h2⟩
  · have he := C.evalWire_eq_match y u; simp only [hg] at he; rw [he] at hy
    rcases Bool.or_eq_false_iff.mp hy with ⟨h1, h2⟩
    exact ⟨⟨hfy, h1⟩, ⟨hfy, h2⟩⟩
  · have he := C.evalWire_eq_match x u; simp only [hg] at he; rw [he] at hx
    rcases Bool.or_eq_false_iff.mp hx with ⟨h1, h2⟩
    exact ⟨⟨hfx, h1⟩, ⟨hfx, h2⟩⟩
  · have he := C.evalWire_eq_match y u; simp only [hg] at he; rw [he] at hy
    rcases Bool.or_eq_true_iff.mp hy with h1 | h2
    · exact Or.inl ⟨hfy, h1⟩
    · exact Or.inr ⟨hfy, h2⟩

private theorem circuitToKw_andSplit_valid {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (c₁ c₂ : Fin u.val)
    (hu : (C.toUnpolDAG out).nodes u = .andSplit c₁ c₂) :
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    let u₂ : Fin size := ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩
    (∀ x, (f x = true ∧ C.evalWire x u = Polarity.expected true .pos) →
      (f x = true ∧ C.evalWire x u₁ = Polarity.expected true .pos) ∧
      (f x = true ∧ C.evalWire x u₂ = Polarity.expected true .pos)) ∧
    (∀ y, (f y = false ∧ C.evalWire y u = Polarity.expected false .pos) →
      (f y = false ∧ C.evalWire y u₁ = Polarity.expected false .pos) ∨
      (f y = false ∧ C.evalWire y u₂ = Polarity.expected false .pos)) ∧
    (∀ x, (f x = true ∧ C.evalWire x u = Polarity.expected true .neg) →
      (f x = true ∧ C.evalWire x u₁ = Polarity.expected true .neg) ∨
      (f x = true ∧ C.evalWire x u₂ = Polarity.expected true .neg)) ∧
    (∀ y, (f y = false ∧ C.evalWire y u = Polarity.expected false .neg) →
      (f y = false ∧ C.evalWire y u₁ = Polarity.expected false .neg) ∧
      (f y = false ∧ C.evalWire y u₂ = Polarity.expected false .neg)) := by
  have hg : C.gates u = .and c₁ c₂ := by
    simpa [hu, gateMatchesNode] using toUnpolDAG_gate_spec C out u
  refine ⟨fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_,
    fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_⟩
  · have he := C.evalWire_eq_match x u; simp only [hg] at he; rw [he] at hx
    rcases Bool.and_eq_true_iff.mp hx with ⟨h1, h2⟩
    exact ⟨⟨hfx, h1⟩, ⟨hfx, h2⟩⟩
  · have he := C.evalWire_eq_match y u; simp only [hg] at he; rw [he] at hy
    rcases Bool.and_eq_false_iff.mp hy with h1 | h2
    · exact Or.inl ⟨hfy, h1⟩
    · exact Or.inr ⟨hfy, h2⟩
  · have he := C.evalWire_eq_match x u; simp only [hg] at he; rw [he] at hx
    rcases Bool.and_eq_false_iff.mp hx with h1 | h2
    · exact Or.inl ⟨hfx, h1⟩
    · exact Or.inr ⟨hfx, h2⟩
  · have he := C.evalWire_eq_match y u; simp only [hg] at he; rw [he] at hy
    rcases Bool.and_eq_true_iff.mp hy with ⟨h1, h2⟩
    exact ⟨⟨hfy, h1⟩, ⟨hfy, h2⟩⟩

private theorem circuitToKw_swap_valid {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (p : Fin C.notCount) (h : Fin u.val)
    (hu : (C.toUnpolDAG out).nodes u = .swap p h) :
    ∀ τ : Polarity,
      (∀ x, (f x = true ∧ C.evalWire x u = τ.expected true) ↔
        (f x = true ∧
          C.evalWire x ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ = τ.flip.expected true)) ∧
      (∀ y, (f y = false ∧ C.evalWire y u = τ.expected false) ↔
        (f y = false ∧
          C.evalWire y ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ = τ.flip.expected false)) := by
  have hg : C.gates u = .not h := by
    have hs := toUnpolDAG_gate_spec C out u
    simp only [hu, gateMatchesNode] at hs
    exact hs.1
  intro τ
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have he := C.evalWire_eq_match x u; simp only [hg] at he
    cases τ <;> simp only [Polarity.flip, Polarity.expected, he,
      Bool.not_true, Bool.not_eq_true', Bool.not_eq_false']
  · have he := C.evalWire_eq_match y u; simp only [hg] at he
    cases τ <;> simp only [Polarity.flip, Polarity.expected, he,
      Bool.not_false, Bool.not_eq_true', Bool.not_eq_false']

/-- **Forward KW compiler.** Compiles a `NotCircuit` `C` and selected output wire `out` computing
`f` (not assuming `C` has only one output) into a consistent `C.notCount`-portal polarity-swap
KW DAG protocol over the underlying unpolarized DAG rooted at `out`. -/
def circuitToKw {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x) :
    ConsistentKwProtocol n C.notCount size f where
  dag := C.toUnpolDAG out
  rectA u σ x := f x = true ∧ C.evalWire x u = σ.expected true
  rectB u σ y := f y = false ∧ C.evalWire y u = σ.expected false
  rectA_sub _ _ _ h := h.1
  rectB_sub _ _ _ h := h.1
  root_cover_A x hx := ⟨hx, by rw [NotCircuit.toUnpolDAG, hcomp, hx]; rfl⟩
  root_cover_B y hy := ⟨hy, by rw [NotCircuit.toUnpolDAG, hcomp, hy]; rfl⟩
  leaf_valid u i hu := circuitToKw_leaf_valid C out f u i hu
  const_valid u c hu := circuitToKw_const_valid C out f u c hu
  orSplit_valid u c₁ c₂ hu := circuitToKw_orSplit_valid C out f u c₁ c₂ hu
  andSplit_valid u c₁ c₂ hu := circuitToKw_andSplit_valid C out f u c₁ c₂ hu
  swap_valid u p h hu := circuitToKw_swap_valid C out f u p h hu

theorem circuitToKw_rectA_iff {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x)
    (u : Fin size) (σ : Polarity) (x : Fin n → Bool) :
    (circuitToKw C out f hcomp).rectA u σ x ↔
      f x = true ∧ C.evalWire x u = (match σ with | .pos => true | .neg => false) := by
  cases σ <;> rfl

theorem circuitToKw_rectB_iff {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x)
    (u : Fin size) (σ : Polarity) (y : Fin n → Bool) :
    (circuitToKw C out f hcomp).rectB u σ y ↔
      f y = false ∧ C.evalWire y u = (match σ with | .pos => false | .neg => true) := by
  cases σ <;> rfl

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

private theorem kwToCircuit_gates_def {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (k : Fin size) :
    (kwToCircuit P).gates k =
      match P.dag.nodes k with
      | .leaf i => Gate.input i
      | .const c => Gate.const c
      | .orSplit c₁ c₂ => Gate.or c₁ c₂
      | .andSplit c₁ c₂ => Gate.and c₁ c₂
      | .swap _ h => Gate.not h := by
  simp only [kwToCircuit]

private theorem kwToCircuit_notGate_swap {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (p : Fin (kwToCircuit P).notCount) :
    ∃ q : Fin t, ∃ h : Fin ((kwToCircuit P).notGate p).val,
      P.dag.nodes ((kwToCircuit P).notGate p) = .swap q h := by
  have hi := (kwToCircuit P).isNotGate_notGate p
  rw [NotCircuit.isNotGate, kwToCircuit_gates_def] at hi
  cases hn : P.dag.nodes ((kwToCircuit P).notGate p) with
  | swap q h => exact ⟨q, h, rfl⟩
  | leaf _ | const _ | orSplit _ _ | andSplit _ _ =>
    rw [hn] at hi; exact absurd hi Bool.noConfusion

theorem kwToCircuit_notCount_le {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) :
    (kwToCircuit P).notCount ≤ t := by
  classical
  let portalOf : Fin (kwToCircuit P).notCount → Fin t := fun p =>
    (kwToCircuit_notGate_swap P p).choose
  have hinj : Function.Injective portalOf := by
    intro p₁ p₂ heq
    obtain ⟨h₁, hn₁⟩ := (kwToCircuit_notGate_swap P p₁).choose_spec
    obtain ⟨h₂, hn₂⟩ := (kwToCircuit_notGate_swap P p₂).choose_spec
    have hq : (kwToCircuit_notGate_swap P p₁).choose =
        (kwToCircuit_notGate_swap P p₂).choose := heq
    rw [← hq] at hn₂
    exact (kwToCircuit P).notGate_inj
      (P.dag.portal_inj _ _ _ h₁ h₂ hn₁ hn₂)
  calc (kwToCircuit P).notCount
      = Fintype.card (Fin (kwToCircuit P).notCount) := (Fintype.card_fin _).symm
    _ ≤ Fintype.card (Fin t) := Fintype.card_le_of_injective portalOf hinj
    _ = t := Fintype.card_fin t

private theorem kwToCircuit_evalWire_sound_aux {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) :
    ∀ σ : Polarity,
      (∀ x, P.rectA u σ x → (kwToCircuit P).evalWire x u = σ.expected true) ∧
      (∀ y, P.rectB u σ y → (kwToCircuit P).evalWire y u = σ.expected false) := by
  induction hk : u.val using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    subst hk
    intro σ
    cases hn : P.dag.nodes u with
    | leaf i =>
      rcases P.leaf_valid u i hn with ⟨h1, h2, h3, h4⟩
      cases σ
      · exact ⟨fun x hx => by
            rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; exact h1 x hx,
          fun y hy => by
            rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; exact h2 y hy⟩
      · exact ⟨fun x hx => by
            rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; exact h3 x hx,
          fun y hy => by
            rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; exact h4 y hy⟩
    | const c =>
      have hc := P.const_valid u c hn
      cases c <;> cases σ
      · exact ⟨fun x hx => absurd hx (hc.1 x),
          fun _ _ => by rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; rfl⟩
      · exact ⟨fun _ _ => by rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; rfl,
          fun y hy => absurd hy (hc.2 y)⟩
      · exact ⟨fun _ _ => by rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; rfl,
          fun y hy => absurd hy (hc.1 y)⟩
      · exact ⟨fun x hx => absurd hx (hc.2 x),
          fun _ _ => by rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; rfl⟩
    | orSplit c₁ c₂ =>
      rcases P.orSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
      have ih₁ := ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ rfl σ
      have ih₂ := ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ rfl σ
      cases σ
      · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
          rcases h1 x hx with h | h
          · rw [ih₁.1 x h]; simp only [Polarity.expected, Bool.true_or]
          · rw [ih₂.1 x h]; simp only [Polarity.expected, Bool.or_true]
        · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
          rcases h2 y hy with ⟨ha, hb⟩; rw [ih₁.2 y ha, ih₂.2 y hb]; rfl
      · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
          rcases h3 x hx with ⟨ha, hb⟩; rw [ih₁.1 x ha, ih₂.1 x hb]; rfl
        · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
          rcases h4 y hy with h | h
          · rw [ih₁.2 y h]; simp only [Polarity.expected, Bool.not_false, Bool.true_or]
          · rw [ih₂.2 y h]; simp only [Polarity.expected, Bool.not_false, Bool.or_true]
    | andSplit c₁ c₂ =>
      rcases P.andSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
      have ih₁ := ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ rfl σ
      have ih₂ := ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ rfl σ
      cases σ
      · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
          rcases h1 x hx with ⟨ha, hb⟩; rw [ih₁.1 x ha, ih₂.1 x hb]; rfl
        · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
          rcases h2 y hy with h | h
          · rw [ih₁.2 y h]; simp only [Polarity.expected, Bool.false_and]
          · rw [ih₂.2 y h]; simp only [Polarity.expected, Bool.and_false]
      · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
          rcases h3 x hx with h | h
          · rw [ih₁.1 x h]; simp only [Polarity.expected, Bool.not_true, Bool.false_and]
          · rw [ih₂.1 x h]; simp only [Polarity.expected, Bool.not_true, Bool.and_false]
        · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
          rcases h4 y hy with ⟨ha, hb⟩; rw [ih₁.2 y ha, ih₂.2 y hb]; rfl
    | swap p h =>
      have hsp := P.swap_valid u p h hn σ
      have ihh := ih h.val h.isLt ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ rfl σ.flip
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
        rw [ihh.1 x ((hsp.1 x).mp hx), Polarity.expected_flip]; cases σ <;> rfl
      · rw [NotCircuit.evalWire_eq_match, kwToCircuit_gates_def, hn]; dsimp only
        rw [ihh.2 y ((hsp.2 y).mp hy), Polarity.expected_flip]; cases σ <;> rfl

/-- Simultaneous both-polarity soundness invariant of `kwToCircuit`. -/
theorem kwToCircuit_evalWire_sound {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) :
    (∀ x, P.rectA u .pos x → (kwToCircuit P).evalWire x u = true) ∧
    (∀ y, P.rectB u .pos y → (kwToCircuit P).evalWire y u = false) ∧
    (∀ x, P.rectA u .neg x → (kwToCircuit P).evalWire x u = false) ∧
    (∀ y, P.rectB u .neg y → (kwToCircuit P).evalWire y u = true) :=
  ⟨(kwToCircuit_evalWire_sound_aux P u .pos).1,
   (kwToCircuit_evalWire_sound_aux P u .pos).2,
   (kwToCircuit_evalWire_sound_aux P u .neg).1,
   (kwToCircuit_evalWire_sound_aux P u .neg).2⟩

/-- The synthesized circuit `kwToCircuit P` computes `f` on every input `x`. -/
theorem kwToCircuit_computes {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (x : Fin n → Bool) :
    (kwToCircuit P).evalWire x P.dag.root = f x := by
  have hs := kwToCircuit_evalWire_sound P P.dag.root
  cases hfx : f x with
  | true => exact hs.1 x (P.root_cover_A x hfx)
  | false => exact hs.2.1 x (P.root_cover_B x hfx)

/-- Pairwise Alice-side disjointness `A⁺_u ∩ A⁻_u = ∅`, derived from synthesis soundness. -/
theorem ConsistentKwProtocol.disjoint_A {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) (x : Fin n → Bool) :
    ¬(P.rectA u .pos x ∧ P.rectA u .neg x) := by
  intro ⟨hp, hn⟩
  have hs := kwToCircuit_evalWire_sound P u
  exact absurd ((hs.1 x hp).symm.trans (hs.2.2.1 x hn)) Bool.noConfusion

/-- Pairwise Bob-side disjointness `B⁺_u ∩ B⁻_u = ∅`, derived from synthesis soundness. -/
theorem ConsistentKwProtocol.disjoint_B {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) (y : Fin n → Bool) :
    ¬(P.rectB u .pos y ∧ P.rectB u .neg y) := by
  intro ⟨hp, hn⟩
  have hs := kwToCircuit_evalWire_sound P u
  exact absurd ((hs.2.1 y hp).symm.trans (hs.2.2.2 y hn)) Bool.noConfusion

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

private def isFalseCompat {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) : Prop :=
  (∀ x, ¬P.rectA u .pos x) ∧ (∀ y, ¬P.rectB u .neg y)

private def isTrueCompat {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) : Prop :=
  (∀ y, ¬P.rectB u .pos y) ∧ (∀ x, ¬P.rectA u .neg x)

open Classical in
private noncomputable def pruneNode {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (k : Fin size) : UnpolNode n t k.val :=
  if isFalseCompat P k then .const false
  else if isTrueCompat P k then .const true
  else P.dag.nodes k

private theorem pruneNode_cases {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) :
    (pruneNode P u = .const false ∧ isFalseCompat P u) ∨
    (pruneNode P u = .const true ∧ isTrueCompat P u) ∨
    (pruneNode P u = P.dag.nodes u ∧ ¬ isFalseCompat P u ∧ ¬ isTrueCompat P u) := by
  classical
  unfold pruneNode
  by_cases hf : isFalseCompat P u
  · exact Or.inl ⟨by simp [hf], hf⟩
  · by_cases ht : isTrueCompat P u
    · exact Or.inr (Or.inl ⟨by simp [hf, ht], ht⟩)
    · exact Or.inr (Or.inr ⟨by simp [hf, ht], hf, ht⟩)

private theorem pruneNode_eq_self_of_not_const {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) {u : Fin size}
    (hnc : ∀ c : Bool, pruneNode P u ≠ .const c) :
    pruneNode P u = P.dag.nodes u := by
  rcases pruneNode_cases P u with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨heq, _⟩
  · exact absurd hc (hnc false)
  · exact absurd hc (hnc true)
  · exact heq

private theorem pruneNode_eq_self_of_eq {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) {u : Fin size} {v : UnpolNode n t u.val}
    (hnc : ∀ c : Bool, v ≠ .const c) (hu : pruneNode P u = v) :
    P.dag.nodes u = v := by
  have hne : ∀ c : Bool, pruneNode P u ≠ .const c := fun c h => hnc c (hu.symm.trans h)
  exact (pruneNode_eq_self_of_not_const P hne).symm.trans hu

private theorem pruneNode_portal_inj {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u₁ u₂ : Fin size) (p : Fin t)
    (h₁ : Fin u₁.val) (h₂ : Fin u₂.val)
    (hn₁ : pruneNode P u₁ = .swap p h₁) (hn₂ : pruneNode P u₂ = .swap p h₂) :
    u₁ = u₂ := by
  have heq₁ := pruneNode_eq_self_of_eq P (fun _ h => by cases h) hn₁
  have heq₂ := pruneNode_eq_self_of_eq P (fun _ h => by cases h) hn₂
  exact P.dag.portal_inj u₁ u₂ p h₁ h₂ heq₁ heq₂

private theorem pruneNode_const_valid {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) (c : Bool) :
    pruneNode P u = .const c →
    match c with
    | false => (∀ x, ¬P.rectA u .pos x) ∧ (∀ y, ¬P.rectB u .neg y)
    | true => (∀ y, ¬P.rectB u .pos y) ∧ (∀ x, ¬P.rectA u .neg x) := by
  intro hu
  rcases pruneNode_cases P u with ⟨hc, hf⟩ | ⟨hc, ht⟩ | ⟨heq, _⟩
  · rw [hc] at hu; cases hu; exact hf
  · rw [hc] at hu; cases hu; exact ht
  · rw [heq] at hu; exact P.const_valid u c hu

/-- Prune every constant-compatible unpolarized node to `.const false` or `.const true`,
preserving consistency, rectangle invariants, and portal injectivity. -/
noncomputable def pruneConst {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) : ConsistentKwProtocol n t size f where
  dag :=
    { nodes := pruneNode P
      root := P.dag.root
      portal_inj := pruneNode_portal_inj P }
  rectA := P.rectA
  rectB := P.rectB
  rectA_sub := P.rectA_sub
  rectB_sub := P.rectB_sub
  root_cover_A := P.root_cover_A
  root_cover_B := P.root_cover_B
  leaf_valid u i hu :=
    P.leaf_valid u i (pruneNode_eq_self_of_eq P (fun _ h => by cases h) hu)
  const_valid := pruneNode_const_valid P
  orSplit_valid u c₁ c₂ hu :=
    P.orSplit_valid u c₁ c₂ (pruneNode_eq_self_of_eq P (fun _ h => by cases h) hu)
  andSplit_valid u c₁ c₂ hu :=
    P.andSplit_valid u c₁ c₂ (pruneNode_eq_self_of_eq P (fun _ h => by cases h) hu)
  swap_valid u p h hu :=
    P.swap_valid u p h (pruneNode_eq_self_of_eq P (fun _ h => by cases h) hu)

@[simp]
theorem pruneConst_rectA {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) : (pruneConst P).rectA = P.rectA := by
  unfold pruneConst; rfl

@[simp]
theorem pruneConst_rectB {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) : (pruneConst P).rectB = P.rectB := by
  unfold pruneConst; rfl

@[simp]
theorem pruneConst_root {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) : (pruneConst P).dag.root = P.dag.root := by
  unfold pruneConst; rfl

theorem pruneConst_nodes_eq_false {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size)
    (hf : (∀ x, ¬P.rectA u .pos x) ∧ (∀ y, ¬P.rectB u .neg y)) :
    (pruneConst P).dag.nodes u = .const false := by
  classical
  change pruneNode P u = .const false
  unfold pruneNode
  simp only [show isFalseCompat P u from hf, ↓reduceIte]

theorem pruneConst_nodes_eq_true {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size)
    (hnf : ¬((∀ x, ¬P.rectA u .pos x) ∧ (∀ y, ¬P.rectB u .neg y)))
    (ht : (∀ y, ¬P.rectB u .pos y) ∧ (∀ x, ¬P.rectA u .neg x)) :
    (pruneConst P).dag.nodes u = .const true := by
  classical
  change pruneNode P u = .const true
  unfold pruneNode
  have hf' : ¬ isFalseCompat P u := hnf
  have ht' : isTrueCompat P u := ht
  simp only [hf', ht', ↓reduceIte]

theorem pruneConst_nodes_eq_self {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size)
    (hnf : ¬((∀ x, ¬P.rectA u .pos x) ∧ (∀ y, ¬P.rectB u .neg y)))
    (hnt : ¬((∀ y, ¬P.rectB u .pos y) ∧ (∀ x, ¬P.rectA u .neg x))) :
    (pruneConst P).dag.nodes u = P.dag.nodes u := by
  classical
  change pruneNode P u = P.dag.nodes u
  unfold pruneNode
  have hf' : ¬ isFalseCompat P u := hnf
  have ht' : ¬ isTrueCompat P u := hnt
  simp only [hf', ht', ↓reduceIte]

/-- **`K_t` portal-tournament theorem (general form).** For any consistent `t`-portal KW DAG
protocol `P` computing `f` with decrease `≥ 3 * 2 ^ (t - 2)` along a monotone chain `X`, the
synthesized circuit `C := kwToCircuit P` forces `2 ≤ t`, `C.notCount = t`, and
`C.directNotDAG = completeDAG C.notCount`. -/
theorem kwToCircuit_directNotDAG_eq_completeDAG {n t size m : ℕ}
    {f : (Fin n → Bool) → Bool} (P : ConsistentKwProtocol n t size f) (X : MonoChain n m)
    (hdec : 3 * 2 ^ (t - 2) ≤ NotCircuit.decreaseOn f X) :
    let C := kwToCircuit P
    C.notCount = t ∧ 2 ≤ t ∧ C.directNotDAG = completeDAG C.notCount := by
  intro C
  have hcomp : ∀ x, C.evalWire x P.dag.root = f x := kwToCircuit_computes P
  have hle_t : C.notCount ≤ t := kwToCircuit_notCount_le P
  have htr : 3 * 2 ^ (t - 2) + 1 ≤ 1 + C.trChain X := by
    have := NotCircuit.decreaseOn_le_trChain C hcomp X
    omega
  have hcap : 1 + C.trChain X ≤ 2 ^ C.notCount :=
    le_trans (C.one_add_trChain_le_phiCap X) (by
      calc C.directNotDAG.phiCap
          ≤ (completeDAG C.notCount).phiCap :=
            TopoDAG.phiCap_mono fun j i h => decide_eq_true (C.directNotDAG.edge_lt j i h)
        _ = 2 ^ C.notCount := TopoDAG.phiCap_completeDAG C.notCount)
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · have : 2 ^ C.notCount ≤ 2 ^ 0 := Nat.pow_le_pow_right (by omega) hle_t
      simp only [Nat.zero_sub, pow_zero] at htr hcap this; omega
    · have : 2 ^ C.notCount ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle_t
      simp only [Nat.reduceSub, pow_zero, pow_one] at htr hcap this; omega
  have hcnt : C.notCount = t := by
    by_contra hne
    have hlt : C.notCount ≤ t - 1 := by omega
    have hpow : 2 ^ C.notCount ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) hlt
    have h2 : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by
      rcases t with _ | _ | s
      · omega
      · omega
      · have hs : s + 1 + 1 - 1 = (s + 1 + 1 - 2) + 1 := by omega
        rw [hs, pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (t - 2) := Nat.one_le_two_pow
    omega
  refine ⟨hcnt, ht2, NotCircuit.directNotDAG_eq_completeDAG_of_decrease C (by omega) hcomp X ?_⟩
  rwa [hcnt]

/-- **`K_t` surviving-portal tournament theorem for `pruneConst P`.** Specialization of
`kwToCircuit_directNotDAG_eq_completeDAG` to `pruneConst P`, where surviving portals are those
left unpruned by `pruneConst`. -/
theorem pruneConst_directNotDAG_eq_completeDAG {n t size m : ℕ}
    {f : (Fin n → Bool) → Bool} (P : ConsistentKwProtocol n t size f) (X : MonoChain n m)
    (hdec : 3 * 2 ^ (t - 2) ≤ NotCircuit.decreaseOn f X) :
    let C := kwToCircuit (pruneConst P)
    C.notCount = t ∧ 2 ≤ t ∧ C.directNotDAG = completeDAG C.notCount :=
  kwToCircuit_directNotDAG_eq_completeDAG (pruneConst P) X hdec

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

/-- **Same-`ν` zero-swap preservation.** In `circuitToKw C`, whenever `C.nu x = C.nu y`, every walk
starting at `(u, σ)` takes `0` swaps and terminates at starting polarity `σ` (in particular, at a
positive leaf when started at `.pos`). -/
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
    change (C.toUnpolDAG out).nodes u₀ = .swap p h at hnode
    have hg := toUnpolDAG_gate_spec C out u₀
    simp only [hnode, gateMatchesNode] at hg
    have hgate_p : C.notGate p = u₀ := hg.2
    have heq : C.evalWire x u₀ = C.evalWire y u₀ := by
      have hp := congrFun hnu p
      simp only [NotCircuit.nu, NotCircuit.evalNot, hgate_p] at hp
      exact hp
    have ha := hA.2
    have hb := hB.2
    cases σ₀ <;> simp only [Polarity.expected] at ha hb <;> rw [ha, hb] at heq <;> cases heq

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
    change (C.toUnpolDAG out).nodes u₀ = .orSplit c₁ c₂ at hnode
    have hg : C.gates u₀ = .or c₁ c₂ := by
      have hs := toUnpolDAG_gate_spec C out u₀
      simpa only [hnode, gateMatchesNode] using hs
    have hsub := ih hlist
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg, hsub, Bool.true_or]
  | @orRight u₀ _ c₁ c₂ _ _ _ hnode _ _ _ ih =>
    change (C.toUnpolDAG out).nodes u₀ = .orSplit c₁ c₂ at hnode
    have hg : C.gates u₀ = .or c₁ c₂ := by
      have hs := toUnpolDAG_gate_spec C out u₀
      simpa only [hnode, gateMatchesNode] using hs
    have hsub := ih hlist
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg, hsub, Bool.or_true]
  | @andLeft u₀ _ c₁ c₂ _ _ _ hnode _ _ _ ih =>
    change (C.toUnpolDAG out).nodes u₀ = .andSplit c₁ c₂ at hnode
    have hg : C.gates u₀ = .and c₁ c₂ := by
      have hs := toUnpolDAG_gate_spec C out u₀
      simpa only [hnode, gateMatchesNode] using hs
    have hsub := ih hlist
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg, hsub, Bool.true_or]
  | @andRight u₀ _ c₁ c₂ _ _ _ hnode _ _ _ ih =>
    change (C.toUnpolDAG out).nodes u₀ = .andSplit c₁ c₂ at hnode
    have hg : C.gates u₀ = .and c₁ c₂ := by
      have hs := toUnpolDAG_gate_spec C out u₀
      simpa only [hnode, gateMatchesNode] using hs
    have hsub := ih hlist
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hg, hsub, Bool.or_true]
  | @swap u₀ _ _ h _ _ _ hnode _ _ _ _ =>
    cases hlist
    change (C.toUnpolDAG out).nodes u₀ = .swap p h at hnode
    have hs := toUnpolDAG_gate_spec C out u₀
    simp only [hnode, gateMatchesNode] at hs
    rw [NotCircuit.reachMonBool_eq_match]; simp only [hs.1, hs.2, decide_true]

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
      change (C.toUnpolDAG out).nodes u₀ = .swap p h at hnode
      have hg := toUnpolDAG_gate_spec C out u₀
      simp only [hnode, gateMatchesNode] at hg
      rcases hg with ⟨hgate, hnp⟩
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

private def splitStep {n : ℕ} {α : Type*} (isAlice : Bool)
    (pA : BitString n → Bool) (pB : BitString n → Bool) (n₂ n₁ : Option α) :
    Cslib.Communication.Protocol (BitString n) (BitString n) (Option α) :=
  if isAlice then .alice pA (.output n₂) (.output n₁)
  else .bob pB (.output n₂) (.output n₁)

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
  let mkNext (c : Fin u.val) (τ : Polarity) : Option (Fin j ⊕ Fin n) :=
    some (.inl ⟨2 * c.val + polarityBit τ, bitIdx_lt (hu ▸ c.isLt) τ⟩)
  match P.dag.nodes u with
  | .leaf i => guard (.output (some (.inr i)))
  | .const _ => .output none
  | .swap _ h => guard (.output (mkNext h σ.flip))
  | .orSplit c₁ c₂ =>
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    guard (splitStep (σ == .pos)
      (fun x => decide (P.rectA u₁ σ x)) (fun y => decide (P.rectB u₁ σ y))
      (mkNext c₂ σ) (mkNext c₁ σ))
  | .andSplit c₁ c₂ =>
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    guard (splitStep (σ == .neg)
      (fun x => decide (P.rectA u₁ σ x)) (fun y => decide (P.rectB u₁ σ y))
      (mkNext c₂ σ) (mkNext c₁ σ))

/-- Compile a `ConsistentKwProtocol` with `size` unpolarized vertices into a canonical
`Cslib.Communication.DagProtocol` with `2 * size` inner nodes indexed by `2 * u + polarityBit σ`,
solving `Cslib.Communication.DiffersAt` on `{x | f x = true} × {y | f y = false}`. -/
noncomputable def ConsistentKwProtocol.toDagProtocol {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) :
    Cslib.Communication.DagProtocol (BitString n) (BitString n) (Fin n) (2 * size) where
  step j :=
    toDagStep P j ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ rfl (bitPolarity (j.val % 2))
  root := .inl ⟨2 * P.dag.root.val, by omega⟩

private theorem run_splitStep_ne_none {n : ℕ} {α : Type*} (isAlice : Bool)
    (pA : BitString n → Bool) (pB : BitString n → Bool) (v₂ v₁ : α)
    (x y : BitString n) :
    (splitStep isAlice pA pB (some v₂) (some v₁)).run x y ≠ none := by
  unfold splitStep
  split_ifs with his
  · simp only [Cslib.Communication.Protocol.run_alice, Cslib.Communication.Protocol.run_output]
    cases pA x <;> simp
  · simp only [Cslib.Communication.Protocol.run_bob, Cslib.Communication.Protocol.run_output]
    cases pB y <;> simp

private theorem run_guard_ne_none {X Y α : Type*} (pA : X → Bool) (pB : Y → Bool)
    (body : Cslib.Communication.Protocol X Y (Option α)) (x : X) (y : Y) :
    (Cslib.Communication.Protocol.alice pA (.output none)
      (.bob pB (.output none) body)).run x y ≠ none ↔
      pA x = true ∧ pB y = true ∧ body.run x y ≠ none := by
  simp only [Cslib.Communication.Protocol.run_alice, Cslib.Communication.Protocol.run_bob,
    Cslib.Communication.Protocol.run_output]
  cases ha : pA x <;> cases hb : pB y <;> simp

private theorem run_guard_eq_some {X Y α : Type*} (pA : X → Bool) (pB : Y → Bool)
    (body : Cslib.Communication.Protocol X Y (Option α)) (x : X) (y : Y) (s : α) :
    (Cslib.Communication.Protocol.alice pA (.output none)
      (.bob pB (.output none) body)).run x y = some s ↔
      pA x = true ∧ pB y = true ∧ body.run x y = some s := by
  simp only [Cslib.Communication.Protocol.run_alice, Cslib.Communication.Protocol.run_bob,
    Cslib.Communication.Protocol.run_output]
  cases ha : pA x <;> cases hb : pB y <;> simp

private theorem toDagStep_run_ne_none {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (u : Fin size)
    (hu : u.val = j.val / 2) (σ : Polarity) (x y : BitString n) :
    (toDagStep P j u hu σ).run x y ≠ none ↔ P.rectA u σ x ∧ P.rectB u σ y := by
  unfold toDagStep
  cases hn : P.dag.nodes u with
  | leaf _ | swap _ _ =>
    dsimp only; rw [run_guard_ne_none]
    simp only [decide_eq_true_eq, Cslib.Communication.Protocol.run_output, ne_eq, reduceCtorEq,
      not_false_eq_true, and_true]
  | const c =>
    have hc := P.const_valid u c hn
    simp only [Cslib.Communication.Protocol.run_output, ne_eq, not_true_eq_false, false_iff,
      not_and]
    intro ha hb
    cases c <;> cases σ
    · exact hc.1 x ha
    · exact hc.2 y hb
    · exact hc.1 y hb
    · exact hc.2 x ha
  | orSplit c₁ c₂ | andSplit c₁ c₂ =>
    dsimp only; rw [run_guard_ne_none]
    simp only [decide_eq_true_eq, ne_eq, run_splitStep_ne_none, not_false_eq_true, and_true]

private theorem toDagProtocol_consistent_iff {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (x y : BitString n) :
    P.toDagProtocol.Consistent Cslib.Communication.DiffersAt (.inl j) x y ↔
      P.rectA ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ (bitPolarity (j.val % 2)) x ∧
      P.rectB ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ (bitPolarity (j.val % 2)) y :=
  toDagStep_run_ne_none P j ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ rfl
    (bitPolarity (j.val % 2)) x y

private theorem toDagProtocol_consistent_inl_mk {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (x y : BitString n)
    (v : ℕ) (hv : v < size) (τ : Polarity) (hlt : 2 * v + polarityBit τ < j.val)
    (ha : P.rectA ⟨v, hv⟩ τ x) (hb : P.rectB ⟨v, hv⟩ τ y) :
    P.toDagProtocol.Consistent Cslib.Communication.DiffersAt
      (Cslib.Communication.DagProtocol.node j (.inl ⟨2 * v + polarityBit τ, hlt⟩)) x y := by
  rw [Cslib.Communication.DagProtocol.node_inl, toDagProtocol_consistent_iff]
  have hd : (⟨(2 * v + polarityBit τ) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin size) =
      ⟨v, hv⟩ := Fin.ext (by cases τ <;> simp only [polarityBit] <;> omega)
  have hm : bitPolarity ((2 * v + polarityBit τ) % 2) = τ := by
    cases τ <;> simp only [polarityBit, bitPolarity, Nat.mul_add_mod] <;> decide
  simpa only [Fin.val_castLE, hd, hm] using And.intro ha hb

private theorem toDagStep_split_solves {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (x y : BitString n)
    (s : Fin j ⊕ Fin n) (isAlice : Bool) (pA : BitString n → Bool) (pB : BitString n → Bool)
    (c₁ c₂ : ℕ) (h₁ : c₁ < size) (h₂ : c₂ < size) (τ : Polarity)
    (hlt₁ : 2 * c₁ + polarityBit τ < j.val) (hlt₂ : 2 * c₂ + polarityBit τ < j.val)
    (hs : (splitStep isAlice pA pB
      (some (.inl ⟨2 * c₂ + polarityBit τ, hlt₂⟩))
      (some (.inl ⟨2 * c₁ + polarityBit τ, hlt₁⟩))).run x y = some s)
    (ht : (if isAlice then pA x else pB y) = true → P.rectA ⟨c₁, h₁⟩ τ x ∧ P.rectB ⟨c₁, h₁⟩ τ y)
    (hf : (if isAlice then pA x else pB y) = false → P.rectA ⟨c₂, h₂⟩ τ x ∧ P.rectB ⟨c₂, h₂⟩ τ y) :
    P.toDagProtocol.Consistent Cslib.Communication.DiffersAt
      (Cslib.Communication.DagProtocol.node j s) x y := by
  unfold splitStep at hs
  cases isAlice
  · simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Communication.Protocol.run_bob,
      Cslib.Communication.Protocol.run_output] at hs
    cases hb : pB y
    · simp only [hb, Bool.cond_false, Option.some.injEq] at hs; subst hs
      exact toDagProtocol_consistent_inl_mk P j x y c₂ h₂ τ hlt₂ (hf hb).1 (hf hb).2
    · simp only [hb, Bool.cond_true, Option.some.injEq] at hs; subst hs
      exact toDagProtocol_consistent_inl_mk P j x y c₁ h₁ τ hlt₁ (ht hb).1 (ht hb).2
  · simp only [↓reduceIte, Cslib.Communication.Protocol.run_alice,
      Cslib.Communication.Protocol.run_output] at hs
    cases ha : pA x
    · simp only [ha, Bool.cond_false, Option.some.injEq] at hs; subst hs
      exact toDagProtocol_consistent_inl_mk P j x y c₂ h₂ τ hlt₂ (hf ha).1 (hf ha).2
    · simp only [ha, Bool.cond_true, Option.some.injEq] at hs; subst hs
      exact toDagProtocol_consistent_inl_mk P j x y c₁ h₁ τ hlt₁ (ht ha).1 (ht ha).2

open Classical in
private theorem toDagStep_solves {n t size : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t size f) (j : Fin (2 * size)) (u : Fin size)
    (hu : u.val = j.val / 2) (σ : Polarity) (x y : BitString n) (s : Fin j ⊕ Fin n)
    (hs : (toDagStep P j u hu σ).run x y = some s) :
    P.toDagProtocol.Consistent Cslib.Communication.DiffersAt
      (Cslib.Communication.DagProtocol.node j s) x y := by
  unfold toDagStep at hs
  cases hn : P.dag.nodes u with
  | const c =>
    rw [hn] at hs; simp only [Cslib.Communication.Protocol.run_output, reduceCtorEq] at hs
  | leaf i =>
    rw [hn] at hs; dsimp only at hs; rw [run_guard_eq_some] at hs
    rcases hs with ⟨ha, hb, hs⟩
    have ha' := @of_decide_eq_true _ _ ha; have hb' := @of_decide_eq_true _ _ hb
    simp only [Cslib.Communication.Protocol.run_output, Option.some.injEq] at hs; subst hs
    rw [Cslib.Communication.DagProtocol.node_inr, Cslib.Communication.DagProtocol.consistent_inr]
    rcases P.leaf_valid u i hn with ⟨h1, h2, h3, h4⟩
    cases σ
    · change x i ≠ y i; rw [h1 x ha', h2 y hb']; decide
    · change x i ≠ y i; rw [h3 x ha', h4 y hb']; decide
  | swap p h =>
    rw [hn] at hs; dsimp only at hs; rw [run_guard_eq_some] at hs
    rcases hs with ⟨ha, hb, hs⟩
    have ha' := @of_decide_eq_true _ _ ha; have hb' := @of_decide_eq_true _ _ hb
    simp only [Cslib.Communication.Protocol.run_output, Option.some.injEq] at hs; subst hs
    have hsw := P.swap_valid u p h hn σ
    exact toDagProtocol_consistent_inl_mk P j x y h.val (Nat.lt_trans h.isLt u.isLt) σ.flip _
      ((hsw.1 x).mp ha') ((hsw.2 y).mp hb')
  | orSplit c₁ c₂ =>
    rcases P.orSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
    rw [hn] at hs; dsimp only at hs; rw [run_guard_eq_some] at hs
    rcases hs with ⟨ha, hb, hs⟩
    have ha' := @of_decide_eq_true _ _ ha; have hb' := @of_decide_eq_true _ _ hb
    cases σ
    · exact toDagStep_split_solves P j x y s true _ _ c₁.val c₂.val _ _ .pos _ _ hs
        (fun ht => ⟨@of_decide_eq_true _ _ ht, (h2 y hb').1⟩)
        (fun hf => ⟨(h1 x ha').resolve_left (@of_decide_eq_false _ _ hf), (h2 y hb').2⟩)
    · exact toDagStep_split_solves P j x y s false _ _ c₁.val c₂.val _ _ .neg _ _ hs
        (fun ht => ⟨(h3 x ha').1, @of_decide_eq_true _ _ ht⟩)
        (fun hf => ⟨(h3 x ha').2, (h4 y hb').resolve_left (@of_decide_eq_false _ _ hf)⟩)
  | andSplit c₁ c₂ =>
    rcases P.andSplit_valid u c₁ c₂ hn with ⟨h1, h2, h3, h4⟩
    rw [hn] at hs; dsimp only at hs; rw [run_guard_eq_some] at hs
    rcases hs with ⟨ha, hb, hs⟩
    have ha' := @of_decide_eq_true _ _ ha; have hb' := @of_decide_eq_true _ _ hb
    cases σ
    · exact toDagStep_split_solves P j x y s false _ _ c₁.val c₂.val _ _ .pos _ _ hs
        (fun ht => ⟨(h1 x ha').1, @of_decide_eq_true _ _ ht⟩)
        (fun hf => ⟨(h1 x ha').2, (h2 y hb').resolve_left (@of_decide_eq_false _ _ hf)⟩)
    · exact toDagStep_split_solves P j x y s true _ _ c₁.val c₂.val _ _ .neg _ _ hs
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

end Cslib.Circuits.Boolean.KtTournament
