/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic

/-!
# Consistent `t`-NOT polarity-swap Karchmer–Wigderson DAG protocols

This module formalizes the **paired-polarity extension** of the Karchmer–Wigderson and dag-like
communication protocol framework (background: [KarchmerWigderson1988], §2 on formula depth vs. tree
communication; [Krajicek1997], author preprint §2 on dag-like protocols; [Pudlak2010], §3 on
restricted PLS protocols; [Sokolov2017ECCC], §3 on fixed-graph dag-like protocols). Those
background sources use different protocol models and resource conventions; here we define
consistent `t`-portal polarity-swap Karchmer–Wigderson (KW) DAG protocols over an underlying
unpolarized topological DAG `UnpolDAG`, backed by `KtTournament.Basic`'s `Gate` table and a
separate injective portal map from positions in its `NotCircuit.notGate` enumeration into `Fin t`.
Every topological vertex `u` is paired into dual positive/negative copies `(u, pos)` and `(u, neg)`
with binary dual splits (`or`, `and`), compatible both-polarity constant rules, and polarity-swap
portals (`not`) enforcing equality on each rectangle side. No `CslibFrontierResults/` inventory
claim is asserted here.

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.Polarity`: protocol polarity (`pos` or `neg`) with
  `Polarity.flip`.
* `Cslib.Circuits.Boolean.KtTournament.UnpolDAG`: underlying unpolarized topological `Gate` DAG with
  an injective portal embedding from positions in its `NotCircuit.notGate` enumeration into `Fin t`.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol`: consistent `t`-portal polarity-swap
  KW DAG protocol with dual Alice/Bob splits, compatible both-polarity constant rules, and
  polarity-swap negation portals.
* `Cslib.Circuits.Boolean.KtTournament.circuitToKw`: forward compiler from a `NotCircuit` and a
  selected output wire `out` computing `f` (not assuming `C` has only one output) to
  `ConsistentKwProtocol`.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit`: converse unpolarized-DAG synthesizer from
  `ConsistentKwProtocol` to `NotCircuit`.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_evalWire_sound`: simultaneous both-polarity
  soundness invariant of `kwToCircuit`.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_computes`: synthesized circuit computes `f`
  identically.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_notCount_le`: synthesized circuit uses at most
  `t` negation gates.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol.disjoint_A`,
  `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol.disjoint_B`: pairwise disjointness of
  opposite-polarity Alice and Bob rectangles, derived from synthesis soundness.

## Interface lemmas

* `Cslib.Circuits.Boolean.KtTournament.circuitToKw_root`,
  `Cslib.Circuits.Boolean.KtTournament.circuitToKw_portalOf_val`,
  `Cslib.Circuits.Boolean.KtTournament.circuitToKw_rectA_iff`,
  `Cslib.Circuits.Boolean.KtTournament.circuitToKw_rectB_iff`,
  `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_circuitToKw_gates`: specification equations for
  the opaque forward compiler `circuitToKw`, identifying its designated root, canonical identity
  portal assignment, rectangle predicates, and one-way gate-table round-trip (not a bijection on
  `ConsistentKwProtocol`, since `circuitToKw (kwToCircuit P)` need not preserve `P`'s rectangles).

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth* (STOC 1988)][KarchmerWigderson1988]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic* (author preprint §2)][Krajicek1997]
* [P. Pudlák, *On extracting computations from propositional proofs (a survey)* (FSTTCS
  2010)][Pudlak2010]
* [D. Sokolov, *Dag-like communication and its applications* (ECCC TR16-202 rev. 1, May
  2017)][Sokolov2017ECCC]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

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
  cases σ
  · rfl
  · rfl

/-- Underlying finite rooted unpolarized topological DAG `U` backed by `Gate`, together with a
separate injective portal assignment from positions in the topological `NotCircuit.notGate`
enumeration of its negation gates into `Fin t`. -/
structure UnpolDAG (n t size : ℕ) where
  /-- Gate specification at each topological index `k : Fin size`. -/
  gates : (k : Fin size) → Gate n k.val
  /-- Designated root wire index of `U` (need not be a sink; may have parents in `gates`). -/
  root : Fin size
  /-- Injective portal assignment taking positions `p : Fin (NotCircuit.notCount ⟨gates, [root]⟩)`
  in the topological `NotCircuit.notGate` enumeration of negation gates to portal labels in
  `Fin t`. -/
  portalOf : Fin (NotCircuit.notCount ⟨gates, [root]⟩) ↪ Fin t

/-- Underlying single-output `NotCircuit` carried by an `UnpolDAG`. -/
@[expose] def UnpolDAG.toCircuit {n t size : ℕ} (U : UnpolDAG n t size) : NotCircuit n size :=
  ⟨U.gates, [U.root]⟩

/-! ### Consistent `t`-portal polarity-swap KW DAG protocols -/

/-- **Consistent `t`-portal polarity-swap Karchmer–Wigderson DAG protocol** for `f` over an
underlying unpolarized topological DAG `dag`.

Each topological vertex `u` is paired into dual positive/negative copies `(u, pos)` and `(u, neg)`
with binary splits (`or`, `and`), compatible both-polarity constant rules, and negation-gate
polarity swaps (`not`). Pairwise rectangle disjointness (`disjoint_A` and `disjoint_B`) follows
from synthesis soundness. -/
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
  /-- Input leaf validity at both polarities. -/
  input_valid : ∀ (u : Fin size) (i : Fin n), dag.gates u = .input i →
    (∀ x, rectA u .pos x → x i = true) ∧
    (∀ y, rectB u .pos y → y i = false) ∧
    (∀ x, rectA u .neg x → x i = false) ∧
    (∀ y, rectB u .neg y → y i = true)
  /-- Both-polarity constant/empty compatibility (`c = false` empties `A⁺, B⁻`; `c = true` empties
  `B⁺, A⁻`). -/
  const_valid : ∀ (u : Fin size) (c : Bool), dag.gates u = .const c →
    match c with
    | false => (∀ x, ¬rectA u .pos x) ∧ (∀ y, ¬rectB u .neg y)
    | true => (∀ y, ¬rectB u .pos y) ∧ (∀ x, ¬rectA u .neg x)
  /-- Dual `or` split rule: Alice-split at `pos`, Bob-split at `neg`. -/
  or_valid : ∀ (u : Fin size) (c₁ c₂ : Fin u.val), dag.gates u = .or c₁ c₂ →
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    let u₂ : Fin size := ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩
    (∀ x, rectA u .pos x → rectA u₁ .pos x ∨ rectA u₂ .pos x) ∧
    (∀ y, rectB u .pos y → rectB u₁ .pos y ∧ rectB u₂ .pos y) ∧
    (∀ x, rectA u .neg x → rectA u₁ .neg x ∧ rectA u₂ .neg x) ∧
    (∀ y, rectB u .neg y → rectB u₁ .neg y ∨ rectB u₂ .neg y)
  /-- Dual `and` split rule: Bob-split at `pos`, Alice-split at `neg`. -/
  and_valid : ∀ (u : Fin size) (c₁ c₂ : Fin u.val), dag.gates u = .and c₁ c₂ →
    let u₁ : Fin size := ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩
    let u₂ : Fin size := ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩
    (∀ x, rectA u .pos x → rectA u₁ .pos x ∧ rectA u₂ .pos x) ∧
    (∀ y, rectB u .pos y → rectB u₁ .pos y ∨ rectB u₂ .pos y) ∧
    (∀ x, rectA u .neg x → rectA u₁ .neg x ∨ rectA u₂ .neg x) ∧
    (∀ y, rectB u .neg y → rectB u₁ .neg y ∧ rectB u₂ .neg y)
  /-- Negation portal swap rule: equality on each side of the rectangle, `A^σ_u = A^{σ.flip}_h`
  and `B^σ_u = B^{σ.flip}_h` (stronger than equality of Cartesian products `A × B`, which would
  allow unequal sides when the other factor is empty). -/
  not_valid : ∀ (u : Fin size) (h : Fin u.val), dag.gates u = .not h →
    let uh : Fin size := ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩
    ∀ σ, (∀ x, rectA u σ x ↔ rectA uh σ.flip x) ∧ (∀ y, rectB u σ y ↔ rectB uh σ.flip y)

/-! ### Gate-level evaluation helpers -/

private theorem evalWire_of_input {n size : ℕ} (C : NotCircuit n size) {u : Fin size}
    {i : Fin n} (hg : C.gates u = .input i) (x : Fin n → Bool) :
    C.evalWire x u = x i := by
  rw [C.evalWire_eq_match, hg]

private theorem evalWire_of_const {n size : ℕ} (C : NotCircuit n size) {u : Fin size}
    {c : Bool} (hg : C.gates u = .const c) (x : Fin n → Bool) :
    C.evalWire x u = c := by
  rw [C.evalWire_eq_match, hg]

private theorem evalWire_of_or {n size : ℕ} (C : NotCircuit n size) {u : Fin size}
    {c₁ c₂ : Fin u.val} (hg : C.gates u = .or c₁ c₂) (x : Fin n → Bool) :
    C.evalWire x u =
      (C.evalWire x ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ ||
        C.evalWire x ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩) := by
  rw [C.evalWire_eq_match, hg]

private theorem evalWire_of_and {n size : ℕ} (C : NotCircuit n size) {u : Fin size}
    {c₁ c₂ : Fin u.val} (hg : C.gates u = .and c₁ c₂) (x : Fin n → Bool) :
    C.evalWire x u =
      (C.evalWire x ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ &&
        C.evalWire x ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩) := by
  rw [C.evalWire_eq_match, hg]

private theorem evalWire_of_not {n size : ℕ} (C : NotCircuit n size) {u : Fin size}
    {h : Fin u.val} (hg : C.gates u = .not h) (x : Fin n → Bool) :
    C.evalWire x u = !C.evalWire x ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ := by
  rw [C.evalWire_eq_match, hg]

/-! ### Forward compiler `circuitToKw` -/

private def Polarity.expected (isAlice : Bool) : Polarity → Bool
  | .pos => isAlice
  | .neg => !isAlice

private theorem Polarity.expected_flip (isAlice : Bool) (σ : Polarity) :
    σ.flip.expected isAlice = !σ.expected isAlice := by
  cases σ
  · cases isAlice
    · rfl
    · rfl
  · cases isAlice
    · rfl
    · rfl

private theorem circuitToKw_input_valid {n size : ℕ} (C : NotCircuit n size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (i : Fin n) (hg : C.gates u = .input i) :
    (∀ x, f x = true ∧ C.evalWire x u = Polarity.expected true .pos → x i = true) ∧
    (∀ y, f y = false ∧ C.evalWire y u = Polarity.expected false .pos → y i = false) ∧
    (∀ x, f x = true ∧ C.evalWire x u = Polarity.expected true .neg → x i = false) ∧
    (∀ y, f y = false ∧ C.evalWire y u = Polarity.expected false .neg → y i = true) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · rw [← evalWire_of_input C hg x]
    exact hx.2
  · rw [← evalWire_of_input C hg y]
    exact hy.2
  · rw [← evalWire_of_input C hg x]
    exact hx.2
  · rw [← evalWire_of_input C hg y]
    exact hy.2

private theorem circuitToKw_const_valid {n size : ℕ} (C : NotCircuit n size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (c : Bool) :
    C.gates u = .const c →
    match c with
    | false =>
      (∀ x, ¬(f x = true ∧ C.evalWire x u = Polarity.expected true .pos)) ∧
      (∀ y, ¬(f y = false ∧ C.evalWire y u = Polarity.expected false .neg))
    | true =>
      (∀ y, ¬(f y = false ∧ C.evalWire y u = Polarity.expected false .pos)) ∧
      (∀ x, ¬(f x = true ∧ C.evalWire x u = Polarity.expected true .neg)) := by
  intro hg
  cases c
  · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h := hx.2
      rw [evalWire_of_const C hg x] at h
      exact Bool.noConfusion h
    · have h := hy.2
      rw [evalWire_of_const C hg y] at h
      exact Bool.noConfusion h
  · refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · have h := hy.2
      rw [evalWire_of_const C hg y] at h
      exact Bool.noConfusion h
    · have h := hx.2
      rw [evalWire_of_const C hg x] at h
      exact Bool.noConfusion h

private theorem circuitToKw_or_valid {n size : ℕ} (C : NotCircuit n size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (c₁ c₂ : Fin u.val)
    (hg : C.gates u = .or c₁ c₂) :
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
  refine ⟨fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_,
    fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_⟩
  · rw [evalWire_of_or C hg x] at hx
    rcases Bool.or_eq_true_iff.mp hx with h1 | h2
    · exact Or.inl ⟨hfx, h1⟩
    · exact Or.inr ⟨hfx, h2⟩
  · rw [evalWire_of_or C hg y] at hy
    rcases Bool.or_eq_false_iff.mp hy with ⟨h1, h2⟩
    exact ⟨⟨hfy, h1⟩, ⟨hfy, h2⟩⟩
  · rw [evalWire_of_or C hg x] at hx
    rcases Bool.or_eq_false_iff.mp hx with ⟨h1, h2⟩
    exact ⟨⟨hfx, h1⟩, ⟨hfx, h2⟩⟩
  · rw [evalWire_of_or C hg y] at hy
    rcases Bool.or_eq_true_iff.mp hy with h1 | h2
    · exact Or.inl ⟨hfy, h1⟩
    · exact Or.inr ⟨hfy, h2⟩

private theorem circuitToKw_and_valid {n size : ℕ} (C : NotCircuit n size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (c₁ c₂ : Fin u.val)
    (hg : C.gates u = .and c₁ c₂) :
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
  refine ⟨fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_,
    fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_⟩
  · rw [evalWire_of_and C hg x] at hx
    rcases Bool.and_eq_true_iff.mp hx with ⟨h1, h2⟩
    exact ⟨⟨hfx, h1⟩, ⟨hfx, h2⟩⟩
  · rw [evalWire_of_and C hg y] at hy
    rcases Bool.and_eq_false_iff.mp hy with h1 | h2
    · exact Or.inl ⟨hfy, h1⟩
    · exact Or.inr ⟨hfy, h2⟩
  · rw [evalWire_of_and C hg x] at hx
    rcases Bool.and_eq_false_iff.mp hx with h1 | h2
    · exact Or.inl ⟨hfx, h1⟩
    · exact Or.inr ⟨hfx, h2⟩
  · rw [evalWire_of_and C hg y] at hy
    rcases Bool.and_eq_true_iff.mp hy with ⟨h1, h2⟩
    exact ⟨⟨hfy, h1⟩, ⟨hfy, h2⟩⟩

private theorem circuitToKw_not_valid {n size : ℕ} (C : NotCircuit n size)
    (f : (Fin n → Bool) → Bool) (u : Fin size) (h : Fin u.val) (hg : C.gates u = .not h) :
    ∀ σ : Polarity,
      (∀ x, (f x = true ∧ C.evalWire x u = σ.expected true) ↔
        (f x = true ∧
          C.evalWire x ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ = σ.flip.expected true)) ∧
      (∀ y, (f y = false ∧ C.evalWire y u = σ.expected false) ↔
        (f y = false ∧
          C.evalWire y ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ = σ.flip.expected false)) := by
  intro σ
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [evalWire_of_not C hg x, Polarity.expected_flip, Bool.not_eq_eq_eq_not]
  · rw [evalWire_of_not C hg y, Polarity.expected_flip, Bool.not_eq_eq_eq_not]

/-- **Forward KW compiler.** Compiles a `NotCircuit` `C` and selected output wire `out` computing
`f` (not assuming `C` has only one output) into a consistent `C.notCount`-portal polarity-swap
KW DAG protocol over `C`'s gate table rooted at `out`. -/
def circuitToKw {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x) :
    ConsistentKwProtocol n C.notCount size f where
  dag :=
    { gates := C.gates
      root := out
      portalOf := ⟨id, fun _ _ h => h⟩ }
  rectA u σ x := f x = true ∧ C.evalWire x u = σ.expected true
  rectB u σ y := f y = false ∧ C.evalWire y u = σ.expected false
  rectA_sub _ _ _ h := h.1
  rectB_sub _ _ _ h := h.1
  root_cover_A x hx := ⟨hx, (hcomp x).trans hx⟩
  root_cover_B y hy := ⟨hy, (hcomp y).trans hy⟩
  input_valid u i hg := circuitToKw_input_valid C f u i hg
  const_valid u c hg := circuitToKw_const_valid C f u c hg
  or_valid u c₁ c₂ hg := circuitToKw_or_valid C f u c₁ c₂ hg
  and_valid u c₁ c₂ hg := circuitToKw_and_valid C f u c₁ c₂ hg
  not_valid u h hg := circuitToKw_not_valid C f u h hg

/-- Designated root wire of `circuitToKw C out f hcomp`. -/
@[simp]
theorem circuitToKw_root {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x) :
    (circuitToKw C out f hcomp).dag.root = out := by
  rfl

/-- Canonical identity portal assignment of `circuitToKw C out f hcomp`: each position `p` in the
topological `NotCircuit.notGate` enumeration receives portal `p.val` in `Fin C.notCount`. -/
@[simp]
theorem circuitToKw_portalOf_val {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x)
    (p : Fin (circuitToKw C out f hcomp).dag.toCircuit.notCount) :
    ((circuitToKw C out f hcomp).dag.portalOf p).val = p.val := by
  rfl

theorem circuitToKw_rectA_iff {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x)
    (u : Fin size) (σ : Polarity) (x : Fin n → Bool) :
    (circuitToKw C out f hcomp).rectA u σ x ↔
      f x = true ∧ C.evalWire x u = (match σ with | .pos => true | .neg => false) := by
  cases σ
  · rfl
  · rfl

theorem circuitToKw_rectB_iff {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x)
    (u : Fin size) (σ : Polarity) (y : Fin n → Bool) :
    (circuitToKw C out f hcomp).rectB u σ y ↔
      f y = false ∧ C.evalWire y u = (match σ with | .pos => false | .neg => true) := by
  cases σ
  · rfl
  · rfl

/-! ### Converse synthesizer `kwToCircuit` -/

/-- **Converse KW synthesizer.** Extracts the underlying single-output `NotCircuit` from `P.dag`. -/
@[expose] def kwToCircuit {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) : NotCircuit n size :=
  P.dag.toCircuit

theorem kwToCircuit_notCount_le {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) :
    (kwToCircuit P).notCount ≤ t := by
  calc (kwToCircuit P).notCount
      = Fintype.card (Fin (kwToCircuit P).notCount) := (Fintype.card_fin _).symm
    _ ≤ Fintype.card (Fin t) := Fintype.card_le_of_embedding P.dag.portalOf
    _ = t := Fintype.card_fin t

private theorem sound_or_step {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) {u : Fin size} {c₁ c₂ : Fin u.val}
    (hg : P.dag.gates u = .or c₁ c₂)
    (ih₁ : ∀ σ : Polarity,
      (∀ x, P.rectA ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ σ x →
        (kwToCircuit P).evalWire x ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ = σ.expected true) ∧
      (∀ y, P.rectB ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ σ y →
        (kwToCircuit P).evalWire y ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ = σ.expected false))
    (ih₂ : ∀ σ : Polarity,
      (∀ x, P.rectA ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ σ x →
        (kwToCircuit P).evalWire x ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ = σ.expected true) ∧
      (∀ y, P.rectB ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ σ y →
        (kwToCircuit P).evalWire y ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ = σ.expected false))
    (σ : Polarity) :
    (∀ x, P.rectA u σ x → (kwToCircuit P).evalWire x u = σ.expected true) ∧
    (∀ y, P.rectB u σ y → (kwToCircuit P).evalWire y u = σ.expected false) := by
  rcases P.or_valid u c₁ c₂ hg with ⟨hA_pos, hB_pos, hA_neg, hB_neg⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [evalWire_of_or (kwToCircuit P) hg x]
    cases σ
    · exact Bool.or_eq_true_iff.mpr ((hA_pos x hx).imp ((ih₁ .pos).1 x) ((ih₂ .pos).1 x))
    · exact Bool.or_eq_false_iff.mpr
        ⟨(ih₁ .neg).1 x (hA_neg x hx).1, (ih₂ .neg).1 x (hA_neg x hx).2⟩
  · rw [evalWire_of_or (kwToCircuit P) hg y]
    cases σ
    · exact Bool.or_eq_false_iff.mpr
        ⟨(ih₁ .pos).2 y (hB_pos y hy).1, (ih₂ .pos).2 y (hB_pos y hy).2⟩
    · exact Bool.or_eq_true_iff.mpr ((hB_neg y hy).imp ((ih₁ .neg).2 y) ((ih₂ .neg).2 y))

private theorem sound_and_step {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) {u : Fin size} {c₁ c₂ : Fin u.val}
    (hg : P.dag.gates u = .and c₁ c₂)
    (ih₁ : ∀ σ : Polarity,
      (∀ x, P.rectA ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ σ x →
        (kwToCircuit P).evalWire x ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ = σ.expected true) ∧
      (∀ y, P.rectB ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ σ y →
        (kwToCircuit P).evalWire y ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ = σ.expected false))
    (ih₂ : ∀ σ : Polarity,
      (∀ x, P.rectA ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ σ x →
        (kwToCircuit P).evalWire x ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ = σ.expected true) ∧
      (∀ y, P.rectB ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ σ y →
        (kwToCircuit P).evalWire y ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ = σ.expected false))
    (σ : Polarity) :
    (∀ x, P.rectA u σ x → (kwToCircuit P).evalWire x u = σ.expected true) ∧
    (∀ y, P.rectB u σ y → (kwToCircuit P).evalWire y u = σ.expected false) := by
  rcases P.and_valid u c₁ c₂ hg with ⟨hA_pos, hB_pos, hA_neg, hB_neg⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [evalWire_of_and (kwToCircuit P) hg x]
    cases σ
    · exact Bool.and_eq_true_iff.mpr
        ⟨(ih₁ .pos).1 x (hA_pos x hx).1, (ih₂ .pos).1 x (hA_pos x hx).2⟩
    · exact Bool.and_eq_false_iff.mpr ((hA_neg x hx).imp ((ih₁ .neg).1 x) ((ih₂ .neg).1 x))
  · rw [evalWire_of_and (kwToCircuit P) hg y]
    cases σ
    · exact Bool.and_eq_false_iff.mpr ((hB_pos y hy).imp ((ih₁ .pos).2 y) ((ih₂ .pos).2 y))
    · exact Bool.and_eq_true_iff.mpr
        ⟨(ih₁ .neg).2 y (hB_neg y hy).1, (ih₂ .neg).2 y (hB_neg y hy).2⟩

private theorem kwToCircuit_evalWire_sound_aux {n t size : ℕ} {f : (Fin n → Bool) → Bool}
    (P : ConsistentKwProtocol n t size f) (u : Fin size) :
    ∀ σ : Polarity,
      (∀ x, P.rectA u σ x → (kwToCircuit P).evalWire x u = σ.expected true) ∧
      (∀ y, P.rectB u σ y → (kwToCircuit P).evalWire y u = σ.expected false) := by
  induction hk : u.val using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    subst hk
    cases hg : P.dag.gates u with
    | input i =>
      rcases P.input_valid u i hg with ⟨h1, h2, h3, h4⟩
      intro σ
      cases σ
      · exact ⟨fun x hx => (evalWire_of_input (kwToCircuit P) hg x).trans (h1 x hx),
          fun y hy => (evalWire_of_input (kwToCircuit P) hg y).trans (h2 y hy)⟩
      · exact ⟨fun x hx => (evalWire_of_input (kwToCircuit P) hg x).trans (h3 x hx),
          fun y hy => (evalWire_of_input (kwToCircuit P) hg y).trans (h4 y hy)⟩
    | const c =>
      have hc := P.const_valid u c hg
      intro σ
      cases c
      · cases σ
        · exact ⟨fun x hx => absurd hx (hc.1 x),
            fun y _ => evalWire_of_const (kwToCircuit P) hg y⟩
        · exact ⟨fun x _ => evalWire_of_const (kwToCircuit P) hg x,
            fun y hy => absurd hy (hc.2 y)⟩
      · cases σ
        · exact ⟨fun x _ => evalWire_of_const (kwToCircuit P) hg x,
            fun y hy => absurd hy (hc.1 y)⟩
        · exact ⟨fun x hx => absurd hx (hc.2 x),
            fun y _ => evalWire_of_const (kwToCircuit P) hg y⟩
    | or c₁ c₂ =>
      exact sound_or_step P hg
        (ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ rfl)
        (ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ rfl)
    | and c₁ c₂ =>
      exact sound_and_step P hg
        (ih c₁.val c₁.isLt ⟨c₁.val, Nat.lt_trans c₁.isLt u.isLt⟩ rfl)
        (ih c₂.val c₂.isLt ⟨c₂.val, Nat.lt_trans c₂.isLt u.isLt⟩ rfl)
    | not h =>
      have ihh := ih h.val h.isLt ⟨h.val, Nat.lt_trans h.isLt u.isLt⟩ rfl
      intro σ
      have hsp := P.not_valid u h hg σ
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · rw [evalWire_of_not (kwToCircuit P) hg x]
        rw [(ihh σ.flip).1 x ((hsp.1 x).mp hx), Polarity.expected_flip, Bool.not_not]
      · rw [evalWire_of_not (kwToCircuit P) hg y]
        rw [(ihh σ.flip).2 y ((hsp.2 y).mp hy), Polarity.expected_flip, Bool.not_not]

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
`circuitToKw (kwToCircuit P)` need not recover `P`'s rectangle families `rectA`/`rectB`). -/
theorem kwToCircuit_circuitToKw_gates {n size : ℕ} (C : NotCircuit n size) (out : Fin size)
    (f : (Fin n → Bool) → Bool) (hcomp : ∀ x, C.evalWire x out = f x) (k : Fin size) :
    (kwToCircuit (circuitToKw C out f hcomp)).gates k = C.gates k := by
  rfl

end Cslib.Circuits.Boolean.KtTournament
