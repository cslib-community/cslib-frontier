/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.PCP.TwoProverGame.MagicSquare
public import Mathlib.Logic.Function.DependsOn
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import CslibFrontier.Computability.Circuit.Support
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Sign.Parity
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Unconditional shallow quantum circuit advantage (`BGKT20` 1D Magic Square)

This module formalizes an unconditional separation between constant-depth quantum circuits and
constant-depth bounded fan-in classical Boolean circuits for a 1D search (relation) problem
following the **1D Magic Square Problem** of Bravyi, Gosset, König, and Tomamichel
[BravyiGossetKonigTomamichel2020], which streamlines the foundational 2D
Hidden Linear Function separation of Bravyi, Gosset, and König [BravyiGossetKonig2018] by embedding
the Mermin–Peres magic square [Mermin1990], [Peres1990] into 1D entanglement swapping.

## Relation to the source

The construction and classical reduction follow the 1D Magic Square problem of
[BravyiGossetKonigTomamichel2020] in the noiseless setting, with the following
explicit choices and adaptations:

* **Graph-state layout & quantum circuits**: Each site carries two parallel 1D path graph states
  (`2 × (2 * N - 1) = 4 * N - 2` qubits, `bgkQubits N`), prepared in 3 input-independent nearest-
  neighbor Clifford layers (`H`, even `CZ`, odd `CZ`) followed by 1 strictly site-local measurement
  layer (`bgkLayeredCircuit`, depth `4`, arity `≤ 2`). Compiling the 3-bit site controls coherently
  yields a single input-independent circuit `bgkCoherentLayeredCircuit N` on `3 * N + bgkQubits N`
  qubits of constant depth `6`, pairwise wire-disjoint layers, and gate arity `≤ 5`.
* **Site alphabet & 3-bit encoding**: Each site takes one of 8 tags `BGKSiteTag` (`off`, `path`,
  `alice r`, `bob c` for `r, c : Fin 3`), encoded bijectively into 3 consecutive input bits per site
  (`bgkTagEquiv`, `bgkEncodeTags`).
* **Input set & distribution**: Valid inputs are all `9 * N * (N - 1) / 2` triples
  `(i₁ < i₂, r, c)` (`bgkInputTag`), scored under the uniform distribution (`bgkAvgWin`).
* **Classical circuit model & explicit constants**: The classical lower bounds are proved first for
  arbitrary functions of bounded light-cone size `L` (`HasLightCone L`, via `DependsOn`) and then
  specialized via `Program.card_wireSupport_le_pow` to canonical fan-in-2 De Morgan circuits
  (`Cslib.Circuits.Circuit Boolean.signature`, arbitrary size and unbounded fan-out, `L = 2 ^ d`).
  Counting bad endpoint pairs on the 2-track readout gives the explicit uniform average-case upper
  bound `8 / 9 + 4 * L ^ 2 / (9 * (N - 1))` and exact logarithmic depth lower bound
  `N ≤ 4 * 4 ^ c.depth + 1` (for `N ≥ 2`), matching the asymptotic `8 / 9 + O(L ^ 2 / N)` behavior
  of the 1D light-cone reduction in [BravyiGossetKonigTomamichel2020] with explicit constants
  for this 2-track encoding.

## Construction and proof

1. **The 1D 2-track magic-square relation (`bgkAccepts`)**: on `N ≥ 2` sites (`bgkQubits N =
   2 * (2 * N - 1)` qubits arranged as two parallel 1D paths), an input configuration
   `bgkInputTag N i₁ i₂ r c : Fin N → BGKSiteTag` assigns each site `s` a local 3-bit control tag
   (`off`, `path`, `alice r`, or `bob c`; encoded bijectively via `bgkTagEquiv : BGKSiteTag ≃
   (Fin 3 → Bool)` and `bgkEncodeTags`) selecting two endpoints `i₁ < i₂` and magic-square
   questions `(r, c) ∈ Fin 3 × Fin 3`. Measuring internal path qubits in the `X`-basis and exterior
   qubits in the `Z`-basis teleports two Bell pairs to `(i₁, i₂)` up to a 4-bit Pauli frame
   `bgkPauliFrame N i₁ i₂ z : BGKPauliFrame`.
2. **Depth-4 1D-local `QNC⁰` circuit (`bgkLayeredCircuit`) and single input-independent coherent
   `QNC⁰` circuit (`bgkCoherentLayeredCircuit`)**:
   - `bgkLayeredCircuit N τ` prepares the two 1D path graph states in 3 `τ`-independent disjoint
     layers (`bgkLayeredCircuit_init_indep`) and applies a 4th strictly site-local layer
     (`bgkLayeredCircuit_layer4_site_local`), with every gate nearest-neighbor on the `2 × (2N - 1)`
     1D ladder (`bgkLayeredCircuit_nearestNeighbor`), depth `4`, arity `≤ 2`, and exact
     probability-`1` success (`bgkCircuit_measure_accepts_eq_one`).
   - Compiling the 3-bit tag controls coherently yields **one `τ`-independent `QNC⁰` circuit**
     `bgkCoherentLayeredCircuit N` on `3 * N + bgkQubits N` qubits of constant depth `6`
     (`bgkCoherentLayeredCircuit_depth`), pairwise wire-disjoint layers
     (`bgkCoherentLayeredCircuit_disjoint`), bounded arity `≤ 5`
     (`bgkCoherentLayeredCircuit_gate_arity`), succeeding with **exact probability `1`** on the
     computational-basis input `glue (bgkInEmb N) (bgkEncodeTags N (bgkInputTag N i₁ i₂ r c)) _`
     (`bgkCoherentCircuit_measure_accepts_eq_one`).
3. **Unconditional light-cone and canonical `Cslib.Circuits.Circuit` (`NC⁰` / `RNC⁰`) lower
   bounds**:
   - Any classical function `C` with light-cone size at most `L` (`HasLightCone L C`, formulated via
     `DependsOn`) achieves uniform average win probability
     `bgkAvgWin N C ≤ 8 / 9 + 4 * L ^ 2 / (9 * (N - 1))` (`bgk_lightCone_avg_win_le`,
     `bgk_lightCone_mixture_avg_win_le`, `bgk_lightCone_not_exact`), reducing good site pairs
     verbatim to `Cslib.PCP.TwoProverGame.exists_not_accepts_magicSquare`.
   - Bridging directly to canonical `Cslib.Circuits.Circuit` via `Program.card_wireSupport_le_pow`
     (`hasLightCone_circuit_eval`) yields unconditional bounds for every fan-in-2 De Morgan circuit
     `c : Cslib.Circuits.Circuit Boolean.signature (3 * N) (bgkQubits N)`
     (`bgk_booleanCircuit_avg_win_le`, `bgk_randomizedBooleanCircuit_avg_win_le`) and the explicit
     logarithmic depth lower bound `N ≤ 4 * 4 ^ c.depth + 1` for exact De Morgan circuits
     (`bgk_booleanCircuit_depth_lower_bound`).

## Scope

This module formalizes the noiseless 1D 2-track magic-square relation separation (both as a
site-local depth-4 classically controlled circuit and as a single input-independent depth-6 coherent
circuit) and proves the classical impossibility both for semantic light-cone functions and for
canonical fan-in-2 `Cslib.Circuits.Circuit` De Morgan circuits. It does not formalize the 2D Hidden
Linear Function construction of [BravyiGossetKonig2018], decision-class definitions `QNC⁰` / `NC⁰`,
unbounded-fan-in `AC⁰` circuits, or the noisy 3D fault-tolerant extension of
[BravyiGossetKonigTomamichel2020].

## Main definitions

* `Cslib.Quantum.BGKSiteTag`, `Cslib.Quantum.bgkInputTag`, `Cslib.Quantum.bgkTagEquiv`,
  `Cslib.Quantum.bgkEncodeTags`: site tags and their 3-bit binary encoding.
* `Cslib.Quantum.bgkQubits`, `Cslib.Quantum.bgkTrackQubit`, `Cslib.Quantum.bgkInEmb`,
  `Cslib.Quantum.bgkWorkEmb`: 2-track 1D qubit indexing and coherent register embeddings.
* `Cslib.Quantum.BGKPauliFrame`, `Cslib.Quantum.bgkSymp`, `Cslib.Quantum.bgkSympInner`,
  `Cslib.Quantum.bgkPauliFrame`, `Cslib.Quantum.bgkAccepts`: magic-square symplectic Pauli frame,
  inner product, and relation verifier.
* `Cslib.Quantum.IsDisjointLayer`, `Cslib.Quantum.bgkLayeredCircuit`, `Cslib.Quantum.bgkCircuit`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit`, `Cslib.Quantum.bgkCoherentCircuit`: depth-4
  site-local and depth-6 input-independent coherent `QNC⁰` circuits.
* `Cslib.Quantum.HasLightCone`, `Cslib.Quantum.bgkValidPairs`,
  `Cslib.Quantum.bgkAvgWin`: bounded light-cone model, valid endpoint pairs, and uniform average
  winning probability.

## Main results

* `Cslib.Quantum.bgkLayeredCircuit_disjoint`, `Cslib.Quantum.bgkLayeredCircuit_gate_arity`,
  `Cslib.Quantum.bgkLayeredCircuit_layer4_site_local`,
  `Cslib.Quantum.bgkLayeredCircuit_nearestNeighbor`,
  `Cslib.Quantum.bgkCircuit_measure_accepts_eq_one`: depth-4 1D-local `QNC⁰` upper bound.
* `Cslib.Quantum.bgkCoherentLayeredCircuit_disjoint`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit_gate_arity`,
  `Cslib.Quantum.bgkCoherentCircuit_measure_accepts_eq_one`: single input-independent coherent
  `QNC⁰` circuit succeeding with probability `1`.
* `Cslib.Quantum.bgk_lightCone_avg_win_le`, `Cslib.Quantum.bgk_lightCone_mixture_avg_win_le`,
  `Cslib.Quantum.bgk_lightCone_not_exact`: unconditional bounded light-cone lower bounds.
* `Cslib.Quantum.hasLightCone_circuit_eval`, `Cslib.Quantum.bgk_booleanCircuit_avg_win_le`,
  `Cslib.Quantum.bgk_randomizedBooleanCircuit_avg_win_le`,
  `Cslib.Quantum.bgk_booleanCircuit_depth_lower_bound`: canonical `Cslib.Circuits.Circuit`
  `NC⁰` / `RNC⁰` lower bounds and logarithmic depth lower bound.

## References

* [S. Bravyi, D. Gosset, R. König, *Quantum advantage with shallow
  circuits*][BravyiGossetKonig2018] (foundational 2D HLF `QNC⁰` vs. `NC⁰` separation).
* [S. Bravyi, D. Gosset, R. König, M. Tomamichel, *Quantum advantage with noisy shallow
  circuits*][BravyiGossetKonigTomamichel2020] (1D Magic Square problem and
  classical light-cone reduction).
* [N. D. Mermin, *Simple unified form for the major no-hidden-variables theorems*][Mermin1990].
* [A. Peres, *Incompatible results of quantum measurements*][Peres1990].
-/

public section

namespace Cslib.Quantum

open Finset Cslib.BitString

/-! ### 1D 2-track magic-square relation -/

/-- Local control tag at each of the `N` sites of the 1D 2-track magic-square relation. -/
inductive BGKSiteTag where
  | off
  | path
  | alice (r : Fin 3)
  | bob (c : Fin 3)
  deriving DecidableEq

/-- The valid input configuration placing Alice at site `i₁` with row `r`, Bob at site `i₂` with
column `c`, `path` on sites strictly between `i₁` and `i₂`, and `off` outside `[i₁, i₂]`. -/
@[expose] def bgkInputTag (N : ℕ) (i₁ i₂ : Fin N) (r c : Fin 3) (s : Fin N) : BGKSiteTag :=
  if s = i₁ then .alice r
  else if s = i₂ then .bob c
  else if i₁ < s ∧ s < i₂ then .path
  else .off

/-- Total number of qubits for `N` sites on two parallel tracks of length `2 * N - 1`. -/
@[expose] def bgkQubits (N : ℕ) : ℕ :=
  2 * (2 * N - 1)

/-- Qubit index on track `t ∈ Fin 2` at position `w ∈ Fin (2 * N - 1)`. -/
@[expose] def bgkTrackQubit (N : ℕ) (t : Fin 2) (w : Fin (2 * N - 1)) : Fin (bgkQubits N) :=
  ⟨t.val * (2 * N - 1) + w.val, by
    have ht : t.val = 0 ∨ t.val = 1 := by omega
    have hw : w.val < 2 * N - 1 := w.isLt
    unfold bgkQubits
    rcases ht with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega⟩

/-- Symplectic 4-bit Pauli vector `(x₀, z₀, x₁, z₁) ∈ 𝔽₂⁴` on two tracks, representing either a
Mermin–Peres magic-square Pauli operator (`bgkSymp`) or a teleported Pauli frame
(`bgkPauliFrame`). -/
structure BGKPauliFrame where
  /-- Track-0 `X` bit. -/
  x₀ : Bool
  /-- Track-0 `Z` bit. -/
  z₀ : Bool
  /-- Track-1 `X` bit. -/
  x₁ : Bool
  /-- Track-1 `Z` bit. -/
  z₁ : Bool
  deriving DecidableEq

/-- Symplectic representation of the Mermin–Peres magic-square Pauli operator `M_{r, c}`: row `0`
is `(I⊗X, X⊗I, X⊗X)`, row `1` is `(Z⊗I, I⊗Z, Z⊗Z)`, and row `2` is `(Z⊗X, X⊗Z, Y⊗Y)`. -/
@[expose] def bgkSymp : Fin 3 → Fin 3 → BGKPauliFrame
  | 0, 0 => ⟨false, false, true, false⟩
  | 0, 1 => ⟨true, false, false, false⟩
  | 0, 2 => ⟨true, false, true, false⟩
  | 1, 0 => ⟨false, true, false, false⟩
  | 1, 1 => ⟨false, false, false, true⟩
  | 1, 2 => ⟨false, true, false, true⟩
  | 2, 0 => ⟨false, true, true, false⟩
  | 2, 1 => ⟨true, false, false, true⟩
  | 2, 2 => ⟨true, true, true, true⟩

/-- The `𝔽₂`-linear Pauli-frame sign bit `⟨M_{r, c}, f⟩` for a 4-bit frame `f : BGKPauliFrame`. -/
@[expose] def bgkSympInner (r c : Fin 3) (f : BGKPauliFrame) : Bool :=
  let m := bgkSymp r c
  ((m.x₀ && f.x₀) ^^ (m.z₀ && f.z₀)) ^^ ((m.x₁ && f.x₁) ^^ (m.z₁ && f.z₁))

/-- Exact row zero-sum invariance: along every row `r` of the magic square, the three Pauli-frame
sign flips XOR to `false` for every `f : BGKPauliFrame`. -/
theorem bgkSympInner_row_xor (r : Fin 3) (f : BGKPauliFrame) :
    ((bgkSympInner r 0 f ^^ bgkSympInner r 1 f) ^^ bgkSympInner r 2 f) = false := by
  rcases f with ⟨a, b, c, d⟩
  fin_cases r <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Exact column zero-sum invariance: along every column `c` of the magic square, the three
Pauli-frame sign flips XOR to `false` for every `f : BGKPauliFrame`. -/
theorem bgkSympInner_col_xor (c : Fin 3) (f : BGKPauliFrame) :
    ((bgkSympInner 0 c f ^^ bgkSympInner 1 c f) ^^ bgkSympInner 2 c f) = false := by
  rcases f with ⟨a, b, d, e⟩
  fin_cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> rfl

/-- The `X`-frame bit on track `t` for endpoints `i₁, i₂ : Fin N` from outcome string `z`:
XOR of the exterior boundary bits `2 i₁ - 1` (if `i₁ > 0`), `2 i₂ + 1` (if `i₂ + 1 < N`), and
all internal even path bits `2 j` (`i₁ < j < i₂`). -/
@[expose] def bgkFrameX (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      (0 < i₁.val ∧ w.val + 1 = 2 * i₁.val) ∨
      (i₂.val + 1 < N ∧ w.val = 2 * i₂.val + 1) ∨
      (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0))
    (fun w => z (bgkTrackQubit N t w))

/-- The `Z`-frame bit on track `t` for endpoints `i₁, i₂ : Fin N` from outcome string `z`:
XOR of all internal odd path bits `2 j + 1` (`2 i₁ < w < 2 i₂`, `w` odd). -/
@[expose] def bgkFrameZ (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 1)
    (fun w => z (bgkTrackQubit N t w))

/-- The 4-bit Pauli frame determined by the path and boundary outcomes. -/
@[expose] def bgkPauliFrame (N : ℕ) (i₁ i₂ : Fin N)
    (z : Fin (bgkQubits N) → Bool) : BGKPauliFrame :=
  ⟨bgkFrameX N i₁ i₂ 0 z, bgkFrameZ N i₁ i₂ 0 z,
   bgkFrameX N i₁ i₂ 1 z, bgkFrameZ N i₁ i₂ 1 z⟩

/-- Even track position `2 * s` in `Fin (2 * N - 1)` for a site `s : Fin N`. -/
@[expose] def bgkSitePos (N : ℕ) (s : Fin N) : Fin (2 * N - 1) :=
  ⟨2 * s.val, by have := s.isLt; omega⟩

/-- Alice's parity-encoded 3-bit row answer extracted from her 2-qubit outcome at site `i₁`. -/
@[expose] def bgkAliceBits (N : ℕ) (i₁ : Fin N) (z : Fin (bgkQubits N) → Bool) :
    Bool × Bool × Bool :=
  let a₀ := z (bgkTrackQubit N 0 (bgkSitePos N i₁))
  let a₁ := z (bgkTrackQubit N 1 (bgkSitePos N i₁))
  (a₀, a₁, a₀ ^^ a₁)

/-- Bob's parity-encoded 3-bit column answer extracted from his 2-qubit outcome at site `i₂` and
column question `c : Fin 3`. -/
@[expose] def bgkBobBits (N : ℕ) (i₂ : Fin N) (c : Fin 3) (z : Fin (bgkQubits N) → Bool) :
    Bool × Bool × Bool :=
  let b₀ := z (bgkTrackQubit N 0 (bgkSitePos N i₂))
  let b₁ := z (bgkTrackQubit N 1 (bgkSitePos N i₂))
  (b₀, b₁, (b₀ ^^ b₁) ^^ decide (c = 2))

/-- Acceptance relation for the 1D 2-track magic-square search problem (adapting the 1D Magic
Square problem of [BravyiGossetKonigTomamichel2020]; see `## Relation to the source`): Alice's
`c`-th entry and Bob's `r`-th entry differ by the Pauli-frame sign bit
`bgkSympInner r c (bgkPauliFrame ...)`. -/
@[expose] def bgkAccepts (N : ℕ) (i₁ i₂ : Fin N) (r c : Fin 3)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  decide ((Cslib.PCP.TwoProverGame.entry₃ (bgkAliceBits N i₁ z) c ^^
      Cslib.PCP.TwoProverGame.entry₃ (bgkBobBits N i₂ c z) r) =
    bgkSympInner r c (bgkPauliFrame N i₁ i₂ z))

/-! ### Elementary 1- and 2-qubit Clifford gates and depth-4 `QNC⁰` circuit -/

/-- A list of placed gates forms a **disjoint layer** (depth 1) when every two distinct gates in
the list act on pairwise disjoint sets of wires. -/
@[expose] def IsDisjointLayer {m : ℕ} (L : List (PlacedGate m)) : Prop :=
  L.Pairwise fun g₁ g₂ => ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j

/-- Single-qubit Hadamard lifted to wire `0` of a 2-qubit gate (`H ⊗ I`). -/
private noncomputable def hadamardLeftGate : Gate 2 :=
  place (wire1 0) Gate.hadamard

/-- Single-qubit Hadamard lifted to wire `1` of a 2-qubit gate (`I ⊗ H`). -/
private noncomputable def hadamardRightGate : Gate 2 :=
  place (wire1 1) Gate.hadamard

/-- Two-qubit Clifford unitary `U_row[r]` diagonalizing row `r` of the Mermin–Peres magic square. -/
private noncomputable def rowGate : Fin 3 → Gate 2
  | 0 => hadamardLeftGate * hadamardRightGate * Gate.swap
  | 1 => 1
  | 2 => Gate.swap * hadamardLeftGate * Gate.cnot * hadamardRightGate

/-- Two-qubit Clifford unitary `U_col[c]` diagonalizing column `c` of the Mermin–Peres magic
square. -/
private noncomputable def colGate : Fin 3 → Gate 2
  | 0 => Gate.swap * hadamardRightGate
  | 1 => hadamardLeftGate
  | 2 => hadamardLeftGate * Gate.cnot

/-- Helper: distinctness of track `0` and track `1` at the same position `w`. -/
private theorem bgkTrackQubit_ne_track (N : ℕ) (w : Fin (2 * N - 1)) :
    bgkTrackQubit N 0 w ≠ bgkTrackQubit N 1 w := by
  intro h
  have hval := congrArg Fin.val h
  simp only [bgkTrackQubit, Fin.val_zero, Fin.val_one, zero_mul, zero_add, one_mul] at hval
  have := w.isLt
  omega

/-- Helper: injectivity of `bgkTrackQubit N` in both track and position. -/
private theorem bgkTrackQubit_inj {N : ℕ} {t₁ t₂ : Fin 2} {w₁ w₂ : Fin (2 * N - 1)}
    (h : bgkTrackQubit N t₁ w₁ = bgkTrackQubit N t₂ w₂) : t₁ = t₂ ∧ w₁ = w₂ := by
  have hval := congrArg Fin.val h
  simp only [bgkTrackQubit] at hval
  have ht₁ : t₁.val = 0 ∨ t₁.val = 1 := by omega
  have ht₂ : t₂.val = 0 ∨ t₂.val = 1 := by omega
  have hw₁ := w₁.isLt; have hw₂ := w₂.isLt
  have ht : t₁ = t₂ := by
    apply Fin.ext
    rcases ht₁ with h1 | h1 <;> rcases ht₂ with h2 | h2 <;> simp only [h1, h2] at hval ⊢ <;> omega
  subst ht
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Layer 1: Hadamard on all `bgkQubits N` qubits. -/
private noncomputable def bgkLayer1 (N : ℕ) : List (PlacedGate (bgkQubits N)) :=
  (List.finRange (bgkQubits N)).map fun q => ⟨1, Gate.hadamard, wire1 q⟩

/-- Even-edge `CZ` pairs on track `t`: `(2 j, 2 j + 1)` for `j < N - 1`. -/
private noncomputable def bgkEvenCZTrack (N : ℕ) (t : Fin 2) :
    List (PlacedGate (bgkQubits N)) :=
  (List.finRange (N - 1)).map fun j =>
    let w₀ : Fin (2 * N - 1) := ⟨2 * j.val, by have := j.isLt; omega⟩
    let w₁ : Fin (2 * N - 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    ⟨2, Gate.cz, wire2 (bgkTrackQubit N t w₀) (bgkTrackQubit N t w₁) (fun h => by
      have hw := congrArg Fin.val (bgkTrackQubit_inj h).2
      dsimp only [w₀, w₁] at hw
      omega)⟩

/-- Layer 2: `CZ` on all even edges of both tracks. -/
private noncomputable def bgkLayer2 (N : ℕ) : List (PlacedGate (bgkQubits N)) :=
  bgkEvenCZTrack N 0 ++ bgkEvenCZTrack N 1

/-- Odd-edge `CZ` pairs on track `t`: `(2 j + 1, 2 j + 2)` for `j < N - 1`. -/
private noncomputable def bgkOddCZTrack (N : ℕ) (t : Fin 2) :
    List (PlacedGate (bgkQubits N)) :=
  (List.finRange (N - 1)).map fun j =>
    let w₀ : Fin (2 * N - 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    let w₁ : Fin (2 * N - 1) := ⟨2 * j.val + 2, by have := j.isLt; omega⟩
    ⟨2, Gate.cz, wire2 (bgkTrackQubit N t w₀) (bgkTrackQubit N t w₁) (fun h => by
      have hw := congrArg Fin.val (bgkTrackQubit_inj h).2
      dsimp only [w₀, w₁] at hw
      omega)⟩

/-- Layer 3: `CZ` on all odd edges of both tracks. -/
private noncomputable def bgkLayer3 (N : ℕ) : List (PlacedGate (bgkQubits N)) :=
  bgkOddCZTrack N 0 ++ bgkOddCZTrack N 1

/-- Site-local measurement gates at site `s : Fin N`, determined solely by `τ s`. -/
private noncomputable def bgkSiteLayer4 (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) :
    List (PlacedGate (bgkQubits N)) :=
  let evenPos : Fin (2 * N - 1) := bgkSitePos N s
  let oddGates : List (PlacedGate (bgkQubits N)) :=
    if hs : s.val + 1 < N then
      let oddPos : Fin (2 * N - 1) := ⟨2 * s.val + 1, by omega⟩
      [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 oddPos)⟩,
       ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 oddPos)⟩]
    else []
  match τ s with
  | .off => []
  | .path =>
      [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 evenPos)⟩,
       ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 evenPos)⟩] ++ oddGates
  | .alice r =>
      [⟨2, rowGate r, wire2 (bgkTrackQubit N 0 evenPos) (bgkTrackQubit N 1 evenPos)
        (bgkTrackQubit_ne_track N evenPos)⟩] ++ oddGates
  | .bob c =>
      [⟨2, colGate c, wire2 (bgkTrackQubit N 0 evenPos) (bgkTrackQubit N 1 evenPos)
        (bgkTrackQubit_ne_track N evenPos)⟩]

/-- Layer 4: strictly site-local Clifford measurement layer controlled by `τ`. -/
private noncomputable def bgkLayer4 (N : ℕ) (τ : Fin N → BGKSiteTag) :
    List (PlacedGate (bgkQubits N)) :=
  (List.finRange N).flatMap (bgkSiteLayer4 N τ)

/-- The depth-4 geometrically 1D-local Clifford `QNC⁰` layered circuit for the 1D 2-track
magic-square relation. -/
noncomputable def bgkLayeredCircuit (N : ℕ) (τ : Fin N → BGKSiteTag) :
    List (List (PlacedGate (bgkQubits N))) :=
  [bgkLayer1 N, bgkLayer2 N, bgkLayer3 N, bgkLayer4 N τ]

/-- Defining equation exposing all four layers and concrete Clifford/`H`/`CZ` gates of
`bgkLayeredCircuit N τ`. -/
theorem bgkLayeredCircuit_eq (N : ℕ) (τ : Fin N → BGKSiteTag) :
    bgkLayeredCircuit N τ =
      let czLayer (w₀ w₁ : Fin (N - 1) → Fin (2 * N - 1))
          (hne : ∀ t j, bgkTrackQubit N t (w₀ j) ≠ bgkTrackQubit N t (w₁ j)) :
          List (PlacedGate (bgkQubits N)) :=
        ((List.finRange (N - 1)).map fun j =>
            ⟨2, Gate.cz, wire2 (bgkTrackQubit N 0 (w₀ j)) (bgkTrackQubit N 0 (w₁ j)) (hne 0 j)⟩) ++
         ((List.finRange (N - 1)).map fun j =>
            ⟨2, Gate.cz, wire2 (bgkTrackQubit N 1 (w₀ j)) (bgkTrackQubit N 1 (w₁ j)) (hne 1 j)⟩)
      let hL : Gate 2 := place (wire1 0) Gate.hadamard
      let hR : Gate 2 := place (wire1 1) Gate.hadamard
      [(List.finRange (bgkQubits N)).map fun q => ⟨1, Gate.hadamard, wire1 q⟩,
       czLayer (fun j => ⟨2 * j.val, by have := j.isLt; omega⟩)
         (fun j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
         (fun t j h => by
           have hv := congrArg Fin.val h
           simp only [bgkTrackQubit] at hv
           fin_cases t <;> dsimp only at hv <;> omega),
       czLayer (fun j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
         (fun j => ⟨2 * j.val + 2, by have := j.isLt; omega⟩)
         (fun t j h => by
           have hv := congrArg Fin.val h
           simp only [bgkTrackQubit] at hv
           fin_cases t <;> dsimp only at hv <;> omega),
       (List.finRange N).flatMap fun s =>
         let evenPos := bgkSitePos N s
         let oddGates : List (PlacedGate (bgkQubits N)) :=
           if hs : s.val + 1 < N then
             let oddPos : Fin (2 * N - 1) := ⟨2 * s.val + 1, by omega⟩
             [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 oddPos)⟩,
              ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 oddPos)⟩]
           else []
         match τ s with
         | .off => []
         | .path =>
             [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 evenPos)⟩,
              ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 evenPos)⟩] ++ oddGates
         | .alice r =>
             [⟨2, match r with
                 | 0 => hL * hR * Gate.swap
                 | 1 => 1
                 | 2 => Gate.swap * hL * Gate.cnot * hR,
               wire2 (bgkTrackQubit N 0 evenPos) (bgkTrackQubit N 1 evenPos)
                 (fun h => by
                   have hv := congrArg Fin.val h
                   simp only [bgkTrackQubit, Fin.val_zero, Fin.val_one, zero_mul, zero_add,
                     one_mul] at hv
                   have := evenPos.isLt; omega)⟩] ++ oddGates
         | .bob c =>
             [⟨2, match c with
                 | 0 => Gate.swap * hR
                 | 1 => hL
                 | 2 => hL * Gate.cnot,
               wire2 (bgkTrackQubit N 0 evenPos) (bgkTrackQubit N 1 evenPos)
                 (fun h => by
                   have hv := congrArg Fin.val h
                   simp only [bgkTrackQubit, Fin.val_zero, Fin.val_one, zero_mul, zero_add,
                     one_mul] at hv
                   have := evenPos.isLt; omega)⟩]] := by
  simp only [bgkLayeredCircuit, bgkLayer1, bgkLayer2, bgkLayer3, bgkLayer4, bgkEvenCZTrack,
    bgkOddCZTrack, List.cons.injEq, true_and, and_true]
  refine congrArg (fun f => List.flatMap f (List.finRange N)) (funext fun s => ?_)
  dsimp only [bgkSiteLayer4]
  cases τ s with
  | off | path => rfl
  | alice r => fin_cases r <;> rfl
  | bob c => fin_cases c <;> rfl

/-- The flattened `Cslib.Quantum.Circuit` corresponding to `bgkLayeredCircuit`. -/
noncomputable abbrev bgkCircuit (N : ℕ) (τ : Fin N → BGKSiteTag) :
    Circuit (bgkQubits N) :=
  (bgkLayeredCircuit N τ).flatten

/-- Constant depth `4` (independent of `N` and `τ`). -/
theorem bgkLayeredCircuit_depth (N : ℕ) (τ : Fin N → BGKSiteTag) :
    (bgkLayeredCircuit N τ).length = 4 := by
  simp [bgkLayeredCircuit]

/-- Every gate in every layer of `bgkLayeredCircuit N τ` is a 1- or 2-qubit gate (`arity ≤ 2`). -/
theorem bgkLayeredCircuit_gate_arity (N : ℕ) (τ : Fin N → BGKSiteTag) :
    ∀ L ∈ bgkLayeredCircuit N τ, ∀ g ∈ L, g.arity ≤ 2 := by
  intro L hL g hg
  simp only [bgkLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · simp only [bgkLayer1, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg; simp
  · simp only [bgkLayer2, bgkEvenCZTrack, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp
  · simp only [bgkLayer3, bgkOddCZTrack, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp
  · simp only [bgkLayer4, List.mem_flatMap] at hg
    obtain ⟨s, -, hs⟩ := hg
    unfold bgkSiteLayer4 at hs
    cases hτ : τ s with
    | off => simp [hτ] at hs
    | path =>
      simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (rfl | rfl) | hodd
      · simp
      · simp
      · split_ifs at hodd with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hodd
          rcases hodd with rfl | rfl <;> simp
        · simp at hodd
    | alice r =>
      simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | hodd
      · simp
      · split_ifs at hodd with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hodd
          rcases hodd with rfl | rfl <;> simp
        · simp at hodd
    | bob c =>
      simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl; simp

/-- Wire-position division helper for the optional odd-position Hadamard gates at site `s`. -/
private theorem bgkSiteLayer4_odd_wire_div (N : ℕ) (s : Fin N) {g : PlacedGate (bgkQubits N)}
    (hodd : g ∈ if hs : s.val + 1 < N then
      [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 ⟨2 * s.val + 1, by omega⟩)⟩,
       ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 ⟨2 * s.val + 1, by omega⟩)⟩]
      else []) (i : Fin g.arity) :
    ∃ (t : Fin 2) (w : Fin (2 * N - 1)), g.wires i = bgkTrackQubit N t w ∧ w.val / 2 = s.val := by
  split_ifs at hodd with hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hodd
    rcases hodd with rfl | rfl
    · exact ⟨0, ⟨2 * s.val + 1, by omega⟩, rfl, by dsimp only; omega⟩
    · exact ⟨1, ⟨2 * s.val + 1, by omega⟩, rfl, by dsimp only; omega⟩
  · simp at hodd

/-- Every gate in `bgkSiteLayer4 N τ s` acts exclusively on qubits at track positions `2 * s` or
`2 * s + 1`. -/
private theorem bgkSiteLayer4_wire_div (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N)
    {g : PlacedGate (bgkQubits N)} (hg : g ∈ bgkSiteLayer4 N τ s) (i : Fin g.arity) :
    ∃ (t : Fin 2) (w : Fin (2 * N - 1)),
      g.wires i = bgkTrackQubit N t w ∧ w.val / 2 = s.val := by
  unfold bgkSiteLayer4 at hg
  cases hτ : τ s with
  | off => simp [hτ] at hg
  | path =>
    simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hodd
    · exact ⟨0, bgkSitePos N s, rfl, by simp [bgkSitePos]⟩
    · exact ⟨1, bgkSitePos N s, rfl, by simp [bgkSitePos]⟩
    · exact bgkSiteLayer4_odd_wire_div N s hodd i
  | alice r =>
    simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | hodd
    · fin_cases i
      · exact ⟨0, bgkSitePos N s, rfl, by simp [bgkSitePos]⟩
      · exact ⟨1, bgkSitePos N s, rfl, by simp [bgkSitePos]⟩
    · exact bgkSiteLayer4_odd_wire_div N s hodd i
  | bob c =>
    simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl
    fin_cases i
    · exact ⟨0, bgkSitePos N s, rfl, by simp [bgkSitePos]⟩
    · exact ⟨1, bgkSitePos N s, rfl, by simp [bgkSitePos]⟩

private theorem isDisjointLayer_siteLayer4 (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) :
    IsDisjointLayer (bgkSiteLayer4 N τ s) := by
  unfold IsDisjointLayer bgkSiteLayer4
  have hne_odd (hs : s.val + 1 < N) (t₁ t₂ : Fin 2) :
      bgkTrackQubit N t₁ (bgkSitePos N s) ≠ bgkTrackQubit N t₂ ⟨2 * s.val + 1, by omega⟩ :=
    fun h => by
      have hv := congrArg Fin.val (bgkTrackQubit_inj h).2
      dsimp only [bgkSitePos] at hv
      omega
  have hpair {g₁ g₂ : PlacedGate (bgkQubits N)} (h : ∀ i j, g₁.wires i ≠ g₂.wires j) :
      ([g₁, g₂] : List (PlacedGate (bgkQubits N))).Pairwise
        (fun a b => ∀ i j, a.wires i ≠ b.wires j) :=
    List.pairwise_cons.2 ⟨fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      exact hg ▸ h, List.pairwise_singleton _ _⟩
  cases τ s with
  | off => exact List.Pairwise.nil
  | path =>
    split_ifs with hs
    · simp only [List.cons_append, List.nil_append]
      refine List.pairwise_cons.2 ⟨fun g hg _ _ => ?_, List.pairwise_cons.2 ⟨fun g hg _ _ => ?_,
        hpair fun _ _ => bgkTrackQubit_ne_track N ⟨2 * s.val + 1, by omega⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact bgkTrackQubit_ne_track N (bgkSitePos N s)
        · exact hne_odd hs 0 0
        · exact hne_odd hs 0 1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hne_odd hs 1 0
        · exact hne_odd hs 1 1
    · simpa only [List.append_nil] using hpair fun _ _ => bgkTrackQubit_ne_track N (bgkSitePos N s)
  | alice r =>
    split_ifs with hs
    · simp only [List.cons_append, List.nil_append]
      refine List.pairwise_cons.2 ⟨fun g hg i _ => ?_,
        hpair fun _ _ => bgkTrackQubit_ne_track N ⟨2 * s.val + 1, by omega⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> fin_cases i
      · exact hne_odd hs 0 0
      · exact hne_odd hs 1 0
      · exact hne_odd hs 0 1
      · exact hne_odd hs 1 1
    · simpa only [List.append_nil] using List.pairwise_singleton _ _
  | bob c => exact List.pairwise_singleton _ _

/-- Disjointness helper for a 2-track layer of non-overlapping `CZ` edges parameterized by
consecutive endpoints `(w₀ j, w₁ j)`. -/
private theorem isDisjointLayer_cz_tracks (N : ℕ)
    (w₀ w₁ : Fin (N - 1) → Fin (2 * N - 1))
    (hstep : ∀ j₁ j₂ : Fin (N - 1), j₁ ≠ j₂ →
      w₀ j₁ ≠ w₀ j₂ ∧ w₀ j₁ ≠ w₁ j₂ ∧ w₁ j₁ ≠ w₀ j₂ ∧ w₁ j₁ ≠ w₁ j₂)
    (hne : ∀ (t : Fin 2) (j : Fin (N - 1)),
      bgkTrackQubit N t (w₀ j) ≠ bgkTrackQubit N t (w₁ j)) :
    IsDisjointLayer
      (((List.finRange (N - 1)).map fun j =>
          ⟨2, Gate.cz, wire2 (bgkTrackQubit N 0 (w₀ j)) (bgkTrackQubit N 0 (w₁ j)) (hne 0 j)⟩) ++
       ((List.finRange (N - 1)).map fun j =>
          ⟨2, Gate.cz,
            wire2 (bgkTrackQubit N 1 (w₀ j)) (bgkTrackQubit N 1 (w₁ j)) (hne 1 j)⟩)) := by
  unfold IsDisjointLayer
  rw [List.pairwise_append]
  have htr : ∀ t : Fin 2, IsDisjointLayer ((List.finRange (N - 1)).map fun j =>
      ⟨2, Gate.cz, wire2 (bgkTrackQubit N t (w₀ j)) (bgkTrackQubit N t (w₁ j)) (hne t j)⟩) :=
      fun t => by
    unfold IsDisjointLayer
    rw [List.pairwise_map]
    refine (List.nodup_finRange _).imp fun {j₁ j₂} hne' i j heq => ?_
    have hdis := hstep j₁ j₂ hne'
    fin_cases i <;> fin_cases j
    · exact hdis.1 (bgkTrackQubit_inj heq).2
    · exact hdis.2.1 (bgkTrackQubit_inj heq).2
    · exact hdis.2.2.1 (bgkTrackQubit_inj heq).2
    · exact hdis.2.2.2 (bgkTrackQubit_inj heq).2
  refine ⟨htr 0, htr 1, fun g₁ hg₁ g₂ hg₂ i j heq => ?_⟩
  simp only [List.mem_map] at hg₁ hg₂
  obtain ⟨j₁, -, rfl⟩ := hg₁
  obtain ⟨j₂, -, rfl⟩ := hg₂
  have ht : (0 : Fin 2) = 1 := by
    fin_cases i <;> fin_cases j <;> exact (bgkTrackQubit_inj heq).1
  exact absurd ht (by decide)

/-- Every one of the 4 layers of `bgkLayeredCircuit N τ` consists of pairwise wire-disjoint
gates. -/
theorem bgkLayeredCircuit_disjoint (N : ℕ) (τ : Fin N → BGKSiteTag) :
    ∀ L ∈ bgkLayeredCircuit N τ, IsDisjointLayer L := by
  intro L hL
  simp only [bgkLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · -- Layer 1: `H` on `finRange`
    unfold IsDisjointLayer bgkLayer1
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp fun h _ _ => h
  · -- Layer 2: even `CZ` edges on tracks `0` and `1`
    exact isDisjointLayer_cz_tracks N
      (fun j => ⟨2 * j.val, by omega⟩)
      (fun j => ⟨2 * j.val + 1, by omega⟩)
      (fun j₁ j₂ hne => by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        · have hv := congrArg Fin.val h
          dsimp only at hv
          exact hne (Fin.ext (by omega)))
      (fun t j h => by
        have hv := congrArg Fin.val (bgkTrackQubit_inj h).2
        dsimp only at hv
        omega)
  · -- Layer 3: odd `CZ` edges on tracks `0` and `1`
    exact isDisjointLayer_cz_tracks N
      (fun j => ⟨2 * j.val + 1, by omega⟩)
      (fun j => ⟨2 * j.val + 2, by omega⟩)
      (fun j₁ j₂ hne => by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        · have hv := congrArg Fin.val h
          dsimp only at hv
          exact hne (Fin.ext (by omega)))
      (fun t j h => by
        have hv := congrArg Fin.val (bgkTrackQubit_inj h).2
        dsimp only at hv
        omega)
  · -- Layer 4: disjoint across sites (by `w / 2 = s`) and within each site
    unfold IsDisjointLayer bgkLayer4
    rw [List.pairwise_flatMap]
    refine ⟨fun s _ => isDisjointLayer_siteLayer4 N τ s, ?_⟩
    refine (List.nodup_finRange N).imp fun {s₁ s₂} hne g₁ hg₁ g₂ hg₂ i j heq => ?_
    obtain ⟨t₁, w₁, hw₁, hd₁⟩ := bgkSiteLayer4_wire_div N τ s₁ hg₁ i
    obtain ⟨t₂, w₂, hw₂, hd₂⟩ := bgkSiteLayer4_wire_div N τ s₂ hg₂ j
    rw [hw₁, hw₂] at heq
    have hw := congrArg Fin.val (bgkTrackQubit_inj heq).2
    exact hne (Fin.ext (by omega))

/-- The first three layers of `bgkLayeredCircuit N τ` (preparing the two 1D path graph states) are
independent of the input tag assignment `τ`. -/
theorem bgkLayeredCircuit_init_indep (N : ℕ) (τ₁ τ₂ : Fin N → BGKSiteTag) :
    (bgkLayeredCircuit N τ₁).take 3 = (bgkLayeredCircuit N τ₂).take 3 := by
  simp [bgkLayeredCircuit]

/-- Layer 4 of `bgkLayeredCircuit N τ` decomposes as a concatenation of per-site gate lists
indexed by `s : Fin N`, where site `s`'s gates depend solely on `τ s` and act exclusively on
wires `(t, w)` belonging to site `s`'s block (`w / 2 = s`). -/
theorem bgkLayeredCircuit_layer4_site_local (N : ℕ) :
    ∃ siteGates : Fin N → BGKSiteTag → List (PlacedGate (bgkQubits N)),
      (∀ τ, (bgkLayeredCircuit N τ)[3]? =
        some ((List.finRange N).flatMap fun s => siteGates s (τ s))) ∧
      (∀ s tag g, g ∈ siteGates s tag → ∀ i : Fin g.arity,
        ∃ (t : Fin 2) (w : Fin (2 * N - 1)),
            g.wires i = bgkTrackQubit N t w ∧ w.val / 2 = s.val) := by
  refine ⟨fun s tag => bgkSiteLayer4 N (fun _ => tag) s, ?_, ?_⟩
  · intro τ
    simp only [bgkLayeredCircuit, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, bgkLayer4]
    rfl
  · intro s tag g hg i
    exact bgkSiteLayer4_wire_div N (fun _ => tag) s hg i

/-- Every gate in every layer of `bgkLayeredCircuit N τ` acts on nearest-neighbor wires on the
`2 × (2 * N - 1)` 2-track 1D ladder (`|(t₁ : ℤ) - t₂| + |(w₁ : ℤ) - w₂| ≤ 1`). -/
theorem bgkLayeredCircuit_nearestNeighbor (N : ℕ) (τ : Fin N → BGKSiteTag) :
    ∀ L ∈ bgkLayeredCircuit N τ, ∀ g ∈ L, ∀ i j : Fin g.arity,
      ∃ (t₁ t₂ : Fin 2) (w₁ w₂ : Fin (2 * N - 1)),
        g.wires i = bgkTrackQubit N t₁ w₁ ∧ g.wires j = bgkTrackQubit N t₂ w₂ ∧
        |(t₁.val : ℤ) - t₂.val| + |(w₁.val : ℤ) - w₂.val| ≤ 1 := by
  have h1q : ∀ (q : Fin (bgkQubits N)) (U : Gate 1)
      (i j : Fin (⟨1, U, wire1 q⟩ : PlacedGate _).arity),
      ∃ (t₁ t₂ : Fin 2) (w₁ w₂ : Fin (2 * N - 1)),
        (⟨1, U, wire1 q⟩ : PlacedGate (bgkQubits N)).wires i = bgkTrackQubit N t₁ w₁ ∧
        (⟨1, U, wire1 q⟩ : PlacedGate (bgkQubits N)).wires j = bgkTrackQubit N t₂ w₂ ∧
        |(t₁.val : ℤ) - t₂.val| + |(w₁.val : ℤ) - w₂.val| ≤ 1 := by
    intro q U i j
    have hq_lt : q.val < 2 * (2 * N - 1) := q.isLt
    have hN : 0 < 2 * N - 1 := by omega
    let t : Fin 2 := ⟨q.val / (2 * N - 1), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let w : Fin (2 * N - 1) := ⟨q.val % (2 * N - 1), Nat.mod_lt _ hN⟩
    have hq : q = bgkTrackQubit N t w := Fin.ext (by
      simp only [bgkTrackQubit, t, w]
      exact (Nat.div_add_mod q.val (2 * N - 1)).symm.trans (by ring))
    exact ⟨t, t, w, w, hq, hq, by simp⟩
  intro L hL g hg i j
  simp only [bgkLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · simp only [bgkLayer1, List.mem_map] at hg
    obtain ⟨q, -, rfl⟩ := hg
    exact h1q q Gate.hadamard i j
  · simp only [bgkLayer2, bgkEvenCZTrack, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;>
    · fin_cases i <;> fin_cases j <;> exact ⟨_, _, _, _, rfl, rfl, by simp⟩
  · simp only [bgkLayer3, bgkOddCZTrack, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;>
    · fin_cases i <;> fin_cases j <;> exact ⟨_, _, _, _, rfl, rfl, by simp⟩
  · simp only [bgkLayer4, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨s, hs⟩ := hg
    dsimp only [bgkSiteLayer4] at hs
    have hodd : ∀ g ∈ (if hs' : s.val + 1 < N then
          ([⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 ⟨2 * s.val + 1, by omega⟩)⟩,
            ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 ⟨2 * s.val + 1, by omega⟩)⟩] :
            List (PlacedGate (bgkQubits N)))
        else []), ∀ i j : Fin g.arity,
        ∃ (t₁ t₂ : Fin 2) (w₁ w₂ : Fin (2 * N - 1)),
          g.wires i = bgkTrackQubit N t₁ w₁ ∧ g.wires j = bgkTrackQubit N t₂ w₂ ∧
          |(t₁.val : ℤ) - t₂.val| + |(w₁.val : ℤ) - w₂.val| ≤ 1 := by
      intro g' hg' i' j'
      split_ifs at hg' with hlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl <;> exact h1q _ Gate.hadamard i' j'
      · cases hg'
    cases htag : τ s with
    | off => rw [htag] at hs; cases hs
    | path =>
      rw [htag] at hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (rfl | rfl) | hs'
      · exact h1q _ Gate.hadamard i j
      · exact h1q _ Gate.hadamard i j
      · exact hodd g hs' i j
    | alice r =>
      rw [htag] at hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | hs'
      · fin_cases i <;> fin_cases j <;> exact ⟨_, _, _, _, rfl, rfl, by simp⟩
      · exact hodd g hs' i j
    | bob c =>
      rw [htag] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      fin_cases i <;> fin_cases j <;> exact ⟨_, _, _, _, rfl, rfl, by simp⟩

/-! ### Exact amplitude evaluation and probability-`1` proof via basis-flip involution -/

private theorem ofReal_signVal_xor (a b : Bool) :
    (signVal (a ^^ b) : ℂ) = (signVal a : ℂ) * (signVal b : ℂ) := by
  rw [signVal_xor, Complex.ofReal_mul]

private theorem placed_wire1_matrix_apply {m : ℕ} (q : Fin m) (U : Gate 1) (y x : Fin m → Bool) :
    ((⟨1, U, wire1 q⟩ : PlacedGate m).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      if ∀ j, j ≠ q → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) else 0 := by
  simp only [PlacedGate.matrix_apply, wire1_apply]
  refine if_congr
    ⟨fun h j hj => h j fun ⟨_, hi⟩ => hj hi.symm, fun h j hj => h j fun he => hj ⟨0, he.symm⟩⟩
    rfl rfl

private theorem placed_wire2_matrix_apply {m : ℕ} (q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (U : Gate 2)
    (y x : Fin m → Bool) :
    ((⟨2, U, wire2 q₀ q₁ h⟩ : PlacedGate m).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      if ∀ j, j ≠ q₀ → j ≠ q₁ → y j = x j then
        (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ![y q₀, y q₁] ![x q₀, x q₁] else 0 := by
  simp only [PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i : Fin 2, wire2 q₀ q₁ h i = j) → y j = x j) ↔
      (∀ j, j ≠ q₀ → j ≠ q₁ → y j = x j) :=
    ⟨fun H j h0 h1 => H j fun ⟨i, hi⟩ => by fin_cases i <;> simp_all,
     fun H j hj => H j (fun h0 => hj ⟨0, h0.symm⟩) (fun h1 => hj ⟨1, h1.symm⟩)⟩
  refine if_congr hiff ?_ rfl
  exact congrArg₂ (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (funext fun i : Fin 2 => by fin_cases i <;> rfl)
    (funext fun i : Fin 2 => by fin_cases i <;> rfl)

/-- Action of a single placed Hadamard gate on wire `q`. -/
private theorem eval_wire1_hadamard {m : ℕ} (q : Fin m) (ψ : Qubits m) (z : Fin m → Bool) :
    ((⟨1, Gate.hadamard, wire1 q⟩ : PlacedGate m).eval ψ).ofLp z =
      ((1 / √2 : ℝ) : ℂ) *
        (ψ.ofLp (Function.update z q false) +
          (signVal (z q) : ℂ) * ψ.ofLp (Function.update z q true)) := by
  classical
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    placed_wire1_matrix_apply]
  let S : Finset (Fin m → Bool) := {Function.update z q false, Function.update z q true}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hne : Function.update z q false ≠ Function.update z q true :=
      fun h => by simpa using congrFun h q
    have hc (b : Bool) : ∀ j, j ≠ q → z j = Function.update z q b j :=
      fun j hj => by simp [Function.update_of_ne hj]
    rw [Finset.sum_pair hne, ite_eq_left (hc false), ite_eq_left (hc true)]
    simp only [Gate.hadamard_apply, Function.update_self, signVal]
    cases z q <;> simp <;> ring
  · intro x _ hx
    have hbad : ¬ ∀ j : Fin m, j ≠ q → z j = x j := fun hall => hx <| by
      have heq : x = Function.update z q (x q) := funext fun j => by
        by_cases hj : j = q
        · subst hj
          simp
        · simp [Function.update_of_ne hj, (hall j hj).symm]
      rw [heq]
      cases x q <;> simp [S]
    rw [ite_eq_right hbad, zero_mul]

/-- Reindexing a Hadamard-expansion sum over bit-strings agreeing with `z` outside `L` when
updating a fresh coordinate `q ∉ L` to `b`. -/
private theorem sum_hadamard_update_bit {m : ℕ} (q : Fin m) (L : List (Fin m)) (hq : q ∉ L)
    (ψ : Qubits m) (z : Fin m → Bool) (b : Bool) :
    (∑ x : Fin m → Bool,
      if ∀ r, r ∉ L → x r = z r then
        (∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ)) * (signVal (z q && b) : ℂ) *
          ψ.ofLp (Function.update x q b)
      else 0) =
    ∑ y : Fin m → Bool,
      if (∀ r, r ∉ q :: L → y r = z r) ∧ y q = b then
        (∏ r ∈ insert q L.toFinset, (signVal (z r && y r) : ℂ)) * ψ.ofLp y
      else 0 := by
  classical
  have hq_not : q ∉ L.toFinset := by simpa using hq
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => Function.update x q b)
    (fun x hx => mem_filter.2 ⟨mem_univ _, fun r hr => by
        have hrq : r ≠ q := fun h => hr (by simp [h])
        have hrL : r ∉ L := fun h => hr (by simp [h])
        simp [Function.update_of_ne hrq, (mem_filter.1 hx).2 r hrL],
      by simp⟩)
    (fun x₁ hx₁ x₂ hx₂ heq => funext fun r => by
      by_cases hr : r = q
      · subst hr
        rw [(mem_filter.1 hx₁).2 r hq, (mem_filter.1 hx₂).2 r hq]
      · simpa [Function.update_of_ne hr] using congrFun heq r)
    (fun y hy => ⟨Function.update y q (z q), mem_filter.2 ⟨mem_univ _, fun r hr => by
        by_cases hrq : r = q
        · subst hrq
          simp
        · simp [Function.update_of_ne hrq, (mem_filter.1 hy).2.1 r (by simp [hrq, hr])]⟩,
      funext fun r => by
        by_cases hrq : r = q
        · subst hrq
          simp [(mem_filter.1 hy).2.2]
        · simp [Function.update_of_ne hrq]⟩)
    (fun x _ => by
      rw [Finset.prod_insert hq_not]
      have hprod : ∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ) =
          ∏ r ∈ L.toFinset, (signVal (z r && Function.update x q b r) : ℂ) :=
        prod_congr rfl fun r hr => by
          have hrq : r ≠ q := fun h => hq_not (h ▸ hr)
          simp [Function.update_of_ne hrq]
      rw [hprod]
      simp only [Function.update_self]
      ring)

/-- Applying a nodup list of single-qubit Hadamard gates expands as a sum over bit assignments on
the list, leaving coordinates outside the list fixed. -/
private theorem eval_hadamard_list {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup) (ψ : Qubits m)
    (z : Fin m → Bool) :
    (Circuit.eval (L.map fun q => (⟨1, Gate.hadamard, wire1 q⟩ : PlacedGate m)) ψ).ofLp z =
      (((1 / √2 : ℝ) : ℂ) ^ L.length) *
        ∑ x : Fin m → Bool,
          if ∀ q, q ∉ L → x q = z q then
            (∏ q ∈ L.toFinset, (signVal (z q && x q) : ℂ)) * ψ.ofLp x
          else 0 := by
  classical
  induction L generalizing ψ z with
  | nil =>
    simp only [List.map_nil, Circuit.eval_nil, List.length_nil, pow_zero, one_mul,
      List.not_mem_nil, not_false_eq_true, forall_true_left, List.toFinset_nil, prod_empty]
    have huniq : ∀ x : Fin m → Bool, (∀ q, x q = z q) ↔ x = z := fun x => funext_iff.symm
    simp_rw [huniq]
    simp
  | cons q L ih =>
    have hnd' := List.nodup_cons.1 hnd
    rw [List.map_cons, Circuit.eval_cons, ih hnd'.2]
    simp only [List.length_cons, pow_succ, List.toFinset_cons]
    have hinner (x : Fin m → Bool) :
        (if ∀ r, r ∉ L → x r = z r then
          (∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ)) *
            ((⟨1, Gate.hadamard, wire1 q⟩ : PlacedGate m).eval ψ).ofLp x else 0) =
        ((1 / √2 : ℝ) : ℂ) *
          ((if ∀ r, r ∉ L → x r = z r then
              (∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ)) * ψ.ofLp (Function.update x q false)
            else 0) +
           (if ∀ r, r ∉ L → x r = z r then
              (∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ)) * (signVal (z q) : ℂ) *
                ψ.ofLp (Function.update x q true) else 0)) := by
      by_cases hx : ∀ r, r ∉ L → x r = z r
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, eval_wire1_hadamard, hx q hnd'.1]
        ring
      · simp [hx]
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsplitF := sum_hadamard_update_bit q L hnd'.1 ψ z false
    have hsplitT := sum_hadamard_update_bit q L hnd'.1 ψ z true
    have hbF : (signVal false : ℂ) = 1 := by simp
    simp only [Bool.and_false, hbF, mul_one] at hsplitF
    simp only [Bool.and_true] at hsplitT
    rw [hsplitF, hsplitT, ← Finset.sum_add_distrib]
    have hcombine (y : Fin m → Bool) :
        (if (∀ r, r ∉ q :: L → y r = z r) ∧ y q = false then
          (∏ r ∈ insert q L.toFinset, (signVal (z r && y r) : ℂ)) * ψ.ofLp y else 0) +
        (if (∀ r, r ∉ q :: L → y r = z r) ∧ y q = true then
          (∏ r ∈ insert q L.toFinset, (signVal (z r && y r) : ℂ)) * ψ.ofLp y else 0) =
        if ∀ r, r ∉ q :: L → y r = z r then
          (∏ r ∈ insert q L.toFinset, (signVal (z r && y r) : ℂ)) * ψ.ofLp y else 0 := by
      by_cases hy : ∀ r, r ∉ q :: L → y r = z r
      · cases hyq : y q
        · rw [ite_eq_left ⟨hy, rfl⟩, ite_eq_right (by simp), ite_eq_left hy, add_zero]
        · rw [ite_eq_right (by simp), ite_eq_left ⟨hy, rfl⟩, ite_eq_left hy, zero_add]
      · rw [ite_eq_right (fun h => hy h.1), ite_eq_right (fun h => hy h.1),
          ite_eq_right hy, add_zero]
    simp_rw [hcombine]
    ring

/-- Action of a general placed 2-qubit gate `U : Gate 2` on distinct wires `(q₀, q₁)`. -/
private theorem eval_wire2 {m : ℕ} (q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (U : Gate 2) (ψ : Qubits m)
    (z : Fin m → Bool) :
    ((⟨2, U, wire2 q₀ q₁ h⟩ : PlacedGate m).eval ψ).ofLp z =
      ∑ b₀ : Bool, ∑ b₁ : Bool,
        (U : Matrix _ _ ℂ) ![z q₀, z q₁] ![b₀, b₁] *
          ψ.ofLp (Function.update (Function.update z q₀ b₀) q₁ b₁) := by
  classical
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    placed_wire2_matrix_apply]
  let upd (b : Bool × Bool) : Fin m → Bool := Function.update (Function.update z q₀ b.1) q₁ b.2
  have hupd_inj : Function.Injective upd := fun ⟨_, _⟩ ⟨_, _⟩ heq =>
    Prod.ext (by simpa [upd, Function.update_of_ne h] using congrFun heq q₀)
      (by simpa [upd] using congrFun heq q₁)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image upd))]
  · rw [Finset.sum_image (fun _ _ _ _ hab => hupd_inj hab), Fintype.sum_prod_type]
    refine sum_congr rfl fun b₀ _ => sum_congr rfl fun b₁ _ => ?_
    have hcond : ∀ j : Fin m, j ≠ q₀ → j ≠ q₁ → z j = upd (b₀, b₁) j := fun j h0 h1 => by
      simp [upd, Function.update_of_ne h0, Function.update_of_ne h1]
    rw [ite_eq_left hcond]
    simp only [upd, Function.update_self, Function.update_of_ne h]
  · intro x _ hx
    have hbad : ¬ ∀ j, j ≠ q₀ → j ≠ q₁ → z j = x j :=
      fun hall => hx <| mem_image.2 ⟨(x q₀, x q₁), mem_univ _, funext fun j => by
        by_cases hj1 : j = q₁
        · subst hj1
          simp [upd]
        · by_cases hj0 : j = q₀
          · subst hj0
            simp [upd, Function.update_of_ne h]
          · simp [upd, Function.update_of_ne hj1, Function.update_of_ne hj0, hall j hj0 hj1]⟩
    rw [ite_eq_right hbad, zero_mul]

/-- Action of a single `Gate.cz` gate on distinct wires `(q₀, q₁)`. -/
private theorem eval_wire2_cz {m : ℕ} (q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (ψ : Qubits m)
    (z : Fin m → Bool) :
    ((⟨2, Gate.cz, wire2 q₀ q₁ h⟩ : PlacedGate m).eval ψ).ofLp z =
      (signVal (z q₀ && z q₁) : ℂ) * ψ.ofLp z := by
  rw [eval_wire2]
  simp only [Gate.cz_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_bool]
  have hu0 {b : Bool} (hb : b = z q₀) : Function.update z q₀ b = z :=
    hb ▸ Function.update_eq_self q₀ z
  have hu1 {b : Bool} (hb : b = z q₁) : Function.update z q₁ b = z :=
    hb ▸ Function.update_eq_self q₁ z
  cases hz0 : z q₀ <;> cases hz1 : z q₁ <;>
    simp [hu0 hz0.symm, hu1 hz1.symm]

private theorem place_hadamard_fin2_apply (q r : Fin 2) (hne : q ≠ r) (y x : Fin 2 → Bool) :
    (place (wire1 q) Gate.hadamard : Matrix _ _ ℂ) y x =
      if y r = x r then ((1 / √2 : ℝ) : ℂ) * (signVal (y q && x q) : ℂ) else 0 := by
  simp only [place_apply]
  change (if ∀ j : Fin 2, (¬∃ _ : Fin 1, q = j) → y j = x j then
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => y q) (fun _ => x q) else 0) = _
  have hiff : (∀ j : Fin 2, (¬∃ _ : Fin 1, q = j) → y j = x j) ↔ y r = x r := by
    constructor
    · intro h; exact h r (by rintro ⟨_, h0⟩; exact hne h0)
    · intro h j hj
      have hjr : j = r := by fin_cases q <;> fin_cases r <;> fin_cases j <;> simp_all
      exact hjr ▸ h
  by_cases h : y r = x r
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    simp only [Gate.hadamard_apply, signVal]
    cases y q <;> cases x q <;> simp
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

private theorem hadamardLeftGate_apply (y x : Fin 2 → Bool) :
    (hadamardLeftGate : Matrix _ _ ℂ) y x =
      if y 1 = x 1 then ((1 / √2 : ℝ) : ℂ) * (signVal (y 0 && x 0) : ℂ) else 0 :=
  place_hadamard_fin2_apply 0 1 (by decide) y x

private theorem hadamardRightGate_apply (y x : Fin 2 → Bool) :
    (hadamardRightGate : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then ((1 / √2 : ℝ) : ℂ) * (signVal (y 1 && x 1) : ℂ) else 0 :=
  place_hadamard_fin2_apply 1 0 (by decide) y x

private theorem signZ_eq (b : Bool) : (signVal b : ℂ) = if b then -1 else 1 := by
  cases b <;> simp [signVal]

private def rowEntryZ : Fin 3 → Bool → Bool → Bool → Bool → ℤ
  | 0, z₀, z₁, x₀, x₁ => if (z₀ && x₁) ^^ (z₁ && x₀) then -1 else 1
  | 1, z₀, z₁, x₀, x₁ => if z₀ = x₀ ∧ z₁ = x₁ then 1 else 0
  | 2, z₀, z₁, x₀, x₁ => if (z₁ && x₀) ^^ ((z₀ ^^ x₀) && x₁) then -1 else 1

private noncomputable def rowScale : Fin 3 → ℂ
  | 0 => (1 / 2 : ℂ) | 1 => 1 | 2 => (1 / 2 : ℂ)

private def colEntryZ : Fin 3 → Bool → Bool → Bool → Bool → ℤ
  | 0, z₀, z₁, x₀, x₁ => if z₁ = x₀ then (if z₀ && x₁ then -1 else 1) else 0
  | 1, z₀, z₁, x₀, x₁ => if z₁ = x₁ then (if z₀ && x₀ then -1 else 1) else 0
  | 2, z₀, z₁, x₀, x₁ => if z₁ = (x₀ ^^ x₁) then (if z₀ && x₀ then -1 else 1) else 0

private theorem inv_sqrt_two_mul_self :
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul]
  simp only [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem mul_ofPerm_apply (σ : Equiv.Perm (Fin 2 → Bool))
    (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y x : Fin 2 → Bool) :
    (A * (Gate.ofPerm σ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) y x = A y (σ x) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ x)]
  · simp [Gate.ofPerm_apply]
  · intro u hu; simp [Gate.ofPerm_apply, hu]

private theorem mul_swap_apply (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (y x : Fin 2 → Bool) :
    (A * (Gate.swap : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) y x = A y ![x 1, x 0] := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ![x 1, x 0]]
  · simp [Gate.swap_apply]
  · intro u hu
    simp only [Gate.swap_apply]
    rw [ite_eq_right hu, mul_zero]

private theorem swap_mul_apply (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (y x : Fin 2 → Bool) :
    ((Gate.swap : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) * A) y x = A ![y 1, y 0] x := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ![y 1, y 0]]
  · have hy : y = ![(![y 1, y 0] : Fin 2 → Bool) 1, (![y 1, y 0] : Fin 2 → Bool) 0] := by
      ext i; fin_cases i <;> rfl
    rw [Gate.swap_apply, ite_eq_left hy, one_mul]
  · intro u hu
    have hne : y ≠ ![u 1, u 0] := fun h => hu (by ext i; fin_cases i <;> simp [h])
    simp only [Gate.swap_apply]
    rw [ite_eq_right hne, zero_mul]

private theorem mul_cnot_apply (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y x : Fin 2 → Bool) :
    (A * (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) y x =
      A y (Function.update x 1 (x 1 ^^ x 0)) :=
  mul_ofPerm_apply _ A y x

private theorem hadamardLeft_mul_hadamardRight (z₀ z₁ x₀ x₁ : Bool) :
    ((hadamardLeftGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
        (hadamardRightGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) ![z₀, z₁] ![x₀, x₁] =
      (1 / 2 : ℂ) * (signVal ((z₀ && x₀) ^^ (z₁ && x₁)) : ℂ) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (![x₀, z₁] : Fin 2 → Bool)]
  · simp only [hadamardLeftGate_apply, hadamardRightGate_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte]
    rw [mul_mul_mul_comm, inv_sqrt_two_mul_self, ← ofReal_signVal_xor]
  · intro u hu
    rw [hadamardLeftGate_apply, hadamardRightGate_apply]
    by_cases h1 : z₁ = u 1
    · by_cases h0 : u 0 = x₀
      · exact absurd (funext fun i => match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1.symm) hu
      · simp [h0]
    · simp [h1]

private theorem rowGate_apply (r : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    (rowGate r : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] =
      rowScale r * (rowEntryZ r z₀ z₁ x₀ x₁ : ℂ) := by
  fin_cases r
  · simp only [rowGate, rowScale, rowEntryZ, Submonoid.coe_mul, mul_swap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hadamardLeft_mul_hadamardRight, signZ_eq,
      apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one]
  · have hiff : (![z₀, z₁] : Fin 2 → Bool) = ![x₀, x₁] ↔ z₀ = x₀ ∧ z₁ = x₁ :=
      ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩,
        fun ⟨h0, h1⟩ => funext fun i => match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1⟩
    simp only [rowGate, rowScale, rowEntryZ, Submonoid.coe_one, Matrix.one_apply, one_mul, hiff]
    split_ifs <;> norm_num
  · simp only [rowGate, rowScale, rowEntryZ, Submonoid.coe_mul]
    rw [Matrix.mul_apply, Fintype.sum_eq_single (![x₀, z₀ ^^ x₀] : Fin 2 → Bool)]
    · rw [mul_cnot_apply, swap_mul_apply, hadamardLeftGate_apply, hadamardRightGate_apply]
      have hxor : ((z₀ ^^ x₀) ^^ x₀) = z₀ := by cases z₀ <;> cases x₀ <;> rfl
      simp only [Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_ne_one, ↓reduceIte, hxor]
      rw [mul_mul_mul_comm, inv_sqrt_two_mul_self, ← ofReal_signVal_xor, signZ_eq]
      split_ifs <;> norm_num
    · intro u hu
      rw [mul_cnot_apply, swap_mul_apply, hadamardLeftGate_apply, hadamardRightGate_apply]
      simp only [Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_ne_one, ↓reduceIte]
      by_cases h0 : u 0 = x₀
      · by_cases h1 : z₀ = (u 1 ^^ u 0)
        · have hu1 : u 1 = (z₀ ^^ x₀) := by rw [h1, h0]; cases u 1 <;> cases x₀ <;> rfl
          exact absurd (funext fun i => match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => hu1) hu
        · simp [h1]
      · simp [h0]

private theorem colGate_apply (c : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    (colGate c : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] =
      ((1 / √2 : ℝ) : ℂ) * (colEntryZ c z₀ z₁ x₀ x₁ : ℂ) := by
  fin_cases c
  · simp only [colGate, colEntryZ, Submonoid.coe_mul, swap_mul_apply,
      hadamardRightGate_apply, Matrix.cons_val_zero, Matrix.cons_val_one, signZ_eq]
    split_ifs <;> simp
  · simp only [colGate, colEntryZ, hadamardLeftGate_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, signZ_eq]
    split_ifs <;> simp
  · simp only [colGate, colEntryZ, Submonoid.coe_mul, mul_cnot_apply,
      hadamardLeftGate_apply, Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_ne_one, ↓reduceIte, Bool.xor_comm x₁ x₀, signZ_eq]
    split_ifs <;> simp

/-- Local Alice and Bob involution identities across all 9 cells `(r, c) ∈ Fin 3 × Fin 3`. -/
private theorem rowGate_involution (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    let m := bgkSymp r c
    let ySign : ℂ := if m.x₀ && m.z₀ && m.x₁ && m.z₁ then -1 else 1
    (signVal ((m.z₀ && x₀) ^^ (m.z₁ && x₁)) : ℂ) *
      (rowGate r : Matrix _ _ ℂ) ![z₀, z₁] ![x₀ ^^ m.x₀, x₁ ^^ m.x₁] =
    ySign * (signVal (Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, z₀ ^^ z₁) c) : ℂ) *
      (rowGate r : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] := by
  dsimp only
  rw [rowGate_apply, rowGate_apply, signZ_eq, signZ_eq]
  have hZ : ∀ (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool),
      let m := bgkSymp r c
      (if (m.z₀ && x₀) ^^ (m.z₁ && x₁) then (-1 : ℤ) else 1) *
        rowEntryZ r z₀ z₁ (x₀ ^^ m.x₀) (x₁ ^^ m.x₁) =
      (if m.x₀ && m.z₀ && m.x₁ && m.z₁ then (-1 : ℤ) else 1) *
        (if Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, z₀ ^^ z₁) c then (-1 : ℤ) else 1) *
        rowEntryZ r z₀ z₁ x₀ x₁ := by decide
  have hC := congrArg (Int.cast : ℤ → ℂ) (hZ r c z₀ z₁ x₀ x₁)
  simp only [Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] at hC
  linear_combination rowScale r * hC

private theorem colGate_involution (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    let m := bgkSymp r c
    let ySign : ℂ := if m.x₀ && m.z₀ && m.x₁ && m.z₁ then -1 else 1
    (signVal ((m.z₀ && x₀) ^^ (m.z₁ && x₁)) : ℂ) *
      (colGate c : Matrix _ _ ℂ) ![z₀, z₁] ![x₀ ^^ m.x₀, x₁ ^^ m.x₁] =
    ySign *
      (signVal (Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, (z₀ ^^ z₁) ^^ decide (c = 2)) r) : ℂ) *
      (colGate c : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] := by
  dsimp only
  rw [colGate_apply, colGate_apply, signZ_eq, signZ_eq]
  have hZ : ∀ (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool),
      let m := bgkSymp r c
      (if (m.z₀ && x₀) ^^ (m.z₁ && x₁) then (-1 : ℤ) else 1) *
        colEntryZ c z₀ z₁ (x₀ ^^ m.x₀) (x₁ ^^ m.x₁) =
      (if m.x₀ && m.z₀ && m.x₁ && m.z₁ then (-1 : ℤ) else 1) *
        (if Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, (z₀ ^^ z₁) ^^ decide (c = 2)) r
          then (-1 : ℤ) else 1) *
        colEntryZ c z₀ z₁ x₀ x₁ := by decide
  have hC := congrArg (Int.cast : ℤ → ℂ) (hZ r c z₀ z₁ x₀ x₁)
  simp only [Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] at hC
  linear_combination ((1 / √2 : ℝ) : ℂ) * hC

/-- Graph-state edge-sign factor on `bgkQubits N` (product of `(-1)^{x_{t, w} ∧ x_{t, w+1}}`
over both tracks `t ∈ Fin 2` and all edges `w < 2 * N - 2`). -/
private noncomputable def bgkEdgeSign (N : ℕ) (x : Fin (bgkQubits N) → Bool) : ℂ :=
  ∏ t : Fin 2, ∏ j : Fin (N - 1),
    (signVal (x (bgkTrackQubit N t ⟨2 * j.val, by have := j.isLt; omega⟩) &&
      x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
    (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
      x (bgkTrackQubit N t ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)

/-- Evaluating a mapped list of `CZ` gates over `List.finRange` equals the `Finset.univ` product. -/
private theorem eval_cz_finRange {m k : ℕ} (w₀ w₁ : Fin k → Fin m) (hne : ∀ j, w₀ j ≠ w₁ j)
    (ψ : Qubits m) (x : Fin m → Bool) :
    (Circuit.eval ((List.finRange k).map fun j =>
        (⟨2, Gate.cz, wire2 (w₀ j) (w₁ j) (hne j)⟩ : PlacedGate m)) ψ).ofLp x =
      (∏ j : Fin k, (signVal (x (w₀ j) && x (w₁ j)) : ℂ)) * ψ.ofLp x := by
  have hgen : ∀ (L : List (Fin k)) (φ : Qubits m),
      (Circuit.eval (L.map fun j =>
        (⟨2, Gate.cz, wire2 (w₀ j) (w₁ j) (hne j)⟩ : PlacedGate m)) φ).ofLp x =
      (L.map fun j => (signVal (x (w₀ j) && x (w₁ j)) : ℂ)).prod * φ.ofLp x := by
    intro L
    induction L with
    | nil => intro φ; simp
    | cons j L ih =>
      intro φ
      rw [List.map_cons, Circuit.eval_cons, ih, eval_wire2_cz, List.map_cons, List.prod_cons]
      ring
  exact hgen (List.finRange k) ψ

private theorem eval_cz_even_track (N : ℕ) (t : Fin 2) (ψ : Qubits (bgkQubits N))
    (x : Fin (bgkQubits N) → Bool) :
    (Circuit.eval (bgkEvenCZTrack N t) ψ).ofLp x =
      (∏ j : Fin (N - 1),
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val, by have := j.isLt; omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ)) * ψ.ofLp x :=
  eval_cz_finRange _ _ _ ψ x

private theorem eval_cz_odd_track (N : ℕ) (t : Fin 2) (ψ : Qubits (bgkQubits N))
    (x : Fin (bgkQubits N) → Bool) :
    (Circuit.eval (bgkOddCZTrack N t) ψ).ofLp x =
      (∏ j : Fin (N - 1),
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) * ψ.ofLp x :=
  eval_cz_finRange _ _ _ ψ x

/-- State after Layers 1–3 (`H` on all qubits, then even `CZ` and odd `CZ` on both tracks):
exact uniform graph state `2^{-(4N-2)/2} * bgkEdgeSign N x`. -/
private theorem eval_layers123 (N : ℕ) (x : Fin (bgkQubits N) → Bool) :
    (Circuit.eval (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N) (ket (fun _ => false))).ofLp x =
      (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) * bgkEdgeSign N x := by
  rw [Circuit.eval_append, Circuit.eval_append]
  simp only [bgkLayer3, bgkLayer2, Circuit.eval_append, eval_cz_odd_track, eval_cz_even_track]
  have hL1 : (Circuit.eval (bgkLayer1 N) (ket (fun _ => false))).ofLp x =
      (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) := by
    rw [bgkLayer1, eval_hadamard_list _ (List.nodup_finRange _)]
    have hsum : (∑ y : Fin (bgkQubits N) → Bool,
          if ∀ q, q ∉ List.finRange (bgkQubits N) → y q = x q then
            (∏ q ∈ (List.finRange (bgkQubits N)).toFinset, (signVal (x q && y q) : ℂ)) *
              (ket (fun _ => false)).ofLp y
          else 0) = 1 := by
      trans (∑ y : Fin (bgkQubits N) → Bool,
          (∏ q ∈ (List.finRange (bgkQubits N)).toFinset, (signVal (x q && y q) : ℂ)) *
            if y = fun _ => false then (1 : ℂ) else 0)
      · refine sum_congr rfl fun y _ => ?_
        rw [ite_eq_left (fun q hq => False.elim (hq (List.mem_finRange q))), ket_apply]
      · simp [signVal]
    rw [List.length_finRange, hsum, mul_one]
  rw [hL1, bgkEdgeSign, Fin.prod_univ_two, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- Commutation of disjoint placed gates. -/
private theorem eval_comm_of_disjoint {m : ℕ} {g₁ g₂ : PlacedGate m}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) (ψ : Qubits m) :
    g₁.eval (g₂.eval ψ) = g₂.eval (g₁.eval ψ) := by
  simp only [PlacedGate.eval, ← unitaryEquiv_mul, PlacedGate.matrix_comm_of_disjoint hdisj]

/-- Reordering a disjoint layer by any `List.Perm` preserves `Circuit.eval`. -/
private theorem eval_perm_of_disjoint {m : ℕ} {L₁ L₂ : List (PlacedGate m)}
    (hperm : L₁.Perm L₂) (hdisj : IsDisjointLayer L₁) (ψ : Qubits m) :
    Circuit.eval L₁ ψ = Circuit.eval L₂ ψ := by
  induction hperm generalizing ψ with
  | nil => rfl
  | cons g _ ih =>
    simp only [Circuit.eval_cons]
    exact ih (List.pairwise_cons.1 hdisj).2 _
  | swap g₁ g₂ L =>
    have hd := List.pairwise_cons.1 hdisj
    have hg : ∀ i j, g₂.wires i ≠ g₁.wires j := hd.1 g₁ List.mem_cons_self
    simp only [Circuit.eval_cons]
    rw [eval_comm_of_disjoint hg]
  | trans h₁₂ h₂₃ ih₁ ih₂ =>
    have hdisj₂ : IsDisjointLayer _ :=
      (h₁₂.pairwise_iff (fun {a b} hab i j => (hab j i).symm)).1 hdisj
    exact (ih₁ hdisj ψ).trans (ih₂ hdisj₂ ψ)

/-- Internal path Hadamard wires strictly between `2 * i₁` and `2 * i₂` on both tracks. -/
private def bgkInternalWires (N : ℕ) (i₁ i₂ : Fin N) : List (Fin (bgkQubits N)) :=
  ((List.finRange (2 * N - 1)).filter fun w =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val).flatMap fun w =>
    [bgkTrackQubit N 0 w, bgkTrackQubit N 1 w]

private theorem nodup_bgkInternalWires (N : ℕ) (i₁ i₂ : Fin N) :
    (bgkInternalWires N i₁ i₂).Nodup := by
  unfold bgkInternalWires
  rw [List.nodup_flatMap]
  refine ⟨fun w _ => ?_, ?_⟩
  · simp [bgkTrackQubit_ne_track]
  · refine ((List.nodup_finRange _).filter _).imp fun {w₁ w₂} hne q hq₁ hq₂ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₁ hq₂
    rcases hq₁ with rfl | rfl <;> rcases hq₂ with h | h <;>
      exact hne (bgkTrackQubit_inj h).2

/-- Every gate in `bgkLayer4` has positive arity (`1` or `2`). -/
private theorem bgkLayer4_arity_pos (N : ℕ) (τ : Fin N → BGKSiteTag)
    {g : PlacedGate (bgkQubits N)} (hg : g ∈ bgkLayer4 N τ) : 0 < g.arity := by
  simp only [bgkLayer4, List.mem_flatMap, List.mem_finRange, true_and] at hg
  obtain ⟨s, hs⟩ := hg
  unfold bgkSiteLayer4 at hs
  cases hτ : τ s with
  | off => simp [hτ] at hs
  | path =>
    simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl) | hodd
    · exact Nat.one_pos
    · exact Nat.one_pos
    · split_ifs at hodd with hlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hodd
        rcases hodd with rfl | rfl <;> exact Nat.one_pos
      · simp at hodd
  | alice r =>
    simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | hodd
    · exact Nat.zero_lt_two
    · split_ifs at hodd with hlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hodd
        rcases hodd with rfl | rfl <;> exact Nat.one_pos
      · simp at hodd
  | bob c =>
    simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    exact Nat.zero_lt_two

private theorem image_wire1_wires {m : ℕ} (q : Fin m) (U : Gate 1) :
    Finset.univ.image (⟨1, U, wire1 q⟩ : PlacedGate m).wires = {q} := by
  ext x
  constructor
  · intro hx; obtain ⟨_, -, rfl⟩ := mem_image.1 hx; exact mem_singleton.2 rfl
  · intro hx; rw [mem_singleton.1 hx]; exact mem_image.2 ⟨(0 : Fin 1), mem_univ _, rfl⟩

/-- Helper: `⟨1, U, wire1 q₁⟩ = ⟨1, U, wire1 q₂⟩` implies `q₁ = q₂`. -/
private theorem wire1_placed_inj {m : ℕ} {q₁ q₂ : Fin m} {U : Gate 1}
    (h : (⟨1, U, wire1 q₁⟩ : PlacedGate m) = ⟨1, U, wire1 q₂⟩) : q₁ = q₂ := by
  have hw := congrArg (fun g : PlacedGate m => Finset.univ.image g.wires) h
  rw [image_wire1_wires, image_wire1_wires, Finset.singleton_inj] at hw
  exact hw

/-- Helper: `⟨1, U, wire1 q⟩ ≠ ⟨2, V, wire2 q₀ q₁ h⟩` (different arities `1 ≠ 2`). -/
private theorem wire1_placed_ne_wire2 {m : ℕ} (q q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (U : Gate 1)
    (V : Gate 2) :
    (⟨1, U, wire1 q⟩ : PlacedGate m) ≠ ⟨2, V, wire2 q₀ q₁ h⟩ := fun heq => by
  have har := congrArg PlacedGate.arity heq
  simp at har

/-- A pairwise wire-disjoint layer of positive-arity gates has no duplicate gates. -/
private theorem isDisjointLayer_nodup {m : ℕ} {L : List (PlacedGate m)}
    (hd : IsDisjointLayer L) (har : ∀ g ∈ L, 0 < g.arity) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons]
    have hd' := List.pairwise_cons.1 hd
    refine ⟨fun hmem => ?_, ih hd'.2 fun g hg => har g (List.mem_cons_of_mem _ hg)⟩
    have hpos := har a List.mem_cons_self
    exact hd'.1 a hmem ⟨0, hpos⟩ ⟨0, hpos⟩ rfl

/-- Membership characterization of `bgkLayer4` on a valid input `bgkInputTag N i₁ i₂ r c`: a gate
belongs to Layer 4 iff it is an internal path Hadamard, Alice's `rowGate r`, or Bob's `colGate c`.
-/
private theorem mem_bgkLayer4_valid_iff (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (r c : Fin 3)
    (g : PlacedGate (bgkQubits N)) :
    g ∈ bgkLayer4 N (bgkInputTag N i₁ i₂ r c) ↔
      g ∈ ((bgkInternalWires N i₁ i₂).map (fun q => ⟨1, Gate.hadamard, wire1 q⟩) ++
        [⟨2, rowGate r, wire2 (bgkTrackQubit N 0 (bgkSitePos N i₁))
            (bgkTrackQubit N 1 (bgkSitePos N i₁)) (bgkTrackQubit_ne_track N (bgkSitePos N i₁))⟩,
         ⟨2, colGate c, wire2 (bgkTrackQubit N 0 (bgkSitePos N i₂))
            (bgkTrackQubit N 1 (bgkSitePos N i₂))
            (bgkTrackQubit_ne_track N (bgkSitePos N i₂))⟩]) := by
  simp only [bgkLayer4, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, bgkInternalWires]
  have hmem_int : ∀ (t : Fin 2) (w : Fin (2 * N - 1)), 2 * i₁.val < w.val → w.val < 2 * i₂.val →
      ∃ q, (∃ w' ∈ (List.finRange (2 * N - 1)).filter
            (fun w => decide (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val)),
          q = bgkTrackQubit N 0 w' ∨ q = bgkTrackQubit N 1 w') ∧
        (⟨1, Gate.hadamard, wire1 q⟩ : PlacedGate (bgkQubits N)) =
          ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t w)⟩ := fun t w h1 h2 => by
    refine ⟨bgkTrackQubit N t w, ⟨w, ?_, by fin_cases t <;> simp⟩, rfl⟩
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  constructor
  · rintro ⟨s, hs⟩
    unfold bgkSiteLayer4 at hs
    by_cases hs1 : s = i₁
    · subst hs1
      have htag : bgkInputTag N s i₂ r c s = .alice r := by simp [bgkInputTag]
      have hsn : s.val + 1 < N := by have := i₂.isLt; omega
      simp only [htag, hsn, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hmem_int 0 ⟨2 * s.val + 1, by omega⟩ (by simp) (by simp; omega))
      · exact Or.inl (hmem_int 1 ⟨2 * s.val + 1, by omega⟩ (by simp) (by simp; omega))
    · by_cases hs2 : s = i₂
      · subst hs2
        have htag : bgkInputTag N i₁ s r c s = .bob c := by simp [bgkInputTag, hs1]
        simp only [htag, List.mem_cons, List.not_mem_nil, or_false] at hs
        exact Or.inr (Or.inr hs)
      · by_cases hmid : i₁ < s ∧ s < i₂
        · have htag : bgkInputTag N i₁ i₂ r c s = .path := by simp [bgkInputTag, hs1, hs2, hmid]
          have hsn : s.val + 1 < N := by have := i₂.isLt; omega
          simp only [htag, hsn, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hs
          rcases hs with (rfl | rfl) | (rfl | rfl)
          · exact Or.inl (hmem_int 0 (bgkSitePos N s) (by dsimp [bgkSitePos]; omega)
              (by dsimp [bgkSitePos]; omega))
          · exact Or.inl (hmem_int 1 (bgkSitePos N s) (by dsimp [bgkSitePos]; omega)
              (by dsimp [bgkSitePos]; omega))
          · exact Or.inl (hmem_int 0 ⟨2 * s.val + 1, by omega⟩ (by simp; omega) (by simp; omega))
          · exact Or.inl (hmem_int 1 ⟨2 * s.val + 1, by omega⟩ (by simp; omega) (by simp; omega))
        · have htag : bgkInputTag N i₁ i₂ r c s = .off := by simp [bgkInputTag, hs1, hs2, hmid]
          simp [htag] at hs
  · rintro (⟨q, ⟨w, hw, hqw⟩, rfl⟩ | rfl | rfl)
    · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hw
      have hi₂ := i₂.isLt
      let s : Fin N := ⟨w.val / 2, by omega⟩
      refine ⟨s, ?_⟩
      unfold bgkSiteLayer4
      have hsn : s.val + 1 < N := by dsimp only [s]; omega
      by_cases hs1 : s = i₁
      · have htag : bgkInputTag N i₁ i₂ r c s = .alice r := by simp [bgkInputTag, hs1]
        have hw_odd : w = ⟨2 * s.val + 1, by omega⟩ := Fin.ext (by
          have : s.val = i₁.val := congrArg Fin.val hs1
          dsimp only [s] at this ⊢
          omega)
        rw [hw_odd] at hqw
        simp only [htag, hsn, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false]
        rcases hqw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hs2 : s ≠ i₂ := fun h => by
          have : s.val = i₂.val := congrArg Fin.val h
          dsimp only [s] at this
          omega
        have hmid : i₁ < s ∧ s < i₂ := ⟨by
          have : s.val ≠ i₁.val := fun h => hs1 (Fin.ext h)
          change i₁.val < s.val
          dsimp only [s] at this ⊢
          omega,
          by change s.val < i₂.val; dsimp only [s]; omega⟩
        have htag : bgkInputTag N i₁ i₂ r c s = .path := by simp [bgkInputTag, hs1, hs2, hmid]
        simp only [htag, hsn, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false]
        by_cases hev : w.val % 2 = 0
        · have hwe : w = bgkSitePos N s := Fin.ext (by dsimp only [bgkSitePos, s]; omega)
          rw [hwe] at hqw
          rcases hqw with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
        · have hwo : w = ⟨2 * s.val + 1, by omega⟩ := Fin.ext (by dsimp only [s]; omega)
          rw [hwo] at hqw
          rcases hqw with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    · refine ⟨i₁, ?_⟩
      have htag : bgkInputTag N i₁ i₂ r c i₁ = .alice r := by simp [bgkInputTag]
      simp [bgkSiteLayer4, htag]
    · refine ⟨i₂, ?_⟩
      have hne : i₂ ≠ i₁ := hlt.ne'
      have htag : bgkInputTag N i₁ i₂ r c i₂ = .bob c := by simp [bgkInputTag, hne]
      simp [bgkSiteLayer4, htag]

/-- Layer 4 on a valid input `bgkInputTag N i₁ i₂ r c` (`i₁ < i₂`) is a permutation of:
internal path Hadamards `bgkInternalWires N i₁ i₂`, Alice's `rowGate r` at `i₁`, and Bob's
`colGate c` at `i₂`. -/
private theorem bgkLayer4_perm (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (r c : Fin 3) :
    (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)).Perm
      ((bgkInternalWires N i₁ i₂).map (fun q => ⟨1, Gate.hadamard, wire1 q⟩) ++
       [⟨2, rowGate r, wire2 (bgkTrackQubit N 0 (bgkSitePos N i₁))
           (bgkTrackQubit N 1 (bgkSitePos N i₁)) (bgkTrackQubit_ne_track N (bgkSitePos N i₁))⟩,
        ⟨2, colGate c, wire2 (bgkTrackQubit N 0 (bgkSitePos N i₂))
           (bgkTrackQubit N 1 (bgkSitePos N i₂))
           (bgkTrackQubit_ne_track N (bgkSitePos N i₂))⟩]) := by
  let gA : PlacedGate (bgkQubits N) :=
    ⟨2, rowGate r, wire2 (bgkTrackQubit N 0 (bgkSitePos N i₁))
      (bgkTrackQubit N 1 (bgkSitePos N i₁)) (bgkTrackQubit_ne_track N (bgkSitePos N i₁))⟩
  let gB : PlacedGate (bgkQubits N) :=
    ⟨2, colGate c, wire2 (bgkTrackQubit N 0 (bgkSitePos N i₂))
      (bgkTrackQubit N 1 (bgkSitePos N i₂)) (bgkTrackQubit_ne_track N (bgkSitePos N i₂))⟩
  have hndL : (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)).Nodup :=
    isDisjointLayer_nodup
      (bgkLayeredCircuit_disjoint N (bgkInputTag N i₁ i₂ r c)
        (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)) (by simp [bgkLayeredCircuit]))
      (fun _ hg => bgkLayer4_arity_pos N _ hg)
  have hndR :
      ((bgkInternalWires N i₁ i₂).map (fun q => (⟨1, Gate.hadamard, wire1 q⟩ :
          PlacedGate (bgkQubits N))) ++ [gA, gB]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(nodup_bgkInternalWires N i₁ i₂).map (fun _ _ h => wire1_placed_inj h), ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun h => ?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton] at h
      have hset := congrArg (fun g : PlacedGate (bgkQubits N) => Finset.univ.image g.wires) h
      have hmem : bgkTrackQubit N 0 (bgkSitePos N i₁) ∈ Finset.univ.image gB.wires := by
        rw [← hset]
        exact mem_image.2 ⟨⟨0, by simp [gA]⟩, mem_univ _, rfl⟩
      simp only [mem_image, mem_univ, true_and] at hmem
      obtain ⟨idx, hidx⟩ := hmem
      have hidx' : wire2 (bgkTrackQubit N 0 (bgkSitePos N i₂))
          (bgkTrackQubit N 1 (bgkSitePos N i₂))
          (bgkTrackQubit_ne_track N (bgkSitePos N i₂)) idx =
          bgkTrackQubit N 0 (bgkSitePos N i₁) := hidx
      fin_cases idx
      · have hp := congrArg Fin.val (bgkTrackQubit_inj hidx').2
        simp only [bgkSitePos] at hp
        exact hlt.ne (Fin.ext (by omega))
      · exact absurd (bgkTrackQubit_inj hidx').1 (by decide)
    · intro a ha b hb
      simp only [List.mem_map] at ha
      obtain ⟨q, -, rfl⟩ := ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact wire1_placed_ne_wire2 _ _ _ _ _ _
      · exact wire1_placed_ne_wire2 _ _ _ _ _ _
  exact (List.perm_ext_iff_of_nodup hndL hndR).2 (mem_bgkLayer4_valid_iff N hlt r c)

/-- Single-track flip mask on position `w`: `sx` on even positions in `[u, v]`, `sz` on odd
positions in `[u, v]`, and `false` outside `[u, v]`. -/
private def trackFlipBit (u v : ℕ) (sx sz : Bool) (w : ℕ) : Bool :=
  if u ≤ w ∧ w ≤ v then (if w % 2 = 0 then sx else sz) else false

/-- Telescoping XOR identity along `j ∈ [a, b)`: XORing `g(2j) ⊕ g(2j + 2)` yields
`g(2 a) ⊕ g(2 b)`. -/
private theorem parityOn_telescope_even (g : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    Cslib.parityOn (Finset.Ico a b) (fun j => g (2 * j) ^^ g (2 * j + 2)) =
      (g (2 * a) ^^ g (2 * b)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hak : a ≤ k := by omega
      have hsplit : Finset.Ico a (k + 1) = Finset.Ico a k ∪ {k} := by
        ext j; simp only [mem_Ico, mem_union, mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico a k) ({k} : Finset ℕ) := by
        rw [Finset.disjoint_right]; intro j hj; simp only [mem_singleton] at hj; subst hj; simp
      rw [hsplit, Cslib.parityOn_union hdisj, ih hak, Cslib.parityOn_singleton]
      have heq : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [heq]
      cases g (2 * a) <;> cases g (2 * k) <;> cases g (2 * (k + 1)) <;> rfl

/-- Parity of a constant-`false` function on any finset is `false`. -/
private theorem parityOn_eq_false_of_forall {α : Type*} (s : Finset α) (f : α → Bool)
    (h : ∀ a ∈ s, f a = false) : Cslib.parityOn s f = false := by
  rw [Cslib.parityOn_congr (y := fun _ => false) h, Cslib.parityOn_eq_sum]
  change ∑ _ ∈ _, (0 : Bool) = 0
  simp

/-- Parity over a finset that is a singleton `{a h}` when `P` holds and `∅` otherwise. -/
private theorem parityOn_eq_dite_of_singleton_or_empty {α : Type*} (P : Prop) [Decidable P]
    (s : Finset α) (f : α → Bool) (a : P → α) (hpos : ∀ h : P, s = {a h}) (hneg : ¬P → s = ∅) :
    Cslib.parityOn s f = if h : P then f (a h) else false := by
  by_cases h : P
  · rw [hpos h, dite_eq_left h, Cslib.parityOn_singleton]
  · rw [hneg h, dite_eq_right h, Cslib.parityOn_empty]

private theorem trackFlipBit_even (a b k : ℕ) (sx sz : Bool) :
    trackFlipBit (2 * a) (2 * b) sx sz (2 * k) = if a ≤ k ∧ k ≤ b then sx else false := by
  unfold trackFlipBit
  have hmod : (2 * k) % 2 = 0 := by omega
  have hiff : (2 * a ≤ 2 * k ∧ 2 * k ≤ 2 * b) ↔ (a ≤ k ∧ k ≤ b) := by omega
  by_cases h : a ≤ k ∧ k ≤ b
  · rw [ite_eq_left (hiff.2 h), ite_eq_left hmod, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

private theorem trackFlipBit_odd (a b k : ℕ) (sx sz : Bool) :
    trackFlipBit (2 * a) (2 * b) sx sz (2 * k + 1) = if a ≤ k ∧ k < b then sz else false := by
  unfold trackFlipBit
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hiff : (2 * a ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ 2 * b) ↔ (a ≤ k ∧ k < b) := by omega
  by_cases h : a ≤ k ∧ k < b
  · rw [ite_eq_left (hiff.2 h), ite_eq_right hmod, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

/-- Per-block `CZ`-edge parity factor induced by `trackFlipBit (2 * i₁) (2 * i₂) sx sz` on
block `j : Fin (N - 1)` of track `t`. -/
private def trackEdgeFlipMask (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2) (sx sz : Bool)
    (z x : Fin (bgkQubits N) → Bool) (j : Fin (N - 1)) : Bool :=
  if j.val + 1 = i₁.val then
    sx && z (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩)
  else if j.val = i₂.val then
    sx && z (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩)
  else if i₁.val ≤ j.val ∧ j.val < i₂.val then
    sz && (x (bgkTrackQubit N t ⟨2 * j.val, by omega⟩) ^^
      x (bgkTrackQubit N t ⟨2 * j.val + 2, by omega⟩))
  else false

/-- Per-block `CZ`-edge sign ratio under `trackFlipBit` for a single 2-edge block
`(2j, 2j+1, 2j+2)`. -/
private theorem track_edge_block_flip (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (sx sz : Bool) (z x : Fin (bgkQubits N) → Bool)
    (hext : ∀ w : Fin (2 * N - 1), ¬ (2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val) →
      x (bgkTrackQubit N t w) = z (bgkTrackQubit N t w))
    (j : Fin (N - 1)) :
    let flip (w : Fin (2 * N - 1)) : Bool :=
      x (bgkTrackQubit N t w) ^^ trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz w.val
    (signVal (flip ⟨2 * j.val, by omega⟩ && flip ⟨2 * j.val + 1, by omega⟩) : ℂ) *
      (signVal (flip ⟨2 * j.val + 1, by omega⟩ && flip ⟨2 * j.val + 2, by omega⟩) : ℂ) =
    (signVal (trackEdgeFlipMask N i₁ i₂ t sx sz z x j) : ℂ) *
      ((signVal (x (bgkTrackQubit N t ⟨2 * j.val, by omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩)) : ℂ) *
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 2, by omega⟩)) : ℂ)) := by
  intro flip
  have hjlt := j.isLt
  have hfl0 := trackFlipBit_even i₁.val i₂.val j.val sx sz
  have hfl1 := trackFlipBit_odd i₁.val i₂.val j.val sx sz
  have hfl2 : trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz (2 * j.val + 2) =
      if i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val then sx else false := by
    simpa [Nat.mul_add] using trackFlipBit_even i₁.val i₂.val (j.val + 1) sx sz
  have hbnd : ∀ x0 z1 x2 sx0 sx2 : Bool, (sx0 = false ∨ sx2 = false) →
      (signVal ((x0 ^^ sx0) && (z1 ^^ false)) : ℂ) *
        (signVal ((z1 ^^ false) && (x2 ^^ sx2)) : ℂ) =
      (signVal ((sx0 ^^ sx2) && z1) : ℂ) *
        ((signVal (x0 && z1) : ℂ) * (signVal (z1 && x2) : ℂ)) := by
    intro x0 z1 x2 sx0 sx2 h
    rw [← ofReal_signVal_xor, ← ofReal_signVal_xor, ← ofReal_signVal_xor]
    congr 1
    exact congrArg signVal ((by decide : ∀ x0 z1 x2 sx0 sx2 : Bool, (sx0 = false ∨ sx2 = false) →
      (((x0 ^^ sx0) && (z1 ^^ false)) ^^ ((z1 ^^ false) && (x2 ^^ sx2))) =
      (((sx0 ^^ sx2) && z1) ^^ ((x0 && z1) ^^ (z1 && x2)))) x0 z1 x2 sx0 sx2 h)
  simp only [flip, trackEdgeFlipMask, hfl0, hfl1, hfl2]
  by_cases hA : j.val + 1 = i₁.val
  · have h1 : ¬ (i₁.val ≤ j.val ∧ j.val ≤ i₂.val) := by omega
    have h2 : ¬ (i₁.val ≤ j.val ∧ j.val < i₂.val) := by omega
    have h3 : i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val := by omega
    have hz1 : x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) =
        z (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) :=
      hext ⟨2 * j.val + 1, by omega⟩ (by dsimp only; omega)
    rw [ite_eq_left hA, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, hz1]
    simpa using hbnd _ _ _ false sx (Or.inl rfl)
  · by_cases hB : j.val = i₂.val
    · have h1 : i₁.val ≤ j.val ∧ j.val ≤ i₂.val := by omega
      have h2 : ¬ (i₁.val ≤ j.val ∧ j.val < i₂.val) := by omega
      have h3 : ¬ (i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val) := by omega
      have hz1 : x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) =
          z (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) :=
        hext ⟨2 * j.val + 1, by omega⟩ (by dsimp only; omega)
      rw [ite_eq_right hA, ite_eq_left hB, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, hz1]
      simpa using hbnd _ _ _ sx false (Or.inr rfl)
    · by_cases hM : i₁.val ≤ j.val ∧ j.val < i₂.val
      · have h1 : i₁.val ≤ j.val ∧ j.val ≤ i₂.val := by omega
        have h3 : i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val := by omega
        simp only [hA, hB, hM, h1, h3, ↓reduceIte]
        generalize x (bgkTrackQubit N t ⟨2 * j.val, by omega⟩) = x0
        generalize x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) = x1
        generalize x (bgkTrackQubit N t ⟨2 * j.val + 2, by omega⟩) = x2
        rw [← ofReal_signVal_xor, ← ofReal_signVal_xor, ← ofReal_signVal_xor]
        congr 1
        exact congrArg signVal ((by decide : ∀ x0 x1 x2 sx sz : Bool,
          (((x0 ^^ sx) && (x1 ^^ sz)) ^^ ((x1 ^^ sz) && (x2 ^^ sx))) =
          ((sz && (x0 ^^ x2)) ^^ ((x0 && x1) ^^ (x1 && x2)))) x0 x1 x2 sx sz)
      · have h1 : ¬ (i₁.val ≤ j.val ∧ j.val ≤ i₂.val) := by omega
        have h3 : ¬ (i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val) := by omega
        simp only [hA, hB, hM, h1, h3, ↓reduceIte]
        simp [signVal]

/-- Telescoping interior parity of `trackEdgeFlipMask` on `i₁ ≤ j < i₂`. -/
private theorem parityOn_trackEdgeFlipMask_mid (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (sx sz : Bool) (z x : Fin (bgkQubits N) → Bool) :
    Cslib.parityOn (Finset.univ.filter fun j : Fin (N - 1) => i₁.val ≤ j.val ∧ j.val < i₂.val)
      (trackEdgeFlipMask N i₁ i₂ t sx sz z x) =
    (sz && (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^
      x (bgkTrackQubit N t (bgkSitePos N i₂)))) := by
  classical
  let sM : Finset (Fin (N - 1)) := Finset.univ.filter fun j => i₁.val ≤ j.val ∧ j.val < i₂.val
  cases sz
  · simp only [Bool.false_and]
    exact parityOn_eq_false_of_forall sM (trackEdgeFlipMask N i₁ i₂ t sx false z x) fun j hj => by
      have h := (mem_filter.1 hj).2
      have h1 : j.val + 1 ≠ i₁.val := by omega
      have h2 : j.val ≠ i₂.val := by omega
      simp [trackEdgeFlipMask, h1, h2]
  · simp only [Bool.true_and]
    let edgeF := trackEdgeFlipMask N i₁ i₂ t sx true z x
    let g (w : ℕ) : Bool :=
      if hw : w < 2 * N - 1 then x (bgkTrackQubit N t ⟨w, hw⟩) else false
    have hcard_eq : (sM.filter fun j => edgeF j = true).card =
        ((Finset.Ico i₁.val i₂.val).filter fun j => (g (2 * j) ^^ g (2 * j + 2)) = true).card := by
      refine Finset.card_bij (fun j _ => j.val)
        (fun j hj => by
          have h1 := (mem_filter.1 (mem_filter.1 hj).1).2
          have h2 := (mem_filter.1 hj).2
          have hne1 : j.val + 1 ≠ i₁.val := by omega
          have hne2 : j.val ≠ i₂.val := by omega
          simp only [edgeF, trackEdgeFlipMask, hne1, hne2, h1, ↓reduceIte, Bool.true_and] at h2
          refine mem_filter.2 ⟨mem_Ico.2 h1, ?_⟩
          have hw0 : 2 * j.val < 2 * N - 1 := by omega
          have hw2 : 2 * j.val + 2 < 2 * N - 1 := by omega
          simpa [g, hw0, hw2] using h2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => by
          have h1 := mem_Ico.1 (mem_filter.1 hj).1
          have h2 := (mem_filter.1 hj).2
          have hjN : j < N - 1 := by omega
          refine ⟨⟨j, hjN⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩, rfl⟩
          have hne1 : j + 1 ≠ i₁.val := by omega
          have hne2 : j ≠ i₂.val := by omega
          have hw0 : 2 * j < 2 * N - 1 := by omega
          have hw2 : 2 * j + 2 < 2 * N - 1 := by omega
          simp only [edgeF, trackEdgeFlipMask, hne1, hne2, h1, ↓reduceIte, Bool.true_and]
          simpa [g, hw0, hw2] using h2)
    have htel := parityOn_telescope_even g (show i₁.val ≤ i₂.val by omega)
    unfold Cslib.parityOn at htel ⊢
    change decide ((sM.filter fun j => edgeF j = true).card % 2 = 1) = _
    rw [hcard_eq]
    have hw1 : 2 * i₁.val < 2 * N - 1 := by omega
    have hw2 : 2 * i₂.val < 2 * N - 1 := by omega
    simpa [g, hw1, hw2, bgkSitePos] using htel

/-- Parity of `trackEdgeFlipMask` across all blocks `j : Fin (N - 1)`: splits into the two
exterior boundary blocks (`j + 1 = i₁`, `j = i₂`) and a telescoping interior sum (`i₁ ≤ j < i₂`).
-/
private theorem parityOn_trackEdgeFlipMask (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (sx sz : Bool) (z x : Fin (bgkQubits N) → Bool) :
    Cslib.parityOn (Finset.univ : Finset (Fin (N - 1))) (trackEdgeFlipMask N i₁ i₂ t sx sz z x) =
    ((if h : 0 < i₁.val then sx && z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩)
      else false) ^^
     (if h : i₂.val + 1 < N then sx && z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
      else false) ^^
     (sz && (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^
       x (bgkTrackQubit N t (bgkSitePos N i₂))))) := by
  classical
  let edgeF := trackEdgeFlipMask N i₁ i₂ t sx sz z x
  let sA : Finset (Fin (N - 1)) := Finset.univ.filter fun j => j.val + 1 = i₁.val
  let sB : Finset (Fin (N - 1)) := Finset.univ.filter fun j => j.val = i₂.val
  let sM : Finset (Fin (N - 1)) := Finset.univ.filter fun j => i₁.val ≤ j.val ∧ j.val < i₂.val
  let sO : Finset (Fin (N - 1)) :=
    Finset.univ.filter fun j =>
      j.val + 1 ≠ i₁.val ∧ j.val ≠ i₂.val ∧ ¬ (i₁.val ≤ j.val ∧ j.val < i₂.val)
  have hunion : (Finset.univ : Finset (Fin (N - 1))) = sA ∪ (sB ∪ (sM ∪ sO)) := by
    ext j
    simp only [sA, sB, sM, sO, mem_univ, mem_union, mem_filter, true_and, true_iff]
    tauto
  have hd1 : Disjoint sA (sB ∪ (sM ∪ sO)) := Finset.disjoint_left.2 fun j h1 h2 => by
    simp only [sA, sB, sM, sO, mem_filter, mem_univ, true_and, mem_union] at h1 h2
    omega
  have hd2 : Disjoint sB (sM ∪ sO) := Finset.disjoint_left.2 fun j h1 h2 => by
    simp only [sB, sM, sO, mem_filter, mem_univ, true_and, mem_union] at h1 h2
    omega
  have hd3 : Disjoint sM sO := Finset.disjoint_left.2 fun j h1 h2 => by
    simp only [sM, sO, mem_filter, mem_univ, true_and] at h1 h2
    tauto
  rw [hunion, Cslib.parityOn_union hd1, Cslib.parityOn_union hd2, Cslib.parityOn_union hd3]
  have hO : Cslib.parityOn sO edgeF = false :=
    parityOn_eq_false_of_forall sO edgeF fun j hj => by
      have h := (mem_filter.1 hj).2
      simp [edgeF, trackEdgeFlipMask, h.1, h.2.1, h.2.2]
  have hA : Cslib.parityOn sA edgeF =
      if h : 0 < i₁.val then sx && z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩) else false := by
    rw [parityOn_eq_dite_of_singleton_or_empty (0 < i₁.val) sA edgeF
      (fun h0 => ⟨i₁.val - 1, by omega⟩)
      (fun h0 => by
        ext j
        simp only [sA, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
        omega)
      (fun h0 => Finset.eq_empty_iff_forall_notMem.2 fun j hj => by
        have := (mem_filter.1 hj).2
        omega)]
    split_ifs with h0
    · have hidx : (⟨2 * (i₁.val - 1) + 1, by omega⟩ : Fin (2 * N - 1)) =
          ⟨2 * i₁.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have heq1 : (i₁.val - 1) + 1 = i₁.val := by omega
      simp only [edgeF, trackEdgeFlipMask, heq1, ↓reduceIte, hidx]
    · rfl
  have hB : Cslib.parityOn sB edgeF =
      if h : i₂.val + 1 < N then sx && z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
      else false := by
    rw [parityOn_eq_dite_of_singleton_or_empty (i₂.val + 1 < N) sB edgeF
      (fun hltN => ⟨i₂.val, by omega⟩)
      (fun _ => by
        ext j
        simp only [sB, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff])
      (fun hltN => Finset.eq_empty_iff_forall_notMem.2 fun j hj => by
        have := (mem_filter.1 hj).2
        have := j.isLt
        omega)]
    split_ifs with hltN
    · have hne : i₂.val + 1 ≠ i₁.val := by omega
      simp only [edgeF, trackEdgeFlipMask, hne, ↓reduceIte]
    · rfl
  rw [hA, hB, parityOn_trackEdgeFlipMask_mid N hlt t sx sz z x, hO, Bool.xor_false, Bool.xor_assoc]

/-- Splitting `bgkFrameX` into the left boundary bit, right boundary bit, and internal even path
positions. -/
theorem bgkFrameX_eq_xor_boundary_even (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (z : Fin (bgkQubits N) → Bool) :
    bgkFrameX N i₁ i₂ t z =
      ((if h : 0 < i₁.val then z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩) else false) ^^
       (if h : i₂.val + 1 < N then z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩) else false) ^^
       Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
           2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0)
         (fun w => z (bgkTrackQubit N t w))) := by
  let sIntE : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0
  let sL : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 0 < i₁.val ∧ w.val + 1 = 2 * i₁.val
  let sR : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => i₂.val + 1 < N ∧ w.val = 2 * i₂.val + 1
  have hu : (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      (0 < i₁.val ∧ w.val + 1 = 2 * i₁.val) ∨
      (i₂.val + 1 < N ∧ w.val = 2 * i₂.val + 1) ∨
      (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0)) = sL ∪ (sR ∪ sIntE) := by
    ext w
    simp only [sL, sR, sIntE, mem_filter, mem_univ, true_and, mem_union]
  have hd1 : Disjoint sL (sR ∪ sIntE) := Finset.disjoint_left.2 fun w h1 h2 => by
    simp only [sL, sR, sIntE, mem_filter, mem_univ, true_and, mem_union] at h1 h2
    omega
  have hd2 : Disjoint sR sIntE := Finset.disjoint_left.2 fun w h1 h2 => by
    simp only [sR, sIntE, mem_filter, mem_univ, true_and] at h1 h2
    omega
  unfold bgkFrameX
  rw [hu, Cslib.parityOn_union hd1, Cslib.parityOn_union hd2]
  have hL := parityOn_eq_dite_of_singleton_or_empty (0 < i₁.val) sL
    (fun w => z (bgkTrackQubit N t w)) (fun _ => ⟨2 * i₁.val - 1, by omega⟩)
    (fun h0 => by
      ext w
      simp only [sL, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega)
    (fun h0 => Finset.eq_empty_iff_forall_notMem.2 fun w hw => by
      have := (mem_filter.1 hw).2
      omega)
  have hR := parityOn_eq_dite_of_singleton_or_empty (i₂.val + 1 < N) sR
    (fun w => z (bgkTrackQubit N t w)) (fun _ => ⟨2 * i₂.val + 1, by omega⟩)
    (fun hltN => by
      ext w
      simp only [sR, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega)
    (fun hltN => Finset.eq_empty_iff_forall_notMem.2 fun w hw => by
      have := (mem_filter.1 hw).2
      omega)
  rw [hL, hR, Bool.xor_assoc]

/-- Splitting the internal Hadamard flip parity on `2 * i₁ < w < 2 * i₂` into even and odd
positions (`sIntE` and `bgkFrameZ`). -/
private theorem parityOn_internal_hadamard_flip (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (sx sz : Bool) (z : Fin (bgkQubits N) → Bool) :
    Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
        2 * i₁.val < w.val ∧ w.val < 2 * i₂.val)
      (fun w => z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) =
    ((sx && Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
        2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0)
      (fun w => z (bgkTrackQubit N t w))) ^^
     (sz && bgkFrameZ N i₁ i₂ t z)) := by
  let sIntE : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0
  let sIntO : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 1
  have hu : (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val) = sIntE ∪ sIntO := by
    ext w
    simp only [sIntE, sIntO, mem_filter, mem_univ, true_and, mem_union]
    omega
  have hd : Disjoint sIntE sIntO := Finset.disjoint_left.2 fun w h1 h2 => by
    simp only [sIntE, sIntO, mem_filter, mem_univ, true_and] at h1 h2
    omega
  rw [hu, Cslib.parityOn_union hd]
  have hE : Cslib.parityOn sIntE
      (fun w => z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) =
      (sx && Cslib.parityOn sIntE (fun w => z (bgkTrackQubit N t w))) := by
    cases sx
    · simp only [Bool.false_and]
      exact parityOn_eq_false_of_forall sIntE _ fun w hw => by
        have hm := (mem_filter.1 hw).2.2.2
        simp [hm]
    · simp only [Bool.true_and]
      exact Cslib.parityOn_congr fun w hw => by
        have hm := (mem_filter.1 hw).2.2.2
        simp [hm]
  have hO : Cslib.parityOn sIntO
      (fun w => z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) =
      (sz && bgkFrameZ N i₁ i₂ t z) := by
    cases sz
    · simp only [Bool.false_and]
      exact parityOn_eq_false_of_forall sIntO _ fun w hw => by
        have hm : w.val % 2 ≠ 0 := by
          have := (mem_filter.1 hw).2.2.2
          omega
        simp [hm]
    · simp only [Bool.true_and]
      unfold bgkFrameZ
      exact Cslib.parityOn_congr fun w hw => by
        have hm : w.val % 2 ≠ 0 := by
          have := (mem_filter.1 hw).2.2.2
          omega
        simp [hm]
  rw [hE, hO]

private theorem track_edge_h_flip (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (sx sz : Bool) (z x : Fin (bgkQubits N) → Bool)
    (hext : ∀ w : Fin (2 * N - 1), ¬ (2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val) →
      x (bgkTrackQubit N t w) = z (bgkTrackQubit N t w)) :
    let flip (w : Fin (2 * N - 1)) : Bool :=
      x (bgkTrackQubit N t w) ^^ trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz w.val
    (∏ j : Fin (N - 1),
        (signVal (flip ⟨2 * j.val, by have := j.isLt; omega⟩ &&
          flip ⟨2 * j.val + 1, by have := j.isLt; omega⟩) : ℂ) *
        (signVal (flip ⟨2 * j.val + 1, by have := j.isLt; omega⟩ &&
          flip ⟨2 * j.val + 2, by have := j.isLt; omega⟩) : ℂ)) *
      (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
          2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
        (signVal (z (bgkTrackQubit N t w) && flip w) : ℂ)) =
    (signVal ((sx && bgkFrameX N i₁ i₂ t z) ^^ (sz && bgkFrameZ N i₁ i₂ t z) ^^
        (sz && (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^
          x (bgkTrackQubit N t (bgkSitePos N i₂))))) : ℂ) *
      (∏ j : Fin (N - 1),
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val, by have := j.isLt; omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
      (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
          2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
        (signVal (z (bgkTrackQubit N t w) && x (bgkTrackQubit N t w)) : ℂ)) := by
  classical
  intro flip
  have hh_diff : ∀ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
        2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
      (signVal (z (bgkTrackQubit N t w) && flip w) : ℂ) =
      (signVal (z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) : ℂ) *
        (signVal (z (bgkTrackQubit N t w) && x (bgkTrackQubit N t w)) : ℂ) := by
    intro w hw
    have hbounds := (mem_filter.1 hw).2
    have hfl : trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz w.val =
        if w.val % 2 = 0 then sx else sz := by
      unfold trackFlipBit
      have : 2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val := by omega
      simp [this]
    simp only [flip, hfl]
    generalize z (bgkTrackQubit N t w) = zw
    generalize x (bgkTrackQubit N t w) = xw
    generalize (if w.val % 2 = 0 then sx else sz) = fl
    cases zw <;> cases xw <;> cases fl <;> simp [signVal]
  have h1 : (∏ j : Fin (N - 1),
        (signVal (flip ⟨2 * j.val, by omega⟩ && flip ⟨2 * j.val + 1, by omega⟩) : ℂ) *
        (signVal (flip ⟨2 * j.val + 1, by omega⟩ && flip ⟨2 * j.val + 2, by omega⟩) : ℂ)) =
      (∏ j : Fin (N - 1), (signVal (trackEdgeFlipMask N i₁ i₂ t sx sz z x j) : ℂ)) *
      (∏ j : Fin (N - 1),
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val, by omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩)) : ℂ) *
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 2, by omega⟩)) : ℂ)) := by
    rw [Finset.prod_congr rfl fun j _ => track_edge_block_flip N hlt t sx sz z x hext j,
      Finset.prod_mul_distrib]
  have h2 : (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
        (signVal (z (bgkTrackQubit N t w) && flip w) : ℂ)) =
      (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
          2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
        (signVal (z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) : ℂ)) *
      (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
          2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
        (signVal (z (bgkTrackQubit N t w) && x (bgkTrackQubit N t w)) : ℂ)) := by
    rw [Finset.prod_congr rfl hh_diff, Finset.prod_mul_distrib]
  rw [h1, h2]
  have hmul_assoc : ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * b * d := fun _ _ _ _ => by ring
  rw [hmul_assoc]
  congr 2
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← signVal_parityOn, ← signVal_parityOn,
    ← ofReal_signVal_xor]
  congr 2
  rw [parityOn_trackEdgeFlipMask N hlt t sx sz z x,
    parityOn_internal_hadamard_flip N i₁ i₂ t sx sz z,
    bgkFrameX_eq_xor_boundary_even N hlt t z]
  have hL_and :
      (if h : 0 < i₁.val then sx && z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩)
        else false) =
      (sx && if h : 0 < i₁.val then z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩)
        else false) := by split_ifs <;> simp
  have hR_and :
      (if h : i₂.val + 1 < N then sx && z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
        else false) =
      (sx && if h : i₂.val + 1 < N then z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
        else false) := by split_ifs <;> simp
  rw [hL_and, hR_and]
  generalize
    (if h : 0 < i₁.val then z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩) else false) = bL
  generalize
    (if h : i₂.val + 1 < N then z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩) else false) = bR
  generalize Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0)
    (fun w => z (bgkTrackQubit N t w)) = bE
  generalize bgkFrameZ N i₁ i₂ t z = bZ
  generalize
    (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^ x (bgkTrackQubit N t (bgkSitePos N i₂))) = bX
  exact (by decide : ∀ sx sz bL bR bE bZ bX : Bool,
    (sx && bL ^^ sx && bR ^^ sz && bX ^^ (sx && bE ^^ sz && bZ)) =
      (sx && (bL ^^ bR ^^ bE) ^^ sz && bZ ^^ sz && bX)) sx sz bL bR bE bZ bX

/-- Surjectivity of `bgkTrackQubit N`: every qubit index decomposes as `(track, position)`. -/
private theorem bgkTrackQubit_surj (N : ℕ) (hN : 0 < 2 * N - 1) (q : Fin (bgkQubits N)) :
    ∃ (t : Fin 2) (w : Fin (2 * N - 1)), q = bgkTrackQubit N t w := by
  let m := 2 * N - 1
  have hqlt : q.val < 2 * m := by
    have := q.isLt
    unfold bgkQubits at this
    omega
  refine ⟨⟨q.val / m, Nat.div_lt_of_lt_mul (by linarith)⟩,
    ⟨q.val % m, Nat.mod_lt q.val hN⟩, Fin.ext ?_⟩
  simp only [bgkTrackQubit, m]
  linarith [Nat.div_add_mod q.val (2 * N - 1)]

/-- Characterization of membership in `bgkInternalWires N i₁ i₂`. -/
private theorem mem_bgkInternalWires_iff (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (w : Fin (2 * N - 1)) :
    bgkTrackQubit N t w ∈ bgkInternalWires N i₁ i₂ ↔
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val := by
  simp only [bgkInternalWires, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨w', hw', h | h⟩
    · have := (bgkTrackQubit_inj h).2
      subst this
      exact hw'
    · have := (bgkTrackQubit_inj h).2
      subst this
      exact hw'
  · intro hw
    exact ⟨w, hw, by fin_cases t <;> simp⟩

/-- Predicate that a computational-basis string `x` agrees with `z` outside the segment
`[2 * i₁, 2 * i₂]` on both tracks. -/
private def bgkAgreeOutside (N : ℕ) (i₁ i₂ : Fin N) (z x : Fin (bgkQubits N) → Bool) : Prop :=
  ∀ (t : Fin 2) (w : Fin (2 * N - 1)), ¬ (2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val) →
    x (bgkTrackQubit N t w) = z (bgkTrackQubit N t w)

/-- Distinct sites `i₁ < i₂` map to distinct qubits on any track `t`. -/
private theorem bgkTrackQubit_sitePos_ne (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2) :
    bgkTrackQubit N t (bgkSitePos N i₁) ≠ bgkTrackQubit N t (bgkSitePos N i₂) := fun h =>
  hlt.ne (Fin.ext (by
    have hv := congrArg Fin.val (bgkTrackQubit_inj h).2
    simp only [bgkSitePos] at hv
    omega))

/-- Agreeing off `bgkInternalWires` with `z` updated at the four endpoint qubits `(v₀, v₁, u₀, u₁)`
is equivalent to agreeing with `z` outside `[2 * i₁, 2 * i₂]` and matching the four endpoint bits.
-/
private theorem bgk_agree_off_internal_iff (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (z x : Fin (bgkQubits N) → Bool) (b₀ b₁ a₀ a₁ : Bool) :
    let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
    let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
    let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
    let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
    (∀ q, q ∉ bgkInternalWires N i₁ i₂ →
      x q = Function.update (Function.update
        (Function.update (Function.update z v₀ b₀) v₁ b₁) u₀ a₀) u₁ a₁ q) ↔
    (bgkAgreeOutside N i₁ i₂ z x ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁) := by
  intro u₀ u₁ v₀ v₁
  have hu01 : u₀ ≠ u₁ := bgkTrackQubit_ne_track N (bgkSitePos N i₁)
  have hv01 : v₀ ≠ v₁ := bgkTrackQubit_ne_track N (bgkSitePos N i₂)
  have huv00 : u₀ ≠ v₀ := bgkTrackQubit_sitePos_ne N hlt 0
  have huv01 : u₀ ≠ v₁ := fun h => absurd (bgkTrackQubit_inj h).1 (by decide)
  have huv10 : u₁ ≠ v₀ := fun h => absurd (bgkTrackQubit_inj h).1 (by decide)
  have huv11 : u₁ ≠ v₁ := bgkTrackQubit_sitePos_ne N hlt 1
  have hne_end_of_out : ∀ (t : Fin 2) (w : Fin (2 * N - 1)),
      ¬ (2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val) →
      bgkTrackQubit N t w ≠ u₀ ∧ bgkTrackQubit N t w ≠ u₁ ∧
      bgkTrackQubit N t w ≠ v₀ ∧ bgkTrackQubit N t w ≠ v₁ := fun t w hw => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have hv := congrArg Fin.val (bgkTrackQubit_inj h).2
      simp only [bgkSitePos] at hv
      omega
  have hu0_ni : u₀ ∉ bgkInternalWires N i₁ i₂ := by
    rw [mem_bgkInternalWires_iff]; simp only [bgkSitePos]; omega
  have hu1_ni : u₁ ∉ bgkInternalWires N i₁ i₂ := by
    rw [mem_bgkInternalWires_iff]; simp only [bgkSitePos]; omega
  have hv0_ni : v₀ ∉ bgkInternalWires N i₁ i₂ := by
    rw [mem_bgkInternalWires_iff]; simp only [bgkSitePos]; omega
  have hv1_ni : v₁ ∉ bgkInternalWires N i₁ i₂ := by
    rw [mem_bgkInternalWires_iff]; simp only [bgkSitePos]; omega
  constructor
  · intro hall
    refine ⟨fun t w hw => ?_, ?_, ?_, ?_, ?_⟩
    · have hnot : bgkTrackQubit N t w ∉ bgkInternalWires N i₁ i₂ := by
        rw [mem_bgkInternalWires_iff]
        omega
      have hne := hne_end_of_out t w hw
      simpa [Function.update_of_ne hne.1, Function.update_of_ne hne.2.1,
        Function.update_of_ne hne.2.2.1, Function.update_of_ne hne.2.2.2] using hall _ hnot
    · simpa [Function.update_of_ne huv00.symm, Function.update_of_ne huv10.symm,
        Function.update_of_ne hv01] using (hall v₀ hv0_ni).symm
    · simpa [Function.update_of_ne huv01.symm, Function.update_of_ne huv11.symm]
        using (hall v₁ hv1_ni).symm
    · simpa [Function.update_of_ne hu01] using (hall u₀ hu0_ni).symm
    · simpa using (hall u₁ hu1_ni).symm
  · rintro ⟨hvX, rfl, rfl, rfl, rfl⟩ q hq
    obtain ⟨t, w, rfl⟩ := bgkTrackQubit_surj N (by have := i₂.isLt; omega) q
    by_cases hw : 2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val
    · have hend : w = bgkSitePos N i₁ ∨ w = bgkSitePos N i₂ := by
        by_contra hnot
        push Not at hnot
        have hlt1 : 2 * i₁.val < w.val := by
          have : w.val ≠ 2 * i₁.val := fun h => hnot.1 (Fin.ext h)
          omega
        have hlt2 : w.val < 2 * i₂.val := by
          have : w.val ≠ 2 * i₂.val := fun h => hnot.2 (Fin.ext h)
          omega
        exact hq ((mem_bgkInternalWires_iff N i₁ i₂ t w).2 ⟨hlt1, hlt2⟩)
      rcases hend with rfl | rfl <;> fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one]
      · update_simp [u₀, u₁]
      · update_simp [u₁]
      · update_simp [v₀, v₁, u₀, u₁]
      · update_simp [v₁, u₀, u₁]
    · obtain ⟨h1, h2, h3, h4⟩ := hne_end_of_out t w hw
      update_simp
      exact hvX t w hw

open scoped Classical in
/-- Explicit computational-basis amplitude expansion of `bgkCircuit N (bgkInputTag N i₁ i₂ r c)`
as a single sum over strings `x` agreeing with `z` outside `[2 * i₁, 2 * i₂]`. -/
private theorem bgkCircuit_run_eq_sum_valid (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) (z : Fin (bgkQubits N) → Bool) :
    let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
    let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
    let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
    let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
    (Circuit.run (bgkCircuit N (bgkInputTag N i₁ i₂ r c)) (fun _ => false)).ofLp z =
      (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
        (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) *
        ∑ x : Fin (bgkQubits N) → Bool,
          if bgkAgreeOutside N i₁ i₂ z x then
            (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
            (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
            (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
            bgkEdgeSign N x
          else 0 := by
  classical
  intro u₀ u₁ v₀ v₁
  have hflat : bgkCircuit N (bgkInputTag N i₁ i₂ r c) =
      (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N) ++ bgkLayer4 N (bgkInputTag N i₁ i₂ r c) := by
    simp [bgkCircuit, bgkLayeredCircuit, List.flatten, List.append_assoc]
  rw [Circuit.run, hflat, Circuit.eval_append]
  set ψ₃ := Circuit.eval (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N) (ket (fun _ => false))
  rw [eval_perm_of_disjoint (bgkLayer4_perm N hlt r c)
    (bgkLayeredCircuit_disjoint N (bgkInputTag N i₁ i₂ r c)
      (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)) (by simp [bgkLayeredCircuit])) ψ₃,
    Circuit.eval_append, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  have huv00 : u₀ ≠ v₀ := bgkTrackQubit_sitePos_ne N hlt 0
  have huv01 : u₀ ≠ v₁ := fun h => absurd (bgkTrackQubit_inj h).1 (by decide)
  have huv10 : u₁ ≠ v₀ := fun h => absurd (bgkTrackQubit_inj h).1 (by decide)
  have huv11 : u₁ ≠ v₁ := bgkTrackQubit_sitePos_ne N hlt 1
  rw [eval_wire2 v₀ v₁ (bgkTrackQubit_ne_track N (bgkSitePos N i₂)) (colGate c)]
  have hstep : ∀ b₀ b₁ : Bool,
      ((⟨2, rowGate r, wire2 u₀ u₁ (bgkTrackQubit_ne_track N (bgkSitePos N i₁))⟩ :
          PlacedGate (bgkQubits N)).eval
        (Circuit.eval ((bgkInternalWires N i₁ i₂).map fun q =>
          ⟨1, Gate.hadamard, wire1 q⟩) ψ₃)).ofLp
        (Function.update (Function.update z v₀ b₀) v₁ b₁) =
      ∑ a₀ : Bool, ∑ a₁ : Bool,
        (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![a₀, a₁] *
        (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
        ∑ x : Fin (bgkQubits N) → Bool,
          if bgkAgreeOutside N i₁ i₂ z x ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁ then
            (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
              ((((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) * bgkEdgeSign N x)
          else 0 := by
    intro b₀ b₁
    rw [eval_wire2 u₀ u₁ (bgkTrackQubit_ne_track N (bgkSitePos N i₁)) (rowGate r)]
    refine sum_congr rfl fun a₀ _ => sum_congr rfl fun a₁ _ => ?_
    update_simp
    rw [eval_hadamard_list _ (nodup_bgkInternalWires N i₁ i₂), ← mul_assoc]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [if_congr (bgk_agree_off_internal_iff N hlt z x b₀ b₁ a₀ a₁) rfl rfl]
    split_ifs with hcond
    · rw [eval_layers123]
      congr 1
      refine prod_congr rfl fun q hq => ?_
      obtain ⟨t, w, rfl⟩ := bgkTrackQubit_surj N (by have := i₂.isLt; omega) q
      have hw := (mem_bgkInternalWires_iff N i₁ i₂ t w).1 (List.mem_toFinset.1 hq)
      have ⟨h1, h2, h3, h4⟩ : bgkTrackQubit N t w ≠ u₀ ∧ bgkTrackQubit N t w ≠ u₁ ∧
          bgkTrackQubit N t w ≠ v₀ ∧ bgkTrackQubit N t w ≠ v₁ := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        · have hv := congrArg Fin.val (bgkTrackQubit_inj h).2
          simp only [bgkSitePos] at hv
          omega
      update_simp
    · rfl
  rw [Finset.mul_sum]
  conv_lhs =>
    enter [2, b₀, 2, b₁]
    rw [hstep b₀ b₁, Finset.mul_sum]
    enter [2, a₀]
    rw [Finset.mul_sum]
    enter [2, a₁]
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [show ∀ f : Bool → Bool → Bool → Bool → (Fin (bgkQubits N) → Bool) → ℂ,
      (∑ b₀, ∑ b₁, ∑ a₀, ∑ a₁, ∑ x, f b₀ b₁ a₀ a₁ x) =
      ∑ x, ∑ b₀, ∑ b₁, ∑ a₀, ∑ a₁, f b₀ b₁ a₀ a₁ x from fun f => by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))
      (t := (Finset.univ : Finset (Fin (bgkQubits N) → Bool)))]]
  refine sum_congr rfl fun x _ => ?_
  have hpull : ∀ b₀ b₁ a₀ a₁ : Bool,
      (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![b₀, b₁] *
        ((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![a₀, a₁] *
          ((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length *
          if bgkAgreeOutside N i₁ i₂ z x ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁ then
            (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
              (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N) * bgkEdgeSign N x)
          else 0) =
      if bgkAgreeOutside N i₁ i₂ z x ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁ then
        (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
          (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) *
          ((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
           (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
           (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
           bgkEdgeSign N x)
      else 0 := fun b₀ b₁ a₀ a₁ => by
    split_ifs with h
    · rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
      ring
    · ring
  rw [sum_congr rfl fun b₀ _ => sum_congr rfl fun b₁ _ =>
    sum_congr rfl fun a₀ _ => sum_congr rfl fun a₁ _ => hpull b₀ b₁ a₀ a₁]
  have hcollapse : ∀ (P : Prop) [Decidable P] (K : ℂ),
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ a₀ : Bool, ∑ a₁ : Bool,
        if P ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁ then K else 0) =
      if P then K else 0 := fun P _ K => by
    by_cases hP : P <;> simp [hP, ite_and]
  rw [hcollapse, mul_ite, mul_zero]

/-- Factoring a product over `bgkInternalWires N i₁ i₂` into track `0` and track `1`. -/
private theorem prod_bgkInternalWires_eq_tracks (N : ℕ) (i₁ i₂ : Fin N)
    (f : Fin (bgkQubits N) → ℂ) :
    (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, f q) =
      (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
          2 * i₁.val < w.val ∧ w.val < 2 * i₂.val), f (bgkTrackQubit N 0 w)) *
      (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
          2 * i₁.val < w.val ∧ w.val < 2 * i₂.val), f (bgkTrackQubit N 1 w)) := by
  let S₀ : Finset (Fin (bgkQubits N)) :=
    (Finset.univ.filter fun w : Fin (2 * N - 1) => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val).image
      (bgkTrackQubit N 0)
  let S₁ : Finset (Fin (bgkQubits N)) :=
    (Finset.univ.filter fun w : Fin (2 * N - 1) => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val).image
      (bgkTrackQubit N 1)
  have hu : (bgkInternalWires N i₁ i₂).toFinset = S₀ ∪ S₁ := by
    ext q
    simp only [List.mem_toFinset, bgkInternalWires, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
      mem_union, S₀, S₁, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl | rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨w, hw, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨w, hw, Or.inl rfl⟩
      · exact ⟨w, hw, Or.inr rfl⟩
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.2 fun q h0 h1 => by
    simp only [S₀, S₁, mem_image] at h0 h1
    obtain ⟨w₀, -, rfl⟩ := h0
    obtain ⟨w₁, -, heq⟩ := h1
    exact absurd (bgkTrackQubit_inj heq).1 (by decide)
  rw [hu, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h => (bgkTrackQubit_inj h).2),
    Finset.prod_image (fun _ _ _ _ h => (bgkTrackQubit_inj h).2)]

/-- Sign-negation step for the Pauli-frame basis-flip involution on a rejected outcome `z`:
flipping `x` by `bgkSymp r c` on `[2 * i₁, 2 * i₂]` negates every summand in the amplitude sum. -/
private theorem bgk_term_involution_neg (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) {z : Fin (bgkQubits N) → Bool} (hrej : bgkAccepts N i₁ i₂ r c z = false)
    (x : Fin (bgkQubits N) → Bool) (hv : bgkAgreeOutside N i₁ i₂ z x) :
    let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
    let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
    let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
    let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
    let m := bgkSymp r c
    let y : Fin (bgkQubits N) → Bool := fun q =>
      x q ^^ (if q.val < 2 * N - 1 then trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₀ m.z₀ q.val
        else trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₁ m.z₁ (q.val - (2 * N - 1)))
    (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![y u₀, y u₁] *
      (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![y v₀, y v₁] *
      (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && y q) : ℂ)) *
      bgkEdgeSign N y =
    -((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
      (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
      (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
      bgkEdgeSign N x) := by
  intro u₀ u₁ v₀ v₁ m y
  have hy_track : ∀ (t : Fin 2) (w : Fin (2 * N - 1)),
      y (bgkTrackQubit N t w) =
        (x (bgkTrackQubit N t w) ^^
          if t = 0 then trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₀ m.z₀ w.val
          else trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₁ m.z₁ w.val) := fun t w => by
    fin_cases t
    · simp only [y, bgkTrackQubit, zero_mul, zero_add, w.isLt, ↓reduceIte]
      rfl
    · have hnot : ¬ ((2 * N - 1) + w.val < 2 * N - 1) := by omega
      have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
      simp only [y, bgkTrackQubit, one_mul, hnot, h10, ↓reduceIte, Nat.add_sub_cancel_left]
  have hy0 := fun w => by simpa using hy_track 0 w
  have hy1 := fun w => by simpa using hy_track 1 w
  have hle : i₁.val ≤ i₂.val := by omega
  have hy_u0 : y u₀ = (x u₀ ^^ m.x₀) := by simp [u₀, hy0, bgkSitePos, trackFlipBit, hle]
  have hy_u1 : y u₁ = (x u₁ ^^ m.x₁) := by simp [u₁, hy1, bgkSitePos, trackFlipBit, hle]
  have hy_v0 : y v₀ = (x v₀ ^^ m.x₀) := by simp [v₀, hy0, bgkSitePos, trackFlipBit, hle]
  have hy_v1 : y v₁ = (x v₁ ^^ m.x₁) := by simp [v₁, hy1, bgkSitePos, trackFlipBit, hle]
  rw [prod_bgkInternalWires_eq_tracks, prod_bgkInternalWires_eq_tracks,
    bgkEdgeSign, bgkEdgeSign, Fin.prod_univ_two, Fin.prod_univ_two,
    hy_u0, hy_u1, hy_v0, hy_v1]
  simp_rw [hy0, hy1]
  have htr0 := track_edge_h_flip N hlt 0 m.x₀ m.z₀ z x (hv 0)
  have htr1 := track_edge_h_flip N hlt 1 m.x₁ m.z₁ z x (hv 1)
  dsimp only at htr0 htr1
  have hrearr : ∀ R C h0 h1 p0 p1 : ℂ,
      R * C * (h0 * h1) * (p0 * p1) = R * C * (p0 * h0) * (p1 * h1) :=
    fun _ _ _ _ _ _ => by ring
  rw [hrearr, htr0, htr1]
  have hsplit : ∀ a b c d : Bool,
      (signVal (a ^^ (b && (c ^^ d))) : ℂ) =
      (signVal a : ℂ) * (signVal (b && c) : ℂ) * (signVal (b && d) : ℂ) := fun a b c d => by
    rw [← ofReal_signVal_xor, ← ofReal_signVal_xor,
      show (a ^^ (b && (c ^^ d))) = (a ^^ (b && c) ^^ (b && d)) by
        cases a <;> cases b <;> cases c <;> cases d <;> rfl]
  set f0 : ℂ :=
    (signVal ((m.x₀ && bgkFrameX N i₁ i₂ 0 z) ^^ (m.z₀ && bgkFrameZ N i₁ i₂ 0 z)) : ℂ)
  set f1 : ℂ :=
    (signVal ((m.x₁ && bgkFrameX N i₁ i₂ 1 z) ^^ (m.z₁ && bgkFrameZ N i₁ i₂ 1 z)) : ℂ)
  set yPh : ℂ := if m.x₀ && m.z₀ && m.x₁ && m.z₁ then (-1 : ℂ) else 1
  set sA : ℂ := (signVal (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c) : ℂ)
  set sB : ℂ := (signVal (Cslib.PCP.TwoProverGame.entry₃
      (z v₀, z v₁, (z v₀ ^^ z v₁) ^^ decide (c = 2)) r) : ℂ)
  rw [show bgkTrackQubit N 0 (bgkSitePos N i₁) = u₀ from rfl,
    show bgkTrackQubit N 0 (bgkSitePos N i₂) = v₀ from rfl,
    show bgkTrackQubit N 1 (bgkSitePos N i₁) = u₁ from rfl,
    show bgkTrackQubit N 1 (bgkSitePos N i₂) = v₁ from rfl,
    hsplit _ m.z₀ (x u₀) (x v₀), hsplit _ m.z₁ (x u₁) (x v₁)]
  have hA := rowGate_involution r c (z u₀) (z u₁) (x u₀) (x u₁)
  have hB := colGate_involution r c (z v₀) (z v₁) (x v₀) (x v₁)
  simp only [ofReal_signVal_xor] at hA hB
  have hySq : yPh * yPh = 1 := by dsimp only [yPh]; split_ifs <;> norm_num
  have hsign_neg : f0 * f1 * sA * sB = -1 := by
    have hne_s :
        (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c ^^
         Cslib.PCP.TwoProverGame.entry₃ (z v₀, z v₁, (z v₀ ^^ z v₁) ^^ decide (c = 2)) r) ≠
        (((m.x₀ && bgkFrameX N i₁ i₂ 0 z) ^^ (m.z₀ && bgkFrameZ N i₁ i₂ 0 z)) ^^
         ((m.x₁ && bgkFrameX N i₁ i₂ 1 z) ^^ (m.z₁ && bgkFrameZ N i₁ i₂ 1 z))) := by
      dsimp only [bgkAccepts, bgkAliceBits, bgkBobBits, bgkSympInner, bgkPauliFrame] at hrej
      exact of_decide_eq_false hrej
    dsimp only [f0, f1, sA, sB]
    rw [← ofReal_signVal_xor, ← ofReal_signVal_xor, ← ofReal_signVal_xor]
    have hxor_ne : ∀ ea eb s : Bool, (ea ^^ eb) ≠ s → (s ^^ ea ^^ eb) = true := by decide
    change (signVal _ : ℂ) = -1
    rw [hxor_ne _ _ _ hne_s]
    simp
  set e0 : ℂ := ∏ j : Fin (N - 1),
    (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val, by omega⟩) &&
      x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by omega⟩)) : ℂ) *
    (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by omega⟩) &&
      x (bgkTrackQubit N 0 ⟨2 * j.val + 2, by omega⟩)) : ℂ)
  set e1 : ℂ := ∏ j : Fin (N - 1),
    (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val, by omega⟩) &&
      x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by omega⟩)) : ℂ) *
    (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by omega⟩) &&
      x (bgkTrackQubit N 1 ⟨2 * j.val + 2, by omega⟩)) : ℂ)
  set h0 : ℂ := ∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
    (signVal (z (bgkTrackQubit N 0 w) && x (bgkTrackQubit N 0 w)) : ℂ)
  set h1 : ℂ := ∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
    (signVal (z (bgkTrackQubit N 1 w) && x (bgkTrackQubit N 1 w)) : ℂ)
  set R0 : ℂ := (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁]
  set C0 : ℂ := (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁]
  set C1 : ℂ := (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀ ^^ m.x₀, x v₁ ^^ m.x₁]
  linear_combination
    (f0 * f1 * (signVal (m.z₀ && x v₀) : ℂ) * (signVal (m.z₁ && x v₁) : ℂ) *
      C1 * e0 * h0 * e1 * h1) * hA +
    (f0 * f1 * yPh * sA * R0 * e0 * h0 * e1 * h1) * hB +
    (f0 * f1 * sA * sB * R0 * C0 * e0 * h0 * e1 * h1) * hySq +
    (R0 * C0 * e0 * h0 * e1 * h1) * hsign_neg

/-- Every rejected outcome `z` (`bgkAccepts N i₁ i₂ r c z = false`) has exact amplitude `0`
under `bgkCircuit N (bgkInputTag N i₁ i₂ r c)`. -/
private theorem bgkCircuit_run_eq_zero_of_not_accepts (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) {z : Fin (bgkQubits N) → Bool} (hrej : bgkAccepts N i₁ i₂ r c z = false) :
    (Circuit.run (bgkCircuit N (bgkInputTag N i₁ i₂ r c)) (fun _ => false)).ofLp z = 0 := by
  classical
  rw [bgkCircuit_run_eq_sum_valid N hlt r c z]
  let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
  let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
  let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
  let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
  let term (x : Fin (bgkQubits N) → Bool) : ℂ :=
    if bgkAgreeOutside N i₁ i₂ z x then
      (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
      (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
      (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
      bgkEdgeSign N x
    else 0
  let m := bgkSymp r c
  let mask (q : Fin (bgkQubits N)) : Bool :=
    if q.val < 2 * N - 1 then trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₀ m.z₀ q.val
    else trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₁ m.z₁ (q.val - (2 * N - 1))
  let φ : Equiv.Perm (Fin (bgkQubits N) → Bool) :=
    { toFun := fun x q => x q ^^ mask q
      invFun := fun x q => x q ^^ mask q
      left_inv := fun x => by ext q; simp
      right_inv := fun x => by ext q; simp }
  have hvalid_iff : ∀ x,
      bgkAgreeOutside N i₁ i₂ z (φ x) ↔ bgkAgreeOutside N i₁ i₂ z x := fun x => by
    refine forall₂_congr fun t w => forall_congr' fun hw => ?_
    have hm0 : mask (bgkTrackQubit N t w) = false := by
      fin_cases t
      · simp only [mask, bgkTrackQubit, zero_mul, zero_add, w.isLt, ↓reduceIte]
        unfold trackFlipBit
        exact ite_eq_right hw
      · have hnot : ¬ ((2 * N - 1) + w.val < 2 * N - 1) := by omega
        simp only [mask, bgkTrackQubit, one_mul, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        unfold trackFlipBit
        exact ite_eq_right hw
    simp [φ, hm0]
  have hterm_neg : ∀ x, term (φ x) = -(term x) := fun x => by
    by_cases hv : bgkAgreeOutside N i₁ i₂ z x
    · rw [show term (φ x) = _ from ite_eq_left ((hvalid_iff x).2 hv),
        show term x = _ from ite_eq_left hv]
      exact bgk_term_involution_neg N hlt r c hrej x hv
    · rw [show term (φ x) = 0 from ite_eq_right (fun h => hv ((hvalid_iff x).1 h)),
        show term x = 0 from ite_eq_right hv, neg_zero]
  have hsum_zero : ∑ x : Fin (bgkQubits N) → Bool, term x = 0 := by
    have heq : ∑ x : Fin (bgkQubits N) → Bool, term x =
        -(∑ x : Fin (bgkQubits N) → Bool, term x) := by
      calc ∑ x, term x = ∑ x, term (φ x) := (Equiv.sum_comp φ term).symm
        _ = ∑ x, -(term x) := sum_congr rfl fun x _ => hterm_neg x
        _ = -(∑ x, term x) := Finset.sum_neg_distrib term
    have h2 : (2 : ℂ) * ∑ x, term x = 0 := by linear_combination heq
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  change _ * _ * ∑ x, term x = 0
  rw [hsum_zero, mul_zero]

/-- **Exact probability-`1` quantum success (`QNC⁰` upper bound)**: following the 1D Magic Square
protocol of [BravyiGossetKonigTomamichel2020] (see `## Relation to the source`), on every
valid input `(i₁ < i₂, r, c)`, measuring the depth-4 1D-local circuit `bgkCircuit` returns an
accepted outcome `bgkAccepts N i₁ i₂ r c z = true` with exact probability `1`. -/
theorem bgkCircuit_measure_accepts_eq_one (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) :
    (Circuit.measure (bgkCircuit N (bgkInputTag N i₁ i₂ r c)) (fun _ => false)).toOuterMeasure
      {z | bgkAccepts N i₁ i₂ r c z = true} = 1 := by
  let p := Circuit.measure (bgkCircuit N (bgkInputTag N i₁ i₂ r c)) (fun _ => false)
  have hzero : ∀ z, bgkAccepts N i₁ i₂ r c z = false → p z = 0 := by
    intro z hfalse
    simp only [p, Circuit.measure_apply, bgkCircuit_run_eq_zero_of_not_accepts N hlt r c hfalse,
      norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  rw [PMF.toOuterMeasure_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  have hsum : (∑ z : Fin (bgkQubits N) → Bool,
        ({z | bgkAccepts N i₁ i₂ r c z = true} : Set _).indicator p z) =
      ∑ z : Fin (bgkQubits N) → Bool, p z := by
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : bgkAccepts N i₁ i₂ r c z = true
    · exact Set.indicator_of_mem hz p
    · have hf : bgkAccepts N i₁ i₂ r c z = false := Bool.eq_false_iff.2 hz
      rw [Set.indicator_of_notMem hz p, hzero z hf]
  rw [hsum, ← tsum_fintype (L := SummationFilter.unconditional _)]
  exact p.tsum_coe

/-! ### Unconditional bounded light-cone impossibility -/

/-- A classical function `C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)` has
**light-cone size at most `L`** when each output bit `w` depends (`DependsOn`) only on a
set `cone w` of at most `L` input sites. -/
@[expose] def HasLightCone {N : ℕ} (L : ℕ)
    (C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)) : Prop :=
  ∃ cone : Fin (bgkQubits N) → Finset (Fin N),
    (∀ w, (cone w).card ≤ L) ∧
    (∀ w, DependsOn (fun τ => C τ w) (cone w : Set (Fin N)))

/-- Valid ordered endpoint pairs `(i₁, i₂) : Fin N × Fin N` with `i₁ < i₂`. -/
@[expose] def bgkValidPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2

/-- Uniform average winning probability of a classical function `C` over all valid inputs
`(i₁ < i₂, r, c) ∈ bgkValidPairs N × Fin 3 × Fin 3`. -/
@[expose] noncomputable def bgkAvgWin (N : ℕ)
    (C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)) : ℝ :=
  (((bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun
      ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ =>
        bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true).card : ℝ) /
    (9 * ((bgkValidPairs N).card : ℝ))

/-- Twice the number of strictly ordered pairs in a finite linearly ordered set `s` equals
`s.card * (s.card - 1)`. -/
private theorem two_mul_card_lt_pairs {α : Type*} [LinearOrder α] (s : Finset α) :
    2 * ((s ×ˢ s).filter fun p => p.1 < p.2).card = s.card * (s.card - 1) := by
  have hgt : ((s ×ˢ s).filter fun p => p.2 < p.1).card =
      ((s ×ˢ s).filter fun p => p.1 < p.2).card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun _ hp => by simp_all) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simp_all)
      (fun p hp => ⟨(p.2, p.1), by simp_all, by simp⟩)
  have hoff : s.offDiag = ((s ×ˢ s).filter fun p => p.1 < p.2) ∪
      ((s ×ˢ s).filter fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, mem_union, mem_filter, mem_product]
    exact ⟨fun ⟨ha, hb, hne⟩ => (lt_or_gt_of_ne hne).imp (fun h => ⟨⟨ha, hb⟩, h⟩)
        (fun h => ⟨⟨ha, hb⟩, h⟩),
      fun h => h.elim (fun ⟨⟨ha, hb⟩, h⟩ => ⟨ha, hb, ne_of_lt h⟩)
        (fun ⟨⟨ha, hb⟩, h⟩ => ⟨ha, hb, ne_of_gt h⟩)⟩
  have hdisj : Disjoint ((s ×ˢ s).filter fun p => p.1 < p.2)
      ((s ×ˢ s).filter fun p => p.2 < p.1) :=
    Finset.disjoint_left.2 fun _ h1 h2 => lt_asymm (mem_filter.1 h1).2 (mem_filter.1 h2).2
  have hc := congrArg Finset.card hoff
  rw [Finset.card_union_of_disjoint hdisj, hgt, Finset.offDiag_card,
    show s.card * s.card - s.card = s.card * (s.card - 1) by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]] at hc
  omega

/-- Cardinality of `bgkValidPairs N` satisfies `2 * (bgkValidPairs N).card = N * (N - 1)`. -/
theorem card_bgkValidPairs (N : ℕ) :
    2 * (bgkValidPairs N).card = N * (N - 1) := by
  have h : bgkValidPairs N =
      ((Finset.univ : Finset (Fin N)) ×ˢ Finset.univ).filter fun p => p.1 < p.2 := by
    ext p; simp [bgkValidPairs]
  rw [h, two_mul_card_lt_pairs]
  simp

private theorem card_bgkValidPairs_prod_univ (N : ℕ) :
    (bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).card =
      9 * (bgkValidPairs N).card := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `bgkAvgWin N C` is nonnegative for every `N` and `C`. -/
theorem bgkAvgWin_nonneg (N : ℕ) (C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)) :
    0 ≤ bgkAvgWin N C := by
  unfold bgkAvgWin
  positivity

/-- `bgkAvgWin N C` is at most `1` for every `N` and `C`. -/
theorem bgkAvgWin_le_one (N : ℕ) (C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)) :
    bgkAvgWin N C ≤ 1 := by
  unfold bgkAvgWin
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_bgkValidPairs_prod_univ N)

/-- If `C` accepts every valid input `(i₁ < i₂, r, c)` at `2 ≤ N`, then `bgkAvgWin N C = 1`. -/
theorem bgkAvgWin_eq_one_of_forall {N : ℕ} (hN : 2 ≤ N)
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)}
    (hall : ∀ (i₁ i₂ : Fin N) (r c : Fin 3), i₁ < i₂ →
      bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true) :
    bgkAvgWin N C = 1 := by
  have hvp : 0 < (bgkValidPairs N).card := by
    have h2 := card_bgkValidPairs N
    have hmul : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  unfold bgkAvgWin
  rw [Finset.filter_true_of_mem fun ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ hx =>
      hall i₁ i₂ r c (mem_filter.1 (mem_product.1 hx).1).2,
    card_bgkValidPairs_prod_univ]
  have hne : (9 * ((bgkValidPairs N).card : ℝ)) ≠ 0 := by positivity
  push_cast
  exact div_self hne

/-- Additive splitting of the Pauli-frame symplectic inner product under pointwise XOR
`z w = zA w ^^ zB w`. -/
theorem bgkSympInner_pauliFrame_xor (N : ℕ) (i₁ i₂ : Fin N) (r c : Fin 3)
    {z zA zB : Fin (bgkQubits N) → Bool} (hsplit : ∀ w, z w = (zA w ^^ zB w)) :
    bgkSympInner r c (bgkPauliFrame N i₁ i₂ z) =
      (bgkSympInner r c (bgkPauliFrame N i₁ i₂ zA) ^^
       bgkSympInner r c (bgkPauliFrame N i₁ i₂ zB)) := by
  have hX : ∀ t : Fin 2,
      bgkFrameX N i₁ i₂ t z = (bgkFrameX N i₁ i₂ t zA ^^ bgkFrameX N i₁ i₂ t zB) := fun t => by
    unfold bgkFrameX
    rw [← Cslib.parityOn_add]
    exact Cslib.parityOn_congr fun w _ => (hsplit _).trans (Bool.add_eq_xor _ _).symm
  have hZ : ∀ t : Fin 2,
      bgkFrameZ N i₁ i₂ t z = (bgkFrameZ N i₁ i₂ t zA ^^ bgkFrameZ N i₁ i₂ t zB) := fun t => by
    unfold bgkFrameZ
    rw [← Cslib.parityOn_add]
    exact Cslib.parityOn_congr fun w _ => (hsplit _).trans (Bool.add_eq_xor _ _).symm
  simp only [bgkSympInner, bgkPauliFrame, hX, hZ, Bool.and_xor_distrib_left]
  simp only [← Bool.add_eq_xor]
  ring

/-- Good-pair reduction to `Cslib.PCP.TwoProverGame.exists_not_accepts_magicSquare` (`≤ 8 / 9`):
whenever `i₁ < i₂` are uncoupled (`∀ w, ¬ (i₁ ∈ cone w ∧ i₂ ∈ cone w)`) and neither endpoint's
own 2-qubit readout lies in the other's light-cone, `C` satisfies at most `8` of the `9`
magic-square questions `(r, c) ∈ Fin 3 × Fin 3`. -/
private theorem bgk_good_pair_win_le {N : ℕ}
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)}
    {cone : Fin (bgkQubits N) → Finset (Fin N)}
    (hdep : ∀ w, DependsOn (fun τ => C τ w) (cone w : Set (Fin N)))
    {i₁ i₂ : Fin N}
    (hunc : ∀ w, ¬ (i₁ ∈ cone w ∧ i₂ ∈ cone w))
    (hA0 : i₂ ∉ cone (bgkTrackQubit N 0 (bgkSitePos N i₁)))
    (hA1 : i₂ ∉ cone (bgkTrackQubit N 1 (bgkSitePos N i₁)))
    (hB0 : i₁ ∉ cone (bgkTrackQubit N 0 (bgkSitePos N i₂)))
    (hB1 : i₁ ∉ cone (bgkTrackQubit N 1 (bgkSitePos N i₂))) :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true).card ≤ 8 := by
  classical
  let zA (r : Fin 3) (w : Fin (bgkQubits N)) : Bool :=
    if i₁ ∈ cone w then C (bgkInputTag N i₁ i₂ r 0) w else false
  let zB (c : Fin 3) (w : Fin (bgkQubits N)) : Bool :=
    if i₁ ∈ cone w then false else C (bgkInputTag N i₁ i₂ 0 c) w
  have hindep_c : ∀ (r c : Fin 3) (w : Fin (bgkQubits N)), i₂ ∉ cone w →
      C (bgkInputTag N i₁ i₂ r c) w = C (bgkInputTag N i₁ i₂ r 0) w := fun r c w hi2 =>
    hdep w fun s hs => by
      have hs2 : s ≠ i₂ := fun h => hi2 (h ▸ hs)
      simp [bgkInputTag, hs2]
  have hindep_r : ∀ (r c : Fin 3) (w : Fin (bgkQubits N)), i₁ ∉ cone w →
      C (bgkInputTag N i₁ i₂ r c) w = C (bgkInputTag N i₁ i₂ 0 c) w := fun r c w hi1 =>
    hdep w fun s hs => by
      have hs1 : s ≠ i₁ := fun h => hi1 (h ▸ hs)
      simp [bgkInputTag, hs1]
  have hsymp_split : ∀ r c : Fin 3,
      bgkSympInner r c (bgkPauliFrame N i₁ i₂ (C (bgkInputTag N i₁ i₂ r c))) =
        (bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zA r)) ^^
         bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zB c))) := fun r c =>
    bgkSympInner_pauliFrame_xor N i₁ i₂ r c fun w => by
      by_cases hi1 : i₁ ∈ cone w
      · simp only [zA, zB, hi1, ↓reduceIte, Bool.xor_false]
        exact hindep_c r c w fun h2 => hunc w ⟨hi1, h2⟩
      · simp only [zA, zB, hi1, ↓reduceIte, Bool.false_xor]
        exact hindep_r r c w hi1
  have hA_indep : ∀ r c : Fin 3,
      bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r c)) =
        bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r 0)) := fun r c => by
    simp only [bgkAliceBits, hindep_c r c _ hA0, hindep_c r c _ hA1]
  have hB_indep : ∀ r c : Fin 3,
      bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ r c)) =
        bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ 0 c)) := fun r c => by
    simp only [bgkBobBits, hindep_r r c _ hB0, hindep_r r c _ hB1]
  let chi (r c : Fin 3) : Bool := decide (r = 2 ∧ (c = 0 ∨ c = 1))
  let ha (r : Fin 3) : Bool × Bool × Bool :=
    let a := bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r 0))
    let f := bgkPauliFrame N i₁ i₂ (zA r)
    (a.1 ^^ bgkSympInner r 0 f ^^ chi r 0,
     a.2.1 ^^ bgkSympInner r 1 f ^^ chi r 1,
     a.2.2 ^^ bgkSympInner r 2 f ^^ chi r 2)
  let hb (c : Fin 3) : Bool × Bool × Bool :=
    let b := bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ 0 c))
    let f := bgkPauliFrame N i₁ i₂ (zB c)
    (b.1 ^^ bgkSympInner 0 c f ^^ chi 0 c,
     b.2.1 ^^ bgkSympInner 1 c f ^^ chi 1 c,
     b.2.2 ^^ bgkSympInner 2 c f ^^ chi 2 c)
  have hxor3_distrib : ∀ a0 a1 a2 s0 s1 s2 c0 c1 c2 : Bool,
      (((a0 ^^ s0 ^^ c0) ^^ (a1 ^^ s1 ^^ c1)) ^^ (a2 ^^ s2 ^^ c2)) =
      ((((a0 ^^ a1) ^^ a2) ^^ ((s0 ^^ s1) ^^ s2)) ^^ ((c0 ^^ c1) ^^ c2)) :=
    fun _ _ _ _ _ _ _ _ _ => by
    simp only [← Bool.add_eq_xor]
    ring
  have ha_xor : ∀ r : Fin 3, Cslib.PCP.TwoProverGame.xor₃ (ha r) = false := fun r => by
    have hchi : ((chi r 0 ^^ chi r 1) ^^ chi r 2) = false := by fin_cases r <;> decide
    simp only [Cslib.PCP.TwoProverGame.xor₃, ha, bgkAliceBits]
    rw [hxor3_distrib, bgkSympInner_row_xor, hchi]
    simp
  have hb_xor : ∀ c : Fin 3, Cslib.PCP.TwoProverGame.xor₃ (hb c) = true := fun c => by
    have hchi : ((chi 0 c ^^ chi 1 c) ^^ chi 2 c) = !decide (c = 2) := by fin_cases c <;> decide
    simp only [Cslib.PCP.TwoProverGame.xor₃, hb, bgkBobBits]
    rw [hxor3_distrib, bgkSympInner_col_xor, hchi]
    cases C (bgkInputTag N i₁ i₂ 0 c) (bgkTrackQubit N 0 (bgkSitePos N i₂)) <;>
      cases C (bgkInputTag N i₁ i₂ 0 c) (bgkTrackQubit N 1 (bgkSitePos N i₂)) <;>
      cases decide (c = 2) <;> rfl
  have hred : ∀ r c : Fin 3,
      bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true →
      Cslib.PCP.TwoProverGame.magicSquare.accepts r c (ha r) (hb c) := fun r c hacc => by
    refine ⟨ha_xor r, hb_xor c, ?_⟩
    simp only [bgkAccepts, decide_eq_true_eq, hA_indep r c, hB_indep r c, hsymp_split r c] at hacc
    have hentA : Cslib.PCP.TwoProverGame.entry₃ (ha r) c =
        (Cslib.PCP.TwoProverGame.entry₃ (bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r 0))) c ^^
          bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zA r)) ^^ chi r c) := by
      fin_cases c <;> rfl
    have hentB : Cslib.PCP.TwoProverGame.entry₃ (hb c) r =
        (Cslib.PCP.TwoProverGame.entry₃ (bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ 0 c))) r ^^
          bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zB c)) ^^ chi r c) := by
      fin_cases r <;> rfl
    rw [hentA, hentB]
    have hEq : ∀ a b s t k : Bool, (a ^^ b) = (s ^^ t) → (a ^^ s ^^ k) = (b ^^ t ^^ k) := by
      decide
    exact hEq _ _ _ _ _ hacc
  obtain ⟨r₀, c₀, hfail⟩ := Cslib.PCP.TwoProverGame.exists_not_accepts_magicSquare ha hb
  have hnotmem : (r₀, c₀) ∉ Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
      bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true) := fun hmem =>
    hfail (hred r₀ c₀ (mem_filter.1 hmem).2)
  have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true) ⊆
      Finset.univ.erase (r₀, c₀) :=
    Finset.subset_erase.2 ⟨Finset.subset_univ _, hnotmem⟩
  calc (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
          bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true).card
      ≤ (Finset.univ.erase (r₀, c₀)).card := Finset.card_le_card hsub
    _ = 8 := by simp

/-- Predicate that a valid endpoint pair `(i₁, i₂)` is coupled by a light-cone family `cone`
(either sharing a common output cone, or one endpoint lying inside the other's readout cones). -/
private def bgkIsBadPair (N : ℕ) (cone : Fin (bgkQubits N) → Finset (Fin N))
    (p : Fin N × Fin N) : Prop :=
  (∃ w, p.1 ∈ cone w ∧ p.2 ∈ cone w) ∨
  p.2 ∈ cone (bgkTrackQubit N 0 (bgkSitePos N p.1)) ∨
  p.2 ∈ cone (bgkTrackQubit N 1 (bgkSitePos N p.1)) ∨
  p.1 ∈ cone (bgkTrackQubit N 0 (bgkSitePos N p.2)) ∨
  p.1 ∈ cone (bgkTrackQubit N 1 (bgkSitePos N p.2))

open scoped Classical in
/-- Light-cone bad-pair counting bound: any light-cone family of size at most `L` couples at most
`2 * N * L ^ 2` ordered endpoint pairs `(i₁ < i₂)`. -/
private theorem card_bgkBadPairs_le {N L : ℕ}
    {cone : Fin (bgkQubits N) → Finset (Fin N)} (hcard : ∀ w, (cone w).card ≤ L) :
    ((bgkValidPairs N).filter (bgkIsBadPair N cone)).card ≤ 2 * N * L ^ 2 := by
  classical
  let badPairs := (bgkValidPairs N).filter (bgkIsBadPair N cone)
  let ordPair (s j : Fin N) : Fin N × Fin N := if s < j then (s, j) else (j, s)
  let bad1 : Finset (Fin N × Fin N) :=
    Finset.univ.biUnion fun w : Fin (bgkQubits N) => (cone w ×ˢ cone w).filter fun p => p.1 < p.2
  let bad2 : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin 2)).biUnion fun st =>
      (cone (bgkTrackQubit N st.2 (bgkSitePos N st.1))).image (ordPair st.1)
  have hsub : badPairs ⊆ bad1 ∪ bad2 := by
    intro p hp
    have hlt : p.1 < p.2 := (mem_filter.1 (mem_filter.1 hp).1).2
    have hnotlt : ¬ (p.2 < p.1) := lt_asymm hlt
    rcases (mem_filter.1 hp).2 with ⟨w, hw1, hw2⟩ | hA0 | hA1 | hB0 | hB1
    · exact mem_union_left _ (mem_biUnion.2 ⟨w, mem_univ _,
        mem_filter.2 ⟨mem_product.2 ⟨hw1, hw2⟩, hlt⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨(p.1, 0), mem_univ _,
        mem_image.2 ⟨p.2, hA0, by simp [ordPair, hlt]⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨(p.1, 1), mem_univ _,
        mem_image.2 ⟨p.2, hA1, by simp [ordPair, hlt]⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨(p.2, 0), mem_univ _,
        mem_image.2 ⟨p.1, hB0, by simp [ordPair, hnotlt]⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨(p.2, 1), mem_univ _,
        mem_image.2 ⟨p.1, hB1, by simp [ordPair, hnotlt]⟩⟩)
  have h1 : 2 * bad1.card ≤ (bgkQubits N) * (L * (L - 1)) :=
    calc 2 * bad1.card
        ≤ 2 * ∑ w : Fin (bgkQubits N), ((cone w ×ˢ cone w).filter fun p => p.1 < p.2).card :=
          Nat.mul_le_mul_left 2 Finset.card_biUnion_le
      _ = ∑ w : Fin (bgkQubits N), 2 * ((cone w ×ˢ cone w).filter fun p => p.1 < p.2).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _w : Fin (bgkQubits N), L * (L - 1) := Finset.sum_le_sum fun w _ => by
          rw [two_mul_card_lt_pairs]
          exact Nat.mul_le_mul (hcard w) (Nat.sub_le_sub_right (hcard w) 1)
      _ = (bgkQubits N) * (L * (L - 1)) := by simp
  have h2 : bad2.card ≤ 2 * N * L :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ =>
      Finset.card_image_le.trans (hcard _)).trans_eq (by simp [mul_comm])
  have h1' : 2 * bad1.card ≤ 4 * N * (L * (L - 1)) :=
    h1.trans (Nat.mul_le_mul_right _ (by unfold bgkQubits; omega))
  have hu : badPairs.card ≤ bad1.card + bad2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htot : 2 * badPairs.card ≤ 4 * N * (L * (L - 1)) + 4 * N * L := by linarith
  change badPairs.card ≤ _
  cases L with
  | zero =>
    simp only [Nat.zero_sub, mul_zero, add_zero] at htot ⊢
    omega
  | succ k =>
    have h4 : 4 * N * ((k + 1) * (k + 1 - 1)) + 4 * N * (k + 1) = 2 * (2 * N * (k + 1) ^ 2) := by
      rw [Nat.add_sub_cancel]
      ring
    omega

/-- **Unconditional bounded light-cone average-case lower bound**: following the 1D light-cone
reduction to the magic square game of [BravyiGossetKonigTomamichel2020] (see
`## Relation to the source`), any deterministic classical function `C` of light-cone size at most
`L` achieves uniform average winning probability at most `8 / 9 + 4 * L ^ 2 / (9 * (N - 1))` for
all `N ≥ 2`. -/
theorem bgk_lightCone_avg_win_le {N L : ℕ} (hN : 2 ≤ N)
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)} (hC : HasLightCone L C) :
    bgkAvgWin N C ≤ 8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
  classical
  obtain ⟨cone, hcard, hdep⟩ := hC
  let badPairs : Finset (Fin N × Fin N) := (bgkValidPairs N).filter (bgkIsBadPair N cone)
  have hbad_bound : badPairs.card ≤ 2 * N * L ^ 2 := card_bgkBadPairs_le hcard
  have hwin_sum :
      ((bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun x =>
          bgkAccepts N x.1.1 x.1.2 x.2.1 x.2.2
            (C (bgkInputTag N x.1.1 x.1.2 x.2.1 x.2.2)) = true).card ≤
      8 * (bgkValidPairs N).card + badPairs.card := by
    have hfib : ((bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun x =>
          bgkAccepts N x.1.1 x.1.2 x.2.1 x.2.2
            (C (bgkInputTag N x.1.1 x.1.2 x.2.1 x.2.2)) = true).card =
        ∑ p ∈ bgkValidPairs N,
          (Finset.univ.filter fun q : Fin 3 × Fin 3 =>
            bgkAccepts N p.1 p.2 q.1 q.2 (C (bgkInputTag N p.1 p.2 q.1 q.2)) = true).card := by
      rw [Finset.card_eq_sum_card_fiberwise (t := bgkValidPairs N) (f := Prod.fst)
        (fun x hx => (mem_product.1 (mem_filter.1 hx).1).1)]
      refine sum_congr rfl fun p hp => Finset.card_bij (fun x _ => x.2)
        (fun x hx => mem_filter.2 ⟨mem_univ _, by
          have h1 := (mem_filter.1 (mem_filter.1 hx).1).2
          have h2 : x.1 = p := (mem_filter.1 hx).2
          rwa [h2] at h1⟩)
        (fun x₁ hx₁ x₂ hx₂ h => Prod.ext ((mem_filter.1 hx₁).2.trans (mem_filter.1 hx₂).2.symm) h)
        (fun q hq => ⟨(p, q), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hp, mem_univ q⟩,
          (mem_filter.1 hq).2⟩, rfl⟩, rfl⟩)
    rw [hfib]
    have hsplit : ∑ p ∈ bgkValidPairs N,
        (Finset.univ.filter fun q : Fin 3 × Fin 3 =>
          bgkAccepts N p.1 p.2 q.1 q.2 (C (bgkInputTag N p.1 p.2 q.1 q.2)) = true).card ≤
      ∑ p ∈ bgkValidPairs N, (8 + if bgkIsBadPair N cone p then 1 else 0) := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hb : bgkIsBadPair N cone p
      · rw [ite_eq_left hb]
        exact (Finset.card_filter_le _ _).trans (by simp)
      · rw [ite_eq_right hb, add_zero]
        dsimp only [bgkIsBadPair] at hb
        push Not at hb
        exact bgk_good_pair_win_le hdep (fun w hw => hb.1 w hw.1 hw.2)
          hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
    refine hsplit.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_boole]
    exact le_rfl
  unfold bgkAvgWin
  have hvp_card := card_bgkValidPairs N
  have hvp_pos : (0 : ℝ) < ((bgkValidPairs N).card : ℝ) := by
    have h1 : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : 0 < (bgkValidPairs N).card := by omega
    exact_mod_cast h2
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hwinR : (((bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun x =>
          bgkAccepts N x.1.1 x.1.2 x.2.1 x.2.2
            (C (bgkInputTag N x.1.1 x.1.2 x.2.1 x.2.2)) = true).card : ℝ) ≤
      8 * ((bgkValidPairs N).card : ℝ) + (badPairs.card : ℝ) := by
    exact_mod_cast hwin_sum
  have hbadR : (badPairs.card : ℝ) ≤ 2 * (N : ℝ) * (L : ℝ) ^ 2 := by exact_mod_cast hbad_bound
  have hvpR : 2 * ((bgkValidPairs N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have hcast : (2 * (bgkValidPairs N).card : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast hvp_card
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hcast
    simpa using hcast
  rw [div_le_iff₀ (by positivity)]
  have hdiv_eq : (8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1))) *
      (9 * ((bgkValidPairs N).card : ℝ)) =
      8 * ((bgkValidPairs N).card : ℝ) + 2 * (N : ℝ) * (L : ℝ) ^ 2 := by
    field_simp
    linear_combination 2 * (L : ℝ) ^ 2 * hvpR
  linarith

/-- **Exact bounded light-cone impossibility**: following [BravyiGossetKonigTomamichel2020]
(see `## Relation to the source`), whenever `4 * L ^ 2 + 1 < N`, no deterministic classical
function `C` with light-cone size at most `L` satisfies `bgkAccepts` on all valid inputs. -/
theorem bgk_lightCone_not_exact {N L : ℕ} (hN : 4 * L ^ 2 + 1 < N)
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)} (hC : HasLightCone L C) :
    ∃ (i₁ i₂ : Fin N) (r c : Fin 3), i₁ < i₂ ∧
      bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = false := by
  by_contra h
  push Not at h
  have hN2 : 2 ≤ N := by omega
  have havg1 : bgkAvgWin N C = 1 :=
    bgkAvgWin_eq_one_of_forall hN2 fun i₁ i₂ r c hlt =>
      Bool.eq_true_of_not_eq_false (h i₁ i₂ r c hlt)
  have hle := bgk_lightCone_avg_win_le hN2 hC
  rw [havg1] at hle
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hlt1 : 4 * (L : ℝ) ^ 2 < (N : ℝ) - 1 := by
    have : 4 * (L : ℝ) ^ 2 + 1 < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hfrac : 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) < 1 / 9 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- **Unconditional mixture bounded light-cone lower bound**: following
[BravyiGossetKonigTomamichel2020] (see `## Relation to the source`), any finite probability
distribution `μ` over classical functions of light-cone size at most `L` has expected average
winning probability at most `8 / 9 + 4 * L ^ 2 / (9 * (N - 1))`. -/
theorem bgk_lightCone_mixture_avg_win_le {N L : ℕ} (hN : 2 ≤ N) {Ω : Type*} [Fintype Ω]
    (μ : PMF Ω) (C : Ω → (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool))
    (hC : ∀ ω, HasLightCone L (C ω)) :
    ∑ ω : Ω, (μ ω).toReal * bgkAvgWin N (C ω) ≤
      8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
  have hsum_one : ∑ ω : Ω, (μ ω).toReal = 1 := by
    have h1 : ∑ ω : Ω, μ ω = 1 := by simpa [tsum_fintype] using μ.tsum_coe
    have hfin : ∀ ω ∈ (Finset.univ : Finset Ω), μ ω ≠ ⊤ := fun ω _ => μ.apply_ne_top ω
    have h2 := ENNReal.toReal_sum hfin
    rw [h1, ENNReal.toReal_one] at h2
    exact h2.symm
  calc ∑ ω : Ω, (μ ω).toReal * bgkAvgWin N (C ω)
      ≤ ∑ ω : Ω, (μ ω).toReal * (8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1))) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (bgk_lightCone_avg_win_le hN (hC ω)) ENNReal.toReal_nonneg
    _ = (∑ ω : Ω, (μ ω).toReal) * (8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1))) := by
        rw [Finset.sum_mul]
    _ = 8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by rw [hsum_one, one_mul]

/-! ### Exact 3-bit site-tag encoding and single input-independent coherent `QNC⁰` circuit -/

/-- Exact 3-bit bijection `BGKSiteTag ≃ (Fin 3 → Bool)`. Bit `0` is `true` precisely for tags
that apply Hadamard gates on the site's odd-position qubits (`.path` and `.alice r`). -/
@[expose] def bgkTagEquiv : BGKSiteTag ≃ (Fin 3 → Bool) where
  toFun
    | .off => ![false, false, false]
    | .bob 0 => ![false, false, true]
    | .bob 1 => ![false, true, false]
    | .bob 2 => ![false, true, true]
    | .path => ![true, false, false]
    | .alice 0 => ![true, false, true]
    | .alice 1 => ![true, true, false]
    | .alice 2 => ![true, true, true]
  invFun b :=
    match b 0, b 1, b 2 with
    | false, false, false => .off
    | false, false, true => .bob 0
    | false, true, false => .bob 1
    | false, true, true => .bob 2
    | true, false, false => .path
    | true, false, true => .alice 0
    | true, true, false => .alice 1
    | true, true, true => .alice 2
  left_inv t := by
    cases t with
    | off => rfl
    | path => rfl
    | alice r => fin_cases r <;> rfl
    | bob c => fin_cases c <;> rfl
  right_inv b := by
    funext i
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
      (fin_cases i <;> simp [h0, h1, h2])

/-- Bit-string encoding of a site-tag assignment `τ : Fin N → BGKSiteTag` into `3 * N` bits
(three consecutive bits `3 * s, 3 * s + 1, 3 * s + 2` per site `s`). -/
@[expose] def bgkEncodeTags (N : ℕ) (τ : Fin N → BGKSiteTag) : Fin (3 * N) → Bool :=
  fun k => bgkTagEquiv (τ ⟨k.val / 3, by have := k.isLt; omega⟩) ⟨k.val % 3,
      Nat.mod_lt _ (by omega)⟩

/-- Embedding of the `3 * N`-qubit classical input register into the coherent register of
`3 * N + bgkQubits N` qubits. -/
@[expose] def bgkInEmb (N : ℕ) : Fin (3 * N) ↪ Fin (3 * N + bgkQubits N) :=
  blockEmb 0 (by omega)

/-- Embedding of the `bgkQubits N`-qubit work register into the coherent register of
`3 * N + bgkQubits N` qubits. -/
@[expose] def bgkWorkEmb (N : ℕ) : Fin (bgkQubits N) ↪ Fin (3 * N + bgkQubits N) :=
  blockEmb (3 * N) (le_refl _)

private theorem bgkInEmb_val (N : ℕ) (i : Fin (3 * N)) : (bgkInEmb N i).val = i.val := by
  change (blockEmb 0 (by omega) i : ℕ) = i.val
  simp

private theorem bgkWorkEmb_val (N : ℕ) (q : Fin (bgkQubits N)) :
    (bgkWorkEmb N q).val = q.val + 3 * N := by
  change (blockEmb (3 * N) (le_refl _) q : ℕ) = q.val + 3 * N
  simp

/-- Underlying block-diagonal matrix of `ctrlGate U`: acts as `U c` on target wires
`k, …, k + m - 1` when the `k`-bit control string is `c`, and is `0` off the control diagonal. -/
private noncomputable def ctrlGateMatrix {k m : ℕ} (U : (Fin k → Bool) → Gate m) :
    Matrix (Fin (k + m) → Bool) (Fin (k + m) → Bool) ℂ :=
  Matrix.of fun y x =>
    if (fun i : Fin k => y ⟨i.val, by omega⟩) = (fun i : Fin k => x ⟨i.val, by omega⟩) then
      (U (fun i : Fin k => x ⟨i.val, by omega⟩) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
        (fun j : Fin m => y ⟨k + j.val, by omega⟩)
        (fun j : Fin m => x ⟨k + j.val, by omega⟩)
    else 0

private theorem ctrlGateMatrix_mem_unitaryGroup {k m : ℕ} (U : (Fin k → Bool) → Gate m) :
    ctrlGateMatrix U ∈ Matrix.unitaryGroup (Fin (k + m) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [ctrlGateMatrix, Matrix.star_apply, Matrix.of_apply]
  let eqv : (Fin (k + m) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) :=
    (finSumFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin m) Bool)
  have heqv₁ : ∀ z, (fun i : Fin k => z ⟨i.val, by omega⟩) = (eqv z).1 := fun _ => rfl
  have heqv₂ : ∀ z, (fun j : Fin m => z ⟨k + j.val, by omega⟩) = (eqv z).2 := fun _ => rfl
  let term : (Fin k → Bool) × (Fin m → Bool) → ℂ := fun p =>
    (if (eqv y).1 = p.1 then (U p.1 : Matrix _ _ ℂ) (eqv y).2 p.2 else 0) *
      star (if (eqv x).1 = p.1 then (U p.1 : Matrix _ _ ℂ) (eqv x).2 p.2 else 0)
  have hsum :
      (∑ z : Fin (k + m) → Bool, term (eqv z)) =
        ∑ c : Fin k → Bool, ∑ w : Fin m → Bool, term (c, w) :=
    (Fintype.sum_equiv eqv _ term fun _ => rfl).trans (Fintype.sum_prod_type term)
  simp only [heqv₁, heqv₂]
  change (∑ z : Fin (k + m) → Bool, term (eqv z)) = _
  rw [hsum, if_congr (eqv.injective.eq_iff.symm.trans Prod.ext_iff) rfl rfl]
  by_cases hcx : (eqv y).1 = (eqv x).1
  · rw [Finset.sum_eq_single (eqv x).1]
    · simp only [term, hcx, ↓reduceIte, true_and]
      have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (U (eqv x).1).property)
        (eqv y).2) (eqv x).2
      rw [Matrix.mul_apply, Matrix.one_apply] at hU
      simpa [Matrix.star_apply] using hU
    · intro c _ hne
      simp [term, hcx, Ne.symm hne]
    · intro h
      exact absurd (mem_univ _) h
  · rw [ite_eq_right (fun h => hcx h.1)]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hy : (eqv y).1 = c
    · have hx : (eqv x).1 ≠ c := fun h => hcx (hy.trans h.symm)
      simp [term, hy, hx]
    · simp [term, hy]

/-- Block-diagonal controlled gate on `k + m` qubits: reads the `k`-bit control string on wires
`0, …, k - 1` (leaving them unchanged) and applies the unitary `U c : Gate m` to target wires
`k, …, k + m - 1`. -/
private noncomputable def ctrlGate {k m : ℕ} (U : (Fin k → Bool) → Gate m) : Gate (k + m) :=
  ⟨ctrlGateMatrix U, ctrlGateMatrix_mem_unitaryGroup U⟩

/-- The 2-qubit Clifford unitary applied to the even-position pair `(0, 2s), (1, 2s)` at a site
carrying tag `tag`. -/
private noncomputable def bgkEvenSiteGate : BGKSiteTag → Gate 2
  | .off => 1
  | .path => hadamardLeftGate * hadamardRightGate
  | .alice r => rowGate r
  | .bob c => colGate c

/-- Wire embedding for the 5-qubit site-`s` controlled gate in coherent Layer 4:
wires `0, 1, 2` are site `s`'s 3 input tag qubits (`3*s, 3*s+1, 3*s+2`) and wires `3, 4` are the
even-position work qubits `(0, 2s)` and `(1, 2s)`. -/
private def bgkCoherentLayer4Wires (N : ℕ) (s : Fin N) :
    Fin (3 + 2) ↪ Fin (3 * N + bgkQubits N) :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => bgkInEmb N ⟨3 * s.val, by have := s.isLt; omega⟩
    | ⟨1, _⟩ => bgkInEmb N ⟨3 * s.val + 1, by have := s.isLt; omega⟩
    | ⟨2, _⟩ => bgkInEmb N ⟨3 * s.val + 2, by have := s.isLt; omega⟩
    | ⟨3, _⟩ => bgkWorkEmb N (bgkTrackQubit N 0 (bgkSitePos N s))
    | ⟨4, _⟩ => bgkWorkEmb N (bgkTrackQubit N 1 (bgkSitePos N s)), by
    intro a b hab
    have hval := congrArg Fin.val hab
    have hs := s.isLt
    fin_cases a <;> fin_cases b <;>
      dsimp at hval hab <;>
      simp only [bgkInEmb, bgkWorkEmb, blockEmb_apply_val, bgkTrackQubit, bgkSitePos] at hval <;>
      first | rfl | omega⟩

private theorem bgkCoherentLayer4Wires_lt_three (N : ℕ) (s : Fin N) (k : Fin (3 + 2)) :
    (k.val < 3 → (bgkCoherentLayer4Wires N s k).val < 3 * N ∧
      (bgkCoherentLayer4Wires N s k).val / 3 = s.val) ∧
    (3 ≤ k.val → 3 * N ≤ (bgkCoherentLayer4Wires N s k).val ∧
      ((bgkCoherentLayer4Wires N s k).val - 3 * N) % (2 * N - 1) / 2 = s.val) := by
  have hs := s.isLt
  have hin (c : ℕ) (hc : c < 3) :
      (bgkInEmb N ⟨3 * s.val + c, by omega⟩).val < 3 * N ∧
      (bgkInEmb N ⟨3 * s.val + c, by omega⟩).val / 3 = s.val := by
    rw [bgkInEmb_val]; dsimp; omega
  have hwk (t : Fin 2) :
      3 * N ≤ (bgkWorkEmb N (bgkTrackQubit N t (bgkSitePos N s))).val ∧
      ((bgkWorkEmb N (bgkTrackQubit N t (bgkSitePos N s))).val - 3 * N) % (2 * N - 1) / 2 = s.val :=
          by
    rw [bgkWorkEmb_val]; dsimp only [bgkTrackQubit, bgkSitePos]
    have hlt : 2 * s.val < 2 * N - 1 := by omega
    fin_cases t
    · simp only [zero_mul, zero_add, Nat.add_sub_cancel, Nat.mod_eq_of_lt hlt]; omega
    · simp only [one_mul, Nat.add_sub_cancel, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]; omega
  match k with
  | ⟨0, _⟩ => exact ⟨fun _ => hin 0 (by omega), fun h => by dsimp at h; omega⟩
  | ⟨1, _⟩ => exact ⟨fun _ => hin 1 (by omega), fun h => by dsimp at h; omega⟩
  | ⟨2, _⟩ => exact ⟨fun _ => hin 2 (by omega), fun h => by dsimp at h; omega⟩
  | ⟨3, _⟩ => exact ⟨fun h => by dsimp at h; omega, fun _ => hwk 0⟩
  | ⟨4, _⟩ => exact ⟨fun h => by dsimp at h; omega, fun _ => hwk 1⟩

private theorem bgkCoherentLayer4Wires_0 (N : ℕ) (s : Fin N) :
    bgkCoherentLayer4Wires N s 0 = bgkInEmb N ⟨3 * s.val, by have := s.isLt; omega⟩ := rfl

private theorem bgkCoherentLayer4Wires_1 (N : ℕ) (s : Fin N) :
    bgkCoherentLayer4Wires N s 1 = bgkInEmb N ⟨3 * s.val + 1, by have := s.isLt; omega⟩ := rfl

private theorem bgkCoherentLayer4Wires_2 (N : ℕ) (s : Fin N) :
    bgkCoherentLayer4Wires N s 2 = bgkInEmb N ⟨3 * s.val + 2, by have := s.isLt; omega⟩ := rfl

/-- Single 5-qubit controlled gate at site `s` for coherent Layer 4. -/
private noncomputable def bgkCoherentLayer4Gate (N : ℕ) (s : Fin N) :
    PlacedGate (3 * N + bgkQubits N) :=
  { arity := 3 + 2
    gate := ctrlGate fun b => bgkEvenSiteGate (bgkTagEquiv.symm b)
    wires := bgkCoherentLayer4Wires N s }

/-- Coherent Layer 4: for every site `s : Fin N`, a single 5-qubit gate controlled by site `s`'s
3 input tag qubits (`3*s, 3*s+1, 3*s+2`) acting on the even-position pair `(0, 2s), (1, 2s)`. -/
private noncomputable def bgkCoherentLayer4 (N : ℕ) :
    List (PlacedGate (3 * N + bgkQubits N)) :=
  (List.finRange N).map (bgkCoherentLayer4Gate N)

/-- Single 2-qubit controlled-Hadamard gate at `(t, s)` for coherent Layers 5–6. -/
private noncomputable def bgkCoherentOddGate (N : ℕ) (t : Fin 2) (s : Fin (N - 1)) :
    PlacedGate (3 * N + bgkQubits N) :=
  ⟨2, Gate.controlled Gate.hadamard, wire2
    (bgkInEmb N ⟨3 * s.val, by have := s.isLt; omega⟩)
    (bgkWorkEmb N (bgkTrackQubit N t ⟨2 * s.val + 1, by have := s.isLt; omega⟩))
    (fun h => by
      have hv := congrArg Fin.val h
      simp only [bgkInEmb, bgkWorkEmb, blockEmb_apply_val] at hv
      have := s.isLt; omega)⟩

/-- Coherent Layer 5 (`t = 0`) and Layer 6 (`t = 1`): controlled-Hadamard (`Gate.controlled
Gate.hadamard`) from input bit `0` of site `s` to the odd-position qubit `(t, 2*s + 1)`. -/
private noncomputable def bgkCoherentOddLayer (N : ℕ) (t : Fin 2) :
    List (PlacedGate (3 * N + bgkQubits N)) :=
  (List.finRange (N - 1)).map (bgkCoherentOddGate N t)

/-- **Single input-independent coherent `QNC⁰` layered circuit**: adapting the 1D Magic Square
protocol of [BravyiGossetKonigTomamichel2020] (see `## Relation to the source`) to a fixed
`N`-indexed depth-6 circuit on `3 * N + bgkQubits N` qubits (completely independent of `τ`) whose
6 disjoint layers prepare the 2-track 1D graph state on `bgkWorkEmb N` (Layers 1–3), apply
site-local 3-controlled even-site gates (Layer 4), and apply 2-qubit controlled-Hadamards on
track-0 and track-1 odd qubits (Layers 5–6). -/
noncomputable def bgkCoherentLayeredCircuit (N : ℕ) :
    List (List (PlacedGate (3 * N + bgkQubits N))) :=
  [Circuit.mapWires (bgkWorkEmb N) (bgkLayer1 N),
   Circuit.mapWires (bgkWorkEmb N) (bgkLayer2 N),
   Circuit.mapWires (bgkWorkEmb N) (bgkLayer3 N),
   bgkCoherentLayer4 N,
   bgkCoherentOddLayer N 0,
   bgkCoherentOddLayer N 1]

/-- Structural defining equation for Layers `0, 1, 2` of `bgkCoherentLayeredCircuit N`:
the three 1D path graph-state preparation layers mapped onto the work register `bgkWorkEmb N`. -/
theorem bgkCoherentLayeredCircuit_take_three (N : ℕ) :
    (bgkCoherentLayeredCircuit N).take 3 =
      ((bgkLayeredCircuit N (fun _ => .off)).take 3).map (Circuit.mapWires (bgkWorkEmb N)) := by
  simp [bgkCoherentLayeredCircuit, bgkLayeredCircuit]

/-- Structural characterization of Layer `3` (`bgkCoherentLayer4`) of
`bgkCoherentLayeredCircuit N`: `N` site-local 5-qubit gates acting on tag qubits `3*s, 3*s+1,
3*s+2` and even work qubits `(0, 2s), (1, 2s)`, applying the controlled site Clifford unitary. -/
theorem bgkCoherentLayeredCircuit_layer3 (N : ℕ) :
    ∃ (gs : Fin N → Gate (3 + 2))
      (ws : Fin N → Fin (3 + 2) ↪ Fin (3 * N + bgkQubits N)),
      (bgkCoherentLayeredCircuit N)[3]? =
        some ((List.finRange N).map fun s => ⟨3 + 2, gs s, ws s⟩) ∧
      (∀ s (k : Fin 3), ws s ⟨k.val, by omega⟩ =
        bgkInEmb N ⟨3 * s.val + k.val, by have := s.isLt; have := k.isLt; omega⟩) ∧
      (∀ s (t : Fin 2), ws s ⟨3 + t.val, by omega⟩ =
        bgkWorkEmb N (bgkTrackQubit N t (bgkSitePos N s))) ∧
      (∀ s y x, ((gs s : Gate (3 + 2)) :
          Matrix (Fin (3 + 2) → Bool) (Fin (3 + 2) → Bool) ℂ) y x =
        if (fun i : Fin 3 => y ⟨i.val, by omega⟩) =
            (fun i : Fin 3 => x ⟨i.val, by omega⟩) then
          (let hL : Gate 2 := place (wire1 0) Gate.hadamard
           let hR : Gate 2 := place (wire1 1) Gate.hadamard
           let siteGate : BGKSiteTag → Gate 2 := fun
             | .off => 1
             | .path => hL * hR
             | .alice 0 => hL * hR * Gate.swap
             | .alice 1 => 1
             | .alice 2 => Gate.swap * hL * Gate.cnot * hR
             | .bob 0 => Gate.swap * hR
             | .bob 1 => hL
             | .bob 2 => hL * Gate.cnot
           (siteGate (bgkTagEquiv.symm fun i => x ⟨i.val, by omega⟩) :
             Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (fun j => y ⟨3 + j.val, by omega⟩) (fun j => x ⟨3 + j.val, by omega⟩))
        else 0) := by
  refine ⟨fun _ => ctrlGate fun b => bgkEvenSiteGate (bgkTagEquiv.symm b),
    bgkCoherentLayer4Wires N, ?_, fun s k => by fin_cases k <;> rfl,
    fun s t => by fin_cases t <;> rfl, fun s y x => ?_⟩
  · simp [bgkCoherentLayeredCircuit, bgkCoherentLayer4, bgkCoherentLayer4Gate]
  · simp only [ctrlGate, ctrlGateMatrix, Matrix.of_apply]
    split_ifs with hctrl
    · cases bgkTagEquiv.symm fun i => x ⟨i.val, by omega⟩ with
      | off | path => rfl
      | alice r => fin_cases r <;> rfl
      | bob c => fin_cases c <;> rfl
    · rfl

/-- Defining equation for Layers `4` (`t = 0`) and `5` (`t = 1`) of `bgkCoherentLayeredCircuit N`:
controlled-Hadamard gates from site `s` tag bit `0` to odd work qubit `(t, 2*s + 1)`. -/
theorem bgkCoherentLayeredCircuit_oddLayer (N : ℕ) (t : Fin 2) :
    (bgkCoherentLayeredCircuit N)[4 + t.val]? =
      some ((List.finRange (N - 1)).map fun s =>
        ⟨2, Gate.controlled Gate.hadamard, wire2
          (bgkInEmb N ⟨3 * s.val, by have := s.isLt; omega⟩)
          (bgkWorkEmb N (bgkTrackQubit N t ⟨2 * s.val + 1, by have := s.isLt; omega⟩))
          (fun h => by
            have hv := congrArg Fin.val h
            simp only [bgkInEmb, bgkWorkEmb, blockEmb_apply_val] at hv
            have := s.isLt; omega)⟩) := by
  fin_cases t <;> simp [bgkCoherentLayeredCircuit, bgkCoherentOddLayer, bgkCoherentOddGate]

/-- The flattened `Cslib.Quantum.Circuit` corresponding to `bgkCoherentLayeredCircuit N`. -/
noncomputable abbrev bgkCoherentCircuit (N : ℕ) : Circuit (3 * N + bgkQubits N) :=
  (bgkCoherentLayeredCircuit N).flatten

/-- Constant depth `6` (completely independent of `N` and of the classical input). -/
theorem bgkCoherentLayeredCircuit_depth (N : ℕ) :
    (bgkCoherentLayeredCircuit N).length = 6 := by
  simp [bgkCoherentLayeredCircuit]

/-- Every gate in every layer of `bgkCoherentLayeredCircuit N` has constant bounded arity `≤ 5`
(at most `2` in Layers 1–3 and 5–6, and `5` in Layer 4). -/
theorem bgkCoherentLayeredCircuit_gate_arity (N : ℕ) :
    ∀ L ∈ bgkCoherentLayeredCircuit N, ∀ g ∈ L, g.arity ≤ 5 := by
  intro L hL g hg
  simp only [bgkCoherentLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Circuit.mapWires, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    have h2 := bgkLayeredCircuit_gate_arity N (fun _ => .off) (bgkLayer1 N)
      (by simp [bgkLayeredCircuit]) g₀ hg₀
    exact h2.trans (by omega)
  · simp only [Circuit.mapWires, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    have h2 := bgkLayeredCircuit_gate_arity N (fun _ => .off) (bgkLayer2 N)
      (by simp [bgkLayeredCircuit]) g₀ hg₀
    exact h2.trans (by omega)
  · simp only [Circuit.mapWires, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    have h2 := bgkLayeredCircuit_gate_arity N (fun _ => .off) (bgkLayer3 N)
      (by simp [bgkLayeredCircuit]) g₀ hg₀
    exact h2.trans (by omega)
  · simp only [bgkCoherentLayer4, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg; simp [bgkCoherentLayer4Gate]
  · simp only [bgkCoherentOddLayer, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg; simp [bgkCoherentOddGate]
  · simp only [bgkCoherentOddLayer, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg; simp [bgkCoherentOddGate]

private theorem isDisjointLayer_mapWires {m M : ℕ} (e : Fin m ↪ Fin M)
    {L : List (PlacedGate m)} (hL : IsDisjointLayer L) :
    IsDisjointLayer (Circuit.mapWires e L) := by
  unfold IsDisjointLayer at hL ⊢
  unfold Circuit.mapWires
  rw [List.pairwise_map]
  exact hL.imp fun h i j heq => h i j (e.injective heq)

private theorem isDisjointLayer_coherentOddLayer (N : ℕ) (t : Fin 2) :
    IsDisjointLayer (bgkCoherentOddLayer N t) := by
  unfold IsDisjointLayer bgkCoherentOddLayer
  rw [List.pairwise_map]
  refine (List.nodup_finRange (N - 1)).imp fun {s₁ s₂} hne i j heq => ?_
  have hv := congrArg Fin.val heq
  have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
  have hi : ∀ (s : Fin (N - 1)) (k : Fin (bgkCoherentOddGate N t s).arity),
      ((bgkCoherentOddGate N t s).wires k).val = 3 * s.val ∨
      ((bgkCoherentOddGate N t s).wires k).val = (t.val * (2 * N - 1) + (2 * s.val + 1)) + 3 * N :=
          by
    intro s k
    match k with
    | ⟨0, _⟩ => left; change (bgkInEmb N ⟨3 * s.val, _⟩).val = 3 * s.val; rw [bgkInEmb_val]
    | ⟨1, _⟩ =>
      right
      change (bgkWorkEmb N (bgkTrackQubit N t ⟨2 * s.val + 1, _⟩)).val = _
      rw [bgkWorkEmb_val]; simp [bgkTrackQubit]
  rcases hi s₁ i with h1 | h1 <;> rcases hi s₂ j with h2 | h2 <;>
    exact hne (Fin.ext (by omega))

/-- Every one of the 6 layers of `bgkCoherentLayeredCircuit N` consists of pairwise wire-disjoint
gates. -/
theorem bgkCoherentLayeredCircuit_disjoint (N : ℕ) :
    ∀ L ∈ bgkCoherentLayeredCircuit N, IsDisjointLayer L := by
  intro L hL
  simp only [bgkCoherentLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isDisjointLayer_mapWires _
      (bgkLayeredCircuit_disjoint N (fun _ => .off) _ (by simp [bgkLayeredCircuit]))
  · exact isDisjointLayer_mapWires _
      (bgkLayeredCircuit_disjoint N (fun _ => .off) _ (by simp [bgkLayeredCircuit]))
  · exact isDisjointLayer_mapWires _
      (bgkLayeredCircuit_disjoint N (fun _ => .off) _ (by simp [bgkLayeredCircuit]))
  · unfold IsDisjointLayer bgkCoherentLayer4
    rw [List.pairwise_map]
    refine (List.nodup_finRange N).imp fun {s₁ s₂} hne i j heq => ?_
    have hv : (bgkCoherentLayer4Wires N s₁ i).val = (bgkCoherentLayer4Wires N s₂ j).val :=
      congrArg Fin.val heq
    have h₁ := bgkCoherentLayer4Wires_lt_three N s₁ i
    have h₂ := bgkCoherentLayer4Wires_lt_three N s₂ j
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · have ha := h₁.1 hi
      have hb := h₂.1 hj
      rw [hv] at ha
      exact hne (Fin.ext (by omega))
    · have ha := h₁.1 hi
      have hb := h₂.2 (by omega)
      omega
    · have ha := h₁.2 (by omega)
      have hb := h₂.1 hj
      omega
    · have ha := h₁.2 (by omega)
      have hb := h₂.2 (by omega)
      rw [hv] at ha
      exact hne (Fin.ext (by omega))
  · exact isDisjointLayer_coherentOddLayer N 0
  · exact isDisjointLayer_coherentOddLayer N 1

/-! #### Exact simulation of `bgkCircuit N τ` by `bgkCoherentCircuit N` -/

/-- A circuit `C` on the coherent register **simulates** `c` on classical input `xIn` when it
preserves the input register `bgkInEmb N` at `xIn` and applies `Circuit.matrix c` on the work
register `bgkWorkEmb N`. -/
private def SimulatesOn (N : ℕ) (xIn : Fin (3 * N) → Bool)
    (C : Circuit (3 * N + bgkQubits N)) (c : Circuit (bgkQubits N)) : Prop :=
  ∀ y x : Fin (3 * N + bgkQubits N) → Bool, x ∘ bgkInEmb N = xIn →
    (Circuit.matrix C : Matrix _ _ ℂ) y x =
      if y ∘ bgkInEmb N = xIn then
        (Circuit.matrix c : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N) (x ∘ bgkWorkEmb N)
      else 0

private theorem agreeOff_workEmb_iff (N : ℕ) (y x : Fin (3 * N + bgkQubits N) → Bool) :
    AgreeOff (bgkWorkEmb N) y x ↔ y ∘ bgkInEmb N = x ∘ bgkInEmb N := by
  constructor
  · intro h
    funext i
    refine h (bgkInEmb N i) fun q hq => ?_
    have hv := congrArg Fin.val hq
    simp only [bgkInEmb, bgkWorkEmb, blockEmb_apply_val] at hv
    have := i.isLt; omega
  · intro h j hj
    have hjlt : j.val < 3 * N := by
      by_contra hge
      exact hj ⟨j.val - 3 * N, by have := j.isLt; omega⟩
        (Fin.ext (by simp only [bgkWorkEmb, blockEmb_apply_val]; omega))
    have hjeq : j = bgkInEmb N ⟨j.val, hjlt⟩ := Fin.ext (by simp [bgkInEmb])
    rw [hjeq]
    exact congrFun h ⟨j.val, hjlt⟩

private theorem simulatesOn_nil (N : ℕ) (xIn : Fin (3 * N) → Bool) :
    SimulatesOn N xIn [] [] := by
  intro y x hx
  simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; simp [hx]
  · rw [ite_eq_right hyx]
    split_ifs with hyin hyw
    · exfalso; apply hyx
      have hagree : AgreeOff (bgkWorkEmb N) y x :=
        (agreeOff_workEmb_iff N y x).2 (hyin.trans hx.symm)
      exact (glue_comp_of_agreeOff hagree).symm.trans
        (hyw ▸ glue_comp_of_agreeOff (.refl (bgkWorkEmb N) x))
    · rfl
    · rfl

private theorem simulatesOn_append {N : ℕ} {xIn : Fin (3 * N) → Bool}
    {C₁ C₂ : Circuit (3 * N + bgkQubits N)} {c₁ c₂ : Circuit (bgkQubits N)}
    (h₁ : SimulatesOn N xIn C₁ c₁) (h₂ : SimulatesOn N xIn C₂ c₂) :
    SimulatesOn N xIn (C₁ ++ C₂) (c₁ ++ c₂) := by
  intro y x hx
  simp only [Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
  have hterm : ∀ z : Fin (3 * N + bgkQubits N) → Bool,
      (Circuit.matrix C₂ : Matrix _ _ ℂ) y z * (Circuit.matrix C₁ : Matrix _ _ ℂ) z x =
      if y ∘ bgkInEmb N = xIn then
        if AgreeOff (bgkWorkEmb N) z x then
          (Circuit.matrix c₂ : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N) (z ∘ bgkWorkEmb N) *
            (Circuit.matrix c₁ : Matrix _ _ ℂ) (z ∘ bgkWorkEmb N) (x ∘ bgkWorkEmb N)
        else 0
      else 0 := by
    intro z
    rw [h₁ z x hx]
    by_cases hzin : z ∘ bgkInEmb N = xIn
    · have hag : AgreeOff (bgkWorkEmb N) z x := (agreeOff_workEmb_iff N z x).2 (hzin.trans hx.symm)
      rw [ite_eq_left hzin, h₂ y z hzin, ite_eq_left hag]
      split_ifs <;> simp
    · have hnag : ¬ AgreeOff (bgkWorkEmb N) z x := fun h =>
        hzin (((agreeOff_workEmb_iff N z x).1 h).trans hx)
      rw [ite_eq_right hzin, mul_zero, ite_eq_right hnag]
      split_ifs <;> rfl
  simp_rw [hterm]
  split_ifs with hyin
  · exact sum_agreeOff_comp (bgkWorkEmb N) x fun w =>
      (Circuit.matrix c₂ : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N) w *
        (Circuit.matrix c₁ : Matrix _ _ ℂ) w (x ∘ bgkWorkEmb N)
  · simp

private theorem simulatesOn_of_mapWires (N : ℕ) (xIn : Fin (3 * N) → Bool)
    (c : Circuit (bgkQubits N)) :
    SimulatesOn N xIn (Circuit.mapWires (bgkWorkEmb N) c) c := by
  intro y x hx
  rw [Circuit.matrix_mapWires]
  exact if_congr ((agreeOff_workEmb_iff N y x).trans (by rw [hx])) rfl rfl

private theorem simulatesOn_congr_right {N : ℕ} {xIn : Fin (3 * N) → Bool}
    {C : Circuit (3 * N + bgkQubits N)} {c₁ c₂ : Circuit (bgkQubits N)}
    (h : SimulatesOn N xIn C c₁) (heq : Circuit.matrix c₁ = Circuit.matrix c₂) :
    SimulatesOn N xIn C c₂ := by
  intro y x hx
  have hmat :
      (Circuit.matrix c₁ : Matrix (Fin (bgkQubits N) → Bool) (Fin (bgkQubits N) → Bool) ℂ) =
      (Circuit.matrix c₂ : Matrix (Fin (bgkQubits N) → Bool) (Fin (bgkQubits N) → Bool) ℂ) :=
    congrArg Subtype.val heq
  rw [h y x hx, hmat]

private theorem simulatesOn_list_flatMap {α : Type*} (N : ℕ) (xIn : Fin (3 * N) → Bool)
    (L : List α) (F : α → Circuit (3 * N + bgkQubits N)) (f : α → Circuit (bgkQubits N))
    (h : ∀ a ∈ L, SimulatesOn N xIn (F a) (f a)) :
    SimulatesOn N xIn (L.flatMap F) (L.flatMap f) := by
  induction L with
  | nil => exact simulatesOn_nil N xIn
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact simulatesOn_append (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem bgkEncodeTags_site_bit (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) (k : Fin 3) :
    bgkEncodeTags N τ ⟨3 * s.val + k.val, by have := s.isLt; have := k.isLt; omega⟩ =
      bgkTagEquiv (τ s) k := by
  simp only [bgkEncodeTags]
  have hd : (⟨(3 * s.val + k.val) / 3, by have := s.isLt; have := k.isLt; omega⟩ : Fin N) = s :=
    Fin.ext (by dsimp; have := k.isLt; omega)
  have hm : (⟨(3 * s.val + k.val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = k :=
    Fin.ext (by dsimp; have := k.isLt; omega)
  rw [hd, hm]

private theorem eq_of_agree_in_and_work {N : ℕ} {xIn : Fin (3 * N) → Bool}
    {y x : Fin (3 * N + bgkQubits N) → Bool}
    (hx : x ∘ bgkInEmb N = xIn) (hyin : y ∘ bgkInEmb N = xIn)
    (j : Fin (3 * N + bgkQubits N))
    (hwork : ∀ q, j = bgkWorkEmb N q → (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q) :
    y j = x j := by
  by_cases hjlt : j.val < 3 * N
  · have hjeq : j = bgkInEmb N ⟨j.val, hjlt⟩ := Fin.ext (by simp [bgkInEmb])
    rw [hjeq]
    exact (congrFun hyin ⟨j.val, hjlt⟩).trans (congrFun hx ⟨j.val, hjlt⟩).symm
  · let q : Fin (bgkQubits N) := ⟨j.val - 3 * N, by have := j.isLt; omega⟩
    have hjeq : j = bgkWorkEmb N q :=
      Fin.ext (by simp only [bgkWorkEmb, blockEmb_apply_val, q]; omega)
    simpa [hjeq] using hwork q hjeq

private theorem simulatesOn_coherentLayer4_gate (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) :
    SimulatesOn N (bgkEncodeTags N τ) [bgkCoherentLayer4Gate N s]
      [⟨2, bgkEvenSiteGate (τ s), wire2 (bgkTrackQubit N 0 (bgkSitePos N s))
        (bgkTrackQubit N 1 (bgkSitePos N s)) (bgkTrackQubit_ne_track N (bgkSitePos N s))⟩] := by
  intro y x hx
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
    bgkCoherentLayer4Gate]
  have hctrl_x : (fun i : Fin 3 => (x ∘ bgkCoherentLayer4Wires N s) ⟨i.val, by omega⟩) =
      bgkTagEquiv (τ s) := by
    funext k
    have hx' := congrFun hx ⟨3 * s.val + k.val, by have := s.isLt; have := k.isLt; omega⟩
    have hbit := bgkEncodeTags_site_bit N τ s k
    fin_cases k
    · simpa [bgkCoherentLayer4Wires_0, Function.comp_apply, Nat.add_zero] using hx'.trans hbit
    · simpa [bgkCoherentLayer4Wires_1, Function.comp_apply] using hx'.trans hbit
    · simpa [bgkCoherentLayer4Wires_2, Function.comp_apply] using hx'.trans hbit
  let wEmb : Fin 2 ↪ Fin (bgkQubits N) :=
    wire2 (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
      (bgkTrackQubit_ne_track N (bgkSitePos N s))
  have hout_iff :
      ((∀ j, (¬ ∃ i, bgkCoherentLayer4Wires N s i = j) → y j = x j) ∧
        (fun i : Fin 3 => (y ∘ bgkCoherentLayer4Wires N s) ⟨i.val, by omega⟩) =
        (fun i : Fin 3 => (x ∘ bgkCoherentLayer4Wires N s) ⟨i.val, by omega⟩)) ↔
      (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧
        ∀ q, (¬ ∃ i : Fin 2, wEmb i = q) → (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q) := by
    constructor
    · rintro ⟨hout, hceq⟩
      refine ⟨?_, ?_⟩
      · funext idx
        rw [← congrFun hx idx]
        by_cases hmem : ∃ i, bgkCoherentLayer4Wires N s i = bgkInEmb N idx
        · obtain ⟨i, hi⟩ := hmem
          have hi3 : i.val < 3 := by
            by_contra hge
            have h3 := (bgkCoherentLayer4Wires_lt_three N s i).2 (by omega)
            have hv : (bgkCoherentLayer4Wires N s i).val = idx.val :=
              (congrArg Fin.val hi).trans (bgkInEmb_val N idx)
            have := idx.isLt; omega
          have := congrFun hceq ⟨i.val, hi3⟩
          simpa [Function.comp, hi] using this
        · exact hout (bgkInEmb N idx) hmem
      · intro q hq
        refine hout (bgkWorkEmb N q) fun ⟨i, hi⟩ => hq ?_
        have hge : 3 ≤ i.val := by
          by_contra hlt
          have h3 := (bgkCoherentLayer4Wires_lt_three N s i).1 (by omega)
          have hv : (bgkCoherentLayer4Wires N s i).val = q.val + 3 * N :=
            (congrArg Fin.val hi).trans (bgkWorkEmb_val N q)
          omega
        match i, hge with
        | ⟨3, _⟩, _ => exact ⟨0, (bgkWorkEmb N).injective hi⟩
        | ⟨4, _⟩, _ => exact ⟨1, (bgkWorkEmb N).injective hi⟩
    · rintro ⟨hyin, hwork⟩
      refine ⟨?_, ?_⟩
      · intro j hj
        refine eq_of_agree_in_and_work hx hyin j fun q hjeq => hwork q fun ⟨i, hi⟩ => hj ?_
        fin_cases i
        · exact ⟨3, (congrArg (bgkWorkEmb N) hi).trans hjeq.symm⟩
        · exact ⟨4, (congrArg (bgkWorkEmb N) hi).trans hjeq.symm⟩
      · funext k
        have hy' := congrFun hyin ⟨3 * s.val + k.val, by have := s.isLt; have := k.isLt; omega⟩
        have hx' := congrFun hx ⟨3 * s.val + k.val, by have := s.isLt; have := k.isLt; omega⟩
        fin_cases k
        · simpa [bgkCoherentLayer4Wires_0, Function.comp_apply, Nat.add_zero] using
            hy'.trans hx'.symm
        · simpa [bgkCoherentLayer4Wires_1, Function.comp_apply] using hy'.trans hx'.symm
        · simpa [bgkCoherentLayer4Wires_2, Function.comp_apply] using hy'.trans hx'.symm
  have hval_eq :
      (bgkEvenSiteGate
          (bgkTagEquiv.symm (fun i : Fin 3 => (x ∘ bgkCoherentLayer4Wires N s) ⟨i.val, by omega⟩)) :
          Matrix _ _ ℂ)
        (fun j : Fin 2 => (y ∘ bgkCoherentLayer4Wires N s) ⟨3 + j.val, by omega⟩)
        (fun j : Fin 2 => (x ∘ bgkCoherentLayer4Wires N s) ⟨3 + j.val, by omega⟩) =
      (bgkEvenSiteGate (τ s) : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N ∘ wEmb)
        (x ∘ bgkWorkEmb N ∘ wEmb) := by
    rw [hctrl_x, bgkTagEquiv.symm_apply_apply]
    exact congrArg₂ (bgkEvenSiteGate (τ s) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (funext fun j => by fin_cases j <;> rfl)
      (funext fun j => by fin_cases j <;> rfl)
  change (if ∀ j, (¬ ∃ i, bgkCoherentLayer4Wires N s i = j) → y j = x j then
      if (fun i : Fin 3 => (y ∘ bgkCoherentLayer4Wires N s) ⟨i.val, by omega⟩) =
          (fun i : Fin 3 => (x ∘ bgkCoherentLayer4Wires N s) ⟨i.val, by omega⟩) then
        (bgkEvenSiteGate
            (bgkTagEquiv.symm (fun i : Fin 3 => (x ∘ bgkCoherentLayer4Wires N s) ⟨i.val,
                by omega⟩)) :
            Matrix _ _ ℂ)
          (fun j : Fin 2 => (y ∘ bgkCoherentLayer4Wires N s) ⟨3 + j.val, by omega⟩)
          (fun j : Fin 2 => (x ∘ bgkCoherentLayer4Wires N s) ⟨3 + j.val, by omega⟩)
      else 0
    else 0) =
    if y ∘ bgkInEmb N = bgkEncodeTags N τ then
      if ∀ q, (¬ ∃ i : Fin 2, wEmb i = q) → (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q then
        (bgkEvenSiteGate (τ s) : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N ∘ wEmb)
          (x ∘ bgkWorkEmb N ∘ wEmb)
      else 0
    else 0
  rw [← ite_and, ← ite_and, if_congr hout_iff hval_eq rfl]

private theorem simulatesOn_coherentOdd_gate (N : ℕ) (τ : Fin N → BGKSiteTag) (t : Fin 2)
    (s : Fin (N - 1)) :
    SimulatesOn N (bgkEncodeTags N τ) [bgkCoherentOddGate N t s]
      (if bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 then
        [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩]
      else []) := by
  let ctrlQ : Fin (3 * N + bgkQubits N) := bgkInEmb N ⟨3 * s.val, by omega⟩
  let tgtQ : Fin (bgkQubits N) := bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩
  have hwne : ctrlQ ≠ bgkWorkEmb N tgtQ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [ctrlQ, bgkInEmb, bgkWorkEmb, blockEmb_apply_val] at hv
    have hs := s.isLt
    omega
  intro y x hx
  have hctrl_bit : x ctrlQ = bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 := by
    have hx' := congrFun hx ⟨3 * s.val, by omega⟩
    have hbit := bgkEncodeTags_site_bit N τ ⟨s.val, by omega⟩ 0
    simpa [ctrlQ, Function.comp, Nat.add_zero] using hx'.trans hbit
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
    bgkCoherentOddGate, Gate.controlled_apply, Function.comp_apply, wire2_zero, wire2_one]
  change (if ∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ) hwne i = j) → y j = x j then
      if y ctrlQ = x ctrlQ then
        if x ctrlQ = true then
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (bgkWorkEmb N tgtQ))
            (fun _ => x (bgkWorkEmb N tgtQ))
        else if y (bgkWorkEmb N tgtQ) = x (bgkWorkEmb N tgtQ) then 1 else 0
      else 0
    else 0) = _
  rw [hctrl_bit]
  have hout_in :
      (∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ) hwne i = j) → y j = x j) →
      y ctrlQ = bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 → y ∘ bgkInEmb N = bgkEncodeTags N τ := by
    intro hout hyc
    funext idx
    by_cases heq : bgkInEmb N idx = ctrlQ
    · have hidx : idx = ⟨3 * s.val, by omega⟩ := (bgkInEmb N).injective heq
      have hbit' := bgkEncodeTags_site_bit N τ ⟨s.val, by omega⟩ 0
      rw [Function.comp_apply, heq, hyc, hidx]
      simpa [Nat.add_zero] using hbit'.symm
    · rw [← congrFun hx idx]
      refine hout (bgkInEmb N idx) fun ⟨i, hi⟩ => ?_
      fin_cases i
      · exact heq hi.symm
      · have hv := congrArg Fin.val hi
        dsimp at hv
        rw [bgkWorkEmb_val, bgkInEmb_val] at hv
        omega
  have hout_work :
      (∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ) hwne i = j) → y j = x j) →
      ∀ q, q ≠ tgtQ → (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q := fun hout q hne => by
    refine hout (bgkWorkEmb N q) fun ⟨i, hi⟩ => ?_
    fin_cases i
    · have hv := congrArg Fin.val hi
      dsimp [ctrlQ] at hv
      rw [bgkInEmb_val, bgkWorkEmb_val] at hv
      omega
    · exact hne ((bgkWorkEmb N).injective hi).symm
  have hyc_of_in :
      y ∘ bgkInEmb N = bgkEncodeTags N τ → y ctrlQ = bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 := by
    intro hyin
    have hy' := congrFun hyin ⟨3 * s.val, by omega⟩
    have hbit' := bgkEncodeTags_site_bit N τ ⟨s.val, by omega⟩ 0
    simpa [ctrlQ, Function.comp, Nat.add_zero] using hy'.trans hbit'
  cases hbit : bgkTagEquiv (τ ⟨s.val, by omega⟩) 0
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.matrix_nil, OneMemClass.coe_one,
      Matrix.one_apply]
    have hiff : ((∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ) hwne i = j) →
          y j = x j) ∧ y ctrlQ = false ∧ y (bgkWorkEmb N tgtQ) = x (bgkWorkEmb N tgtQ)) ↔
        (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧ y ∘ bgkWorkEmb N = x ∘ bgkWorkEmb N) := by
      constructor
      · rintro ⟨hout, hyc, hyt⟩
        refine ⟨hout_in hout (hyc.trans hbit.symm), funext fun q => ?_⟩
        by_cases heq : q = tgtQ
        · subst heq
          exact hyt
        · exact hout_work hout q heq
      · rintro ⟨hyin, hyw⟩
        refine ⟨fun j _ => eq_of_agree_in_and_work hx hyin j fun q _ => congrFun hyw q,
          (hyc_of_in hyin).trans hbit, congrFun hyw tgtQ⟩
    rw [← ite_and, ← ite_and, ← ite_and, if_congr (by simpa [and_assoc] using hiff) rfl rfl]
  · simp only [↓reduceIte, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix_apply]
    have hiff : ((∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ) hwne i = j) →
          y j = x j) ∧ y ctrlQ = true) ↔
        (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧
          ∀ q, (¬ ∃ i : Fin 1, wire1 tgtQ i = q) →
            (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q) := by
      constructor
      · rintro ⟨hout, hyc⟩
        exact ⟨hout_in hout (hyc.trans hbit.symm), fun q hq =>
          hout_work hout q fun heq => hq ⟨0, heq.symm⟩⟩
      · rintro ⟨hyin, hyw⟩
        refine ⟨fun j hj => eq_of_agree_in_and_work hx hyin j fun q hjeq =>
          hyw q fun ⟨_, hi⟩ => hj ⟨1, (congrArg (bgkWorkEmb N) hi).trans hjeq.symm⟩,
          (hyc_of_in hyin).trans hbit⟩
    rw [← ite_and, ← ite_and]
    exact if_congr hiff rfl rfl

/-- Applying `hadamardLeftGate * hadamardRightGate` on two distinct wires `(q₀, q₁)` has the same
unitary matrix as applying single-qubit Hadamard gates on `q₀` and `q₁`. -/
private theorem wire2_hadamardProd_matrix_eq {m : ℕ} (q₀ q₁ : Fin m) (hne : q₀ ≠ q₁) :
    Circuit.matrix [⟨2, hadamardLeftGate * hadamardRightGate, wire2 q₀ q₁ hne⟩] =
      Circuit.matrix [⟨1, Gate.hadamard, wire1 q₀⟩, ⟨1, Gate.hadamard, wire1 q₁⟩] := by
  apply Subtype.ext
  ext y x
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul,
    placed_wire2_matrix_apply, hadamardLeft_mul_hadamardRight]
  rw [Matrix.mul_apply]
  simp only [placed_wire1_matrix_apply]
  have hH (a b : Bool) :
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
      ((1 / √2 : ℝ) : ℂ) * (signVal (a && b) : ℂ) := by
    rw [Gate.hadamard_apply]
    cases a <;> cases b <;> simp [signVal, one_div]
  let z₀ : Fin m → Bool := Function.update x q₀ (y q₀)
  rw [Finset.sum_eq_single z₀]
  · have hiff : (∀ j, j ≠ q₀ → j ≠ q₁ → y j = x j) ↔
        ((∀ j, j ≠ q₁ → y j = z₀ j) ∧ (∀ j, j ≠ q₀ → z₀ j = x j)) :=
      ⟨fun h => ⟨fun j hj1 => by
          by_cases hj0 : j = q₀
          · subst hj0
            simp [z₀]
          · simp [z₀, Function.update_of_ne hj0, h j hj0 hj1],
        fun j hj0 => by simp [z₀, Function.update_of_ne hj0]⟩,
      fun ⟨h1, h0⟩ j hj0 hj1 => (h1 j hj1).trans (h0 j hj0)⟩
    have hval : ((1 / 2 : ℂ) * (signVal ((y q₀ && x q₀) ^^ (y q₁ && x q₁)) : ℂ)) =
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q₁) (fun _ => z₀ q₁) *
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z₀ q₀)
          (fun _ => x q₀) := by
      simp only [z₀, Function.update_self, Function.update_of_ne hne.symm, hH]
      rw [mul_mul_mul_comm, inv_sqrt_two_mul_self, ← ofReal_signVal_xor, Bool.xor_comm]
    rw [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and, if_congr hiff hval rfl]
  · intro z _ hne_z
    split_ifs with h1 h0
    · exfalso
      exact hne_z <| funext fun j => by
        by_cases hj0 : j = q₀
        · rw [hj0]
          simpa [z₀] using (h1 q₀ hne).symm
        · simpa [z₀, Function.update_of_ne hj0] using h0 j hj0
    all_goals simp
  · intro h
    exact absurd (mem_univ _) h

/-- Matrix equality between `⟨2, bgkEvenSiteGate tag, wire2 q₀ q₁ hne⟩` and the even-position
gates of `bgkSiteLayer4`. -/
private theorem wire2_evenSiteGate_matrix_eq {m : ℕ} (q₀ q₁ : Fin m) (hne : q₀ ≠ q₁)
    (tag : BGKSiteTag) :
    Circuit.matrix [⟨2, bgkEvenSiteGate tag, wire2 q₀ q₁ hne⟩] =
      match tag with
      | .off => Circuit.matrix []
      | .path => Circuit.matrix [⟨1, Gate.hadamard, wire1 q₀⟩, ⟨1, Gate.hadamard, wire1 q₁⟩]
      | .alice r => Circuit.matrix [⟨2, rowGate r, wire2 q₀ q₁ hne⟩]
      | .bob c => Circuit.matrix [⟨2, colGate c, wire2 q₀ q₁ hne⟩] := by
  cases tag with
  | off =>
    apply Subtype.ext
    ext y x
    simp only [bgkEvenSiteGate, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      placed_wire2_matrix_apply, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx
      simp
    · rw [ite_eq_right hyx]
      split_ifs with hout h2
      · exfalso
        exact hyx <| funext fun j => by
          by_cases h0 : j = q₀
          · subst h0
            exact congrFun h2 0
          · by_cases h1 : j = q₁
            · subst h1
              exact congrFun h2 1
            · exact hout j h0 h1
      all_goals rfl
  | path => exact wire2_hadamardProd_matrix_eq q₀ q₁ hne
  | alice r => rfl
  | bob c => rfl

/-- Per-site even/odd subcircuits of Layer 4: `bgkSiteEven` applies `bgkEvenSiteGate (τ s)` on
site `s`'s even pair, and `bgkSiteOdd t` applies the optional odd-position Hadamard on track `t`.
-/
private noncomputable def bgkSiteEven (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) :
    Circuit (bgkQubits N) :=
  [⟨2, bgkEvenSiteGate (τ s), wire2 (bgkTrackQubit N 0 (bgkSitePos N s))
    (bgkTrackQubit N 1 (bgkSitePos N s)) (bgkTrackQubit_ne_track N (bgkSitePos N s))⟩]

private noncomputable def bgkSiteOdd (N : ℕ) (τ : Fin N → BGKSiteTag) (t : Fin 2) (s : Fin N) :
    Circuit (bgkQubits N) :=
  if hs : s.val + 1 < N then
    if bgkTagEquiv (τ s) 0 then
      [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩]
    else []
  else []

/-- Per-site matrix factorization of `bgkSiteLayer4` into even site gate followed by track-0 and
track-1 odd Hadamards. -/
private theorem bgkSiteLayer4_matrix_eq (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) :
    Circuit.matrix (bgkSiteLayer4 N τ s) =
      Circuit.matrix (bgkSiteOdd N τ 1 s) * Circuit.matrix (bgkSiteOdd N τ 0 s) *
        Circuit.matrix (bgkSiteEven N τ s) := by
  have hev := wire2_evenSiteGate_matrix_eq
    (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
    (bgkTrackQubit_ne_track N (bgkSitePos N s)) (τ s)
  dsimp only [bgkSiteLayer4, bgkSiteOdd, bgkSiteEven]
  cases hts : τ s with
  | off =>
    have hb : bgkTagEquiv .off 0 = false := rfl
    rw [hts] at hev
    rw [hev]
    simp [hb]
  | path =>
    have hb : bgkTagEquiv .path 0 = true := rfl
    rw [hts] at hev
    rw [hev]
    by_cases hs : s.val + 1 < N
    · simp [hs, hb, mul_assoc]
    · simp [hs]
  | alice r =>
    have hb : bgkTagEquiv (.alice r) 0 = true := by fin_cases r <;> rfl
    rw [hts] at hev
    rw [hev]
    by_cases hs : s.val + 1 < N
    · simp [hs, hb, mul_assoc]
    · simp [hs]
  | bob c =>
    have hb : bgkTagEquiv (.bob c) 0 = false := by fin_cases c <;> rfl
    rw [hts] at hev
    rw [hev]
    simp [hb]

/-- Even-position site gates commute with odd-position Hadamards (disjoint wire parity). -/
private theorem bgkLayer4_even_odd_comm (N : ℕ) (τ : Fin N → BGKSiteTag)
    (L₁ L₂ : List (Fin N)) (t : Fin 2) :
    Circuit.matrix (L₁.flatMap (bgkSiteEven N τ)) *
        Circuit.matrix (L₂.flatMap (bgkSiteOdd N τ t)) =
      Circuit.matrix (L₂.flatMap (bgkSiteOdd N τ t)) *
        Circuit.matrix (L₁.flatMap (bgkSiteEven N τ)) := by
  refine Circuit.matrix_comm_of_disjoint fun g₁ hg₁ g₂ hg₂ i j heq => ?_
  simp only [List.mem_flatMap, bgkSiteEven, bgkSiteOdd, List.mem_cons, List.not_mem_nil,
    or_false] at hg₁ hg₂
  obtain ⟨s₁, -, rfl⟩ := hg₁
  obtain ⟨s₂, -, hg₂⟩ := hg₂
  split_ifs at hg₂ with hs₂ hbit
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
    subst hg₂
    have hw : ∀ i : Fin 2, ∃ t',
        (⟨2, bgkEvenSiteGate (τ s₁), wire2 (bgkTrackQubit N 0 (bgkSitePos N s₁))
          (bgkTrackQubit N 1 (bgkSitePos N s₁)) (bgkTrackQubit_ne_track N (bgkSitePos N s₁))⟩ :
            PlacedGate (bgkQubits N)).wires i =
        bgkTrackQubit N t' (bgkSitePos N s₁) := fun i => by
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨t', ht'⟩ := hw i
    rw [ht'] at heq
    have hpos := congrArg Fin.val (bgkTrackQubit_inj heq).2
    dsimp only [bgkSitePos] at hpos
    omega
  · cases hg₂
  · cases hg₂

/-- Track-0 and track-1 odd-position Hadamards act on disjoint tracks and therefore commute. -/
private theorem bgkLayer4_odd_tracks_comm (N : ℕ) (τ : Fin N → BGKSiteTag)
    (L₁ L₂ : List (Fin N)) :
    Circuit.matrix (L₁.flatMap (bgkSiteOdd N τ 0)) *
        Circuit.matrix (L₂.flatMap (bgkSiteOdd N τ 1)) =
      Circuit.matrix (L₂.flatMap (bgkSiteOdd N τ 1)) *
        Circuit.matrix (L₁.flatMap (bgkSiteOdd N τ 0)) := by
  refine Circuit.matrix_comm_of_disjoint fun g₁ hg₁ g₂ hg₂ i j heq => ?_
  simp only [List.mem_flatMap, bgkSiteOdd] at hg₁ hg₂
  obtain ⟨s₁, -, hg₁⟩ := hg₁
  obtain ⟨s₂, -, hg₂⟩ := hg₂
  split_ifs at hg₁ hg₂
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
    subst hg₁
    subst hg₂
    exact absurd (bgkTrackQubit_inj heq).1 (by decide)
  all_goals cases hg₁ <;> cases hg₂

/-- Layer 4 of `bgkLayeredCircuit N τ` has the exact same unitary matrix as the three-layer
decomposition (all even site gates, then track-0 odd Hadamards, then track-1 odd Hadamards). -/
private theorem bgkLayer4_matrix_eq_split (N : ℕ) (τ : Fin N → BGKSiteTag) :
    let evenC : Circuit (bgkQubits N) :=
      (List.finRange N).flatMap fun s =>
        [⟨2, bgkEvenSiteGate (τ s), wire2 (bgkTrackQubit N 0 (bgkSitePos N s))
          (bgkTrackQubit N 1 (bgkSitePos N s)) (bgkTrackQubit_ne_track N (bgkSitePos N s))⟩]
    let oddC (t : Fin 2) : Circuit (bgkQubits N) :=
      (List.finRange (N - 1)).flatMap fun s =>
        if bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 then
          [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩]
        else []
    Circuit.matrix (evenC ++ oddC 0 ++ oddC 1) = Circuit.matrix (bgkLayer4 N τ) := by
  intro evenC oddC
  have hflat : ∀ L : List (Fin N),
      Circuit.matrix (L.flatMap (bgkSiteLayer4 N τ)) =
      Circuit.matrix (L.flatMap (bgkSiteOdd N τ 1)) *
        Circuit.matrix (L.flatMap (bgkSiteOdd N τ 0)) *
        Circuit.matrix (L.flatMap (bgkSiteEven N τ)) := by
    intro L
    induction L with
    | nil => simp
    | cons s L ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append,
        ih, bgkSiteLayer4_matrix_eq N τ s]
      have hc1 : Circuit.matrix (L.flatMap (bgkSiteEven N τ)) *
            Circuit.matrix (bgkSiteOdd N τ 1 s) =
          Circuit.matrix (bgkSiteOdd N τ 1 s) *
            Circuit.matrix (L.flatMap (bgkSiteEven N τ)) := by
        simpa using bgkLayer4_even_odd_comm N τ L [s] 1
      have hc0 : Circuit.matrix (L.flatMap (bgkSiteEven N τ)) *
            Circuit.matrix (bgkSiteOdd N τ 0 s) =
          Circuit.matrix (bgkSiteOdd N τ 0 s) *
            Circuit.matrix (L.flatMap (bgkSiteEven N τ)) := by
        simpa using bgkLayer4_even_odd_comm N τ L [s] 0
      have hc01 : Circuit.matrix (L.flatMap (bgkSiteOdd N τ 0)) *
            Circuit.matrix (bgkSiteOdd N τ 1 s) =
          Circuit.matrix (bgkSiteOdd N τ 1 s) *
            Circuit.matrix (L.flatMap (bgkSiteOdd N τ 0)) := by
        simpa using bgkLayer4_odd_tracks_comm N τ L [s]
      calc Circuit.matrix (L.flatMap (bgkSiteOdd N τ 1)) *
              Circuit.matrix (L.flatMap (bgkSiteOdd N τ 0)) *
              Circuit.matrix (L.flatMap (bgkSiteEven N τ)) *
              (Circuit.matrix (bgkSiteOdd N τ 1 s) * Circuit.matrix (bgkSiteOdd N τ 0 s) *
                Circuit.matrix (bgkSiteEven N τ s))
          = Circuit.matrix (L.flatMap (bgkSiteOdd N τ 1)) *
              Circuit.matrix (L.flatMap (bgkSiteOdd N τ 0)) *
              (Circuit.matrix (L.flatMap (bgkSiteEven N τ)) * Circuit.matrix (bgkSiteOdd N τ 1 s)) *
              Circuit.matrix (bgkSiteOdd N τ 0 s) * Circuit.matrix (bgkSiteEven N τ s) := by
            simp [mul_assoc]
        _ = Circuit.matrix (L.flatMap (bgkSiteOdd N τ 1)) *
              (Circuit.matrix (L.flatMap (bgkSiteOdd N τ 0)) *
                Circuit.matrix (bgkSiteOdd N τ 1 s)) *
              (Circuit.matrix (L.flatMap (bgkSiteEven N τ)) *
                Circuit.matrix (bgkSiteOdd N τ 0 s)) *
              Circuit.matrix (bgkSiteEven N τ s) := by
            rw [hc1]
            simp [mul_assoc]
        _ = Circuit.matrix (L.flatMap (bgkSiteOdd N τ 1)) * Circuit.matrix (bgkSiteOdd N τ 1 s) *
              (Circuit.matrix (L.flatMap (bgkSiteOdd N τ 0)) *
                Circuit.matrix (bgkSiteOdd N τ 0 s)) *
              (Circuit.matrix (L.flatMap (bgkSiteEven N τ)) *
                Circuit.matrix (bgkSiteEven N τ s)) := by
            rw [hc01, hc0]
            simp [mul_assoc]
  have hodd_eq : ∀ t : Fin 2, (List.finRange N).flatMap (bgkSiteOdd N τ t) = oddC t := fun t => by
    cases N with
    | zero => simp [oddC]
    | succ k =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      have hlast : bgkSiteOdd (k + 1) τ t (Fin.last k) = [] := by simp [bgkSiteOdd, Fin.last]
      rw [hlast, List.append_nil]
      dsimp only [oddC]
      change (List.finRange k).flatMap (fun s => bgkSiteOdd (k + 1) τ t s.castSucc) =
        (List.finRange k).flatMap fun s =>
          if bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 then
            [⟨1, Gate.hadamard, wire1 (bgkTrackQubit (k + 1) t ⟨2 * s.val + 1, by omega⟩)⟩]
          else []
      congr 1
      funext s
      have hs : (s.castSucc : Fin (k + 1)) = ⟨s.val, by omega⟩ := rfl
      simp [bgkSiteOdd, hs, s.isLt]
  rw [Circuit.matrix_append, Circuit.matrix_append, bgkLayer4, hflat (List.finRange N),
    hodd_eq 0, hodd_eq 1, mul_assoc]
  rfl

/-- **Exact probability-`1` quantum success of the single input-independent coherent `QNC⁰`
circuit**: following [BravyiGossetKonigTomamichel2020] (see `## Relation to the source`),
running the fixed depth-6 circuit `bgkCoherentCircuit N` on the basis state with
`bgkEncodeTags N (bgkInputTag N i₁ i₂ r c)` on the input register `bgkInEmb N` and `|0…0⟩` on the
work register `bgkWorkEmb N` produces an accepted work-register outcome
`bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N) = true` with exact probability `1`. -/
theorem bgkCoherentCircuit_measure_accepts_eq_one (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) :
    (Circuit.measure (bgkCoherentCircuit N)
        (glue (bgkInEmb N) (bgkEncodeTags N (bgkInputTag N i₁ i₂ r c))
          (fun _ => false))).toOuterMeasure
      {y | bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N) = true} = 1 := by
  let τ := bgkInputTag N i₁ i₂ r c
  let x₀ := glue (bgkInEmb N) (bgkEncodeTags N τ) (fun _ => false)
  have hmap_flat : ∀ (k : ℕ) (L : List (Fin k))
      (f : Fin k → PlacedGate (3 * N + bgkQubits N)),
      L.map f = L.flatMap fun a => [f a] := fun _ L f => by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hsim123 : SimulatesOn N (bgkEncodeTags N τ)
      (Circuit.mapWires (bgkWorkEmb N) (bgkLayer1 N) ++
       Circuit.mapWires (bgkWorkEmb N) (bgkLayer2 N) ++
       Circuit.mapWires (bgkWorkEmb N) (bgkLayer3 N))
      (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N) :=
    simulatesOn_append
      (simulatesOn_append (simulatesOn_of_mapWires N _ _) (simulatesOn_of_mapWires N _ _))
      (simulatesOn_of_mapWires N _ _)
  have hsim4 : SimulatesOn N (bgkEncodeTags N τ) (bgkCoherentLayer4 N)
      ((List.finRange N).flatMap fun s =>
        [⟨2, bgkEvenSiteGate (τ s), wire2 (bgkTrackQubit N 0 (bgkSitePos N s))
          (bgkTrackQubit N 1 (bgkSitePos N s)) (bgkTrackQubit_ne_track N (bgkSitePos N s))⟩]) := by
    rw [bgkCoherentLayer4, hmap_flat]
    exact simulatesOn_list_flatMap N (bgkEncodeTags N τ) (List.finRange N) _ _
      fun s _ => simulatesOn_coherentLayer4_gate N τ s
  have hsimOdd : ∀ t : Fin 2, SimulatesOn N (bgkEncodeTags N τ) (bgkCoherentOddLayer N t)
      ((List.finRange (N - 1)).flatMap fun s =>
        if bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0 then
          [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by have := s.isLt; omega⟩)⟩]
        else []) := by
    intro t
    rw [bgkCoherentOddLayer, hmap_flat]
    exact simulatesOn_list_flatMap N (bgkEncodeTags N τ) (List.finRange (N - 1)) _ _
      fun s _ => simulatesOn_coherentOdd_gate N τ t s
  have hsim456 : SimulatesOn N (bgkEncodeTags N τ)
      (bgkCoherentLayer4 N ++ bgkCoherentOddLayer N 0 ++ bgkCoherentOddLayer N 1)
      (bgkLayer4 N τ) :=
    simulatesOn_congr_right
      (simulatesOn_append (simulatesOn_append hsim4 (hsimOdd 0)) (hsimOdd 1))
      (bgkLayer4_matrix_eq_split N τ)
  have hsimAll : SimulatesOn N (bgkEncodeTags N τ) (bgkCoherentCircuit N) (bgkCircuit N τ) := by
    have hcoh : bgkCoherentCircuit N =
        (Circuit.mapWires (bgkWorkEmb N) (bgkLayer1 N) ++
         Circuit.mapWires (bgkWorkEmb N) (bgkLayer2 N) ++
         Circuit.mapWires (bgkWorkEmb N) (bgkLayer3 N)) ++
        (bgkCoherentLayer4 N ++ bgkCoherentOddLayer N 0 ++ bgkCoherentOddLayer N 1) := by
      simp [bgkCoherentCircuit, bgkCoherentLayeredCircuit, List.append_assoc]
    have hcls : bgkCircuit N τ =
        (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N) ++ bgkLayer4 N τ := by
      simp [bgkCircuit, bgkLayeredCircuit, List.append_assoc]
    rw [hcoh, hcls]
    exact simulatesOn_append hsim123 hsim456
  have hx0_in : x₀ ∘ bgkInEmb N = bgkEncodeTags N τ := glue_comp (bgkInEmb N) _ _
  have hx0_work : x₀ ∘ bgkWorkEmb N = fun _ => false := by
    funext q
    dsimp only [Function.comp_apply, x₀]
    refine glue_of_not (bgkInEmb N) _ _ fun i hi => ?_
    have hv := congrArg Fin.val hi
    simp only [bgkInEmb, bgkWorkEmb, blockEmb_apply_val] at hv
    have := i.isLt; omega
  let p := Circuit.measure (bgkCoherentCircuit N) x₀
  have hzero : ∀ y, bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N) = false → p y = 0 := by
    intro y hfalse
    have hamp : (Circuit.run (bgkCoherentCircuit N) x₀).ofLp y = 0 := by
      change (Circuit.eval (bgkCoherentCircuit N) (ket x₀)).ofLp y = 0
      rw [Circuit.eval_ket_apply, hsimAll y x₀ hx0_in, hx0_work]
      split_ifs with hyin
      · rw [← Circuit.eval_ket_apply]
        exact bgkCircuit_run_eq_zero_of_not_accepts N hlt r c hfalse
      · rfl
    simp only [p, Circuit.measure_apply, hamp, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  rw [PMF.toOuterMeasure_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  have hsum : (∑ y : Fin (3 * N + bgkQubits N) → Bool,
        ({y | bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N) = true} : Set _).indicator p y) =
      ∑ y : Fin (3 * N + bgkQubits N) → Bool, p y := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N) = true
    · exact Set.indicator_of_mem hy p
    · have hf : bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N) = false := Bool.eq_false_iff.2 hy
      rw [Set.indicator_of_notMem hy p, hzero y hf]
  rw [hsum, ← tsum_fintype (L := SummationFilter.unconditional _)]
  exact p.tsum_coe

/-! ### Canonical `Cslib.Circuits.Circuit` `NC⁰` / `RNC⁰` lower bounds -/

/-- Any canonical `Cslib.Circuits.Circuit` of fan-in at most `r` and depth `c.depth` operating on
the 3-bit-per-site input encoding `bgkEncodeTags N` has light-cone size at most
`max 1 r ^ c.depth`. -/
theorem hasLightCone_circuit_eval {σ : Cslib.Circuits.Signature} {N r : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool)
    (c : Cslib.Circuits.Circuit σ (3 * N) (bgkQubits N))
    (hr : c.FanInAtMost r) :
    HasLightCone (max 1 r ^ c.depth) (fun τ => c.eval I (bgkEncodeTags N τ)) := by
  refine ⟨fun w => (c.outputSupport w).image fun k => ⟨k.val / 3, by have := k.isLt; omega⟩, ?_, ?_⟩
  · intro w
    calc ((c.outputSupport w).image _).card
        ≤ (c.outputSupport w).card := Finset.card_image_le
      _ ≤ max 1 r ^ c.program.wireDepths (c.outputs w) :=
          c.program.card_wireSupport_le_pow hr (c.outputs w)
      _ ≤ max 1 r ^ c.depth :=
          Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 r))
            (c.outputDepths_le_depth w)
  · intro w τ₁ τ₂ hagree
    exact c.program.trace_congr I (bgkEncodeTags N τ₁) (bgkEncodeTags N τ₂) (c.outputs w)
      fun k hk => by
        simp only [bgkEncodeTags]
        rw [hagree ⟨k.val / 3, by have := k.isLt; omega⟩ (Finset.mem_image_of_mem _ hk)]

/-- **Unconditional `NC⁰` lower bound for canonical De Morgan Boolean circuits**: following the 1D
Magic Square classical lower bound of [BravyiGossetKonigTomamichel2020] (see
`## Relation to the source`), any `Cslib.Circuits.Circuit Boolean.signature` of depth `c.depth`
operating on the 3-bit-per-site tag encoding `bgkEncodeTags N` achieves uniform average winning
probability at most `8 / 9 + 4 * (2 ^ c.depth) ^ 2 / (9 * (N - 1))`. -/
theorem bgk_booleanCircuit_avg_win_le {N : ℕ} (hN : 2 ≤ N)
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * N) (bgkQubits N)) :
    bgkAvgWin N (fun τ => c.eval Cslib.Circuits.Boolean.interpretation (bgkEncodeTags N τ)) ≤
      8 / 9 + 4 * ((2 ^ c.depth : ℕ) : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
  have hcone := hasLightCone_circuit_eval Cslib.Circuits.Boolean.interpretation c c.fanInAtMost_two
  simpa using bgk_lightCone_avg_win_le hN hcone

/-- **Explicit logarithmic depth lower bound for exact De Morgan Boolean circuits**: following
[BravyiGossetKonigTomamichel2020] (see `## Relation to the source`), any canonical
`Cslib.Circuits.Circuit Boolean.signature` solving the 1D magic-square relation on every valid
input `(i₁ < i₂, r, c)` must satisfy `N ≤ 4 * 4 ^ c.depth + 1` (i.e., `c.depth = Ω(log N)`). -/
theorem bgk_booleanCircuit_depth_lower_bound {N : ℕ}
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * N) (bgkQubits N))
    (hexact : ∀ (i₁ i₂ : Fin N), i₁ < i₂ → ∀ r c' : Fin 3,
      bgkAccepts N i₁ i₂ r c'
        (c.eval Cslib.Circuits.Boolean.interpretation
          (bgkEncodeTags N (bgkInputTag N i₁ i₂ r c'))) = true) :
    N ≤ 4 * 4 ^ c.depth + 1 := by
  by_contra hlt
  push Not at hlt
  have hcone : HasLightCone (2 ^ c.depth)
      (fun τ => c.eval Cslib.Circuits.Boolean.interpretation (bgkEncodeTags N τ)) := by
    simpa using hasLightCone_circuit_eval Cslib.Circuits.Boolean.interpretation c c.fanInAtMost_two
  have hpow : 4 * (2 ^ c.depth) ^ 2 + 1 < N := by
    have h4 : (2 ^ c.depth) ^ 2 = 4 ^ c.depth := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    omega
  obtain ⟨i₁, i₂, r, c', hlt', hfalse⟩ := bgk_lightCone_not_exact hpow hcone
  exact absurd (hexact i₁ i₂ hlt' r c') (by simp [hfalse])

/-- **Unconditional `RNC⁰` lower bound for randomized canonical De Morgan Boolean circuits**:
following [BravyiGossetKonigTomamichel2020] (see `## Relation to the source`), any
`Cslib.Circuits.Circuit Boolean.signature` of depth `c.depth` with `3 * N` encoded tag inputs and
`m` auxiliary random coin bits drawn from `μ : PMF (Fin m → Bool)` has expected average winning
probability at most `8 / 9 + 4 * (2 ^ c.depth) ^ 2 / (9 * (N - 1))`. -/
theorem bgk_randomizedBooleanCircuit_avg_win_le {N m : ℕ} (hN : 2 ≤ N)
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * N + m) (bgkQubits N))
    (μ : PMF (Fin m → Bool)) :
    ∑ ω : Fin m → Bool, (μ ω).toReal *
      bgkAvgWin N (fun τ =>
        c.eval Cslib.Circuits.Boolean.interpretation (Fin.append (bgkEncodeTags N τ) ω)) ≤
      8 / 9 + 4 * ((2 ^ c.depth : ℕ) : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
  refine bgk_lightCone_mixture_avg_win_le hN μ _ fun ω => ?_
  let cone (w : Fin (bgkQubits N)) : Finset (Fin N) :=
    ((c.outputSupport w).filter fun k => k.val < 3 * N).attach.image fun k =>
      ⟨k.val.val / 3, by have := (mem_filter.1 k.property).2; omega⟩
  refine ⟨cone, fun w => ?_, fun w τ₁ τ₂ hagree => ?_⟩
  · calc (cone w).card
        ≤ ((c.outputSupport w).filter fun k => k.val < 3 * N).attach.card := Finset.card_image_le
      _ = ((c.outputSupport w).filter fun k => k.val < 3 * N).card := Finset.card_attach
      _ ≤ (c.outputSupport w).card := Finset.card_filter_le _ _
      _ ≤ max 1 2 ^ c.program.wireDepths (c.outputs w) :=
          c.program.card_wireSupport_le_pow c.fanInAtMost_two (c.outputs w)
      _ ≤ 2 ^ c.depth :=
          Nat.pow_le_pow_right (by omega) (c.outputDepths_le_depth w)
  · exact c.program.trace_congr Cslib.Circuits.Boolean.interpretation
      (Fin.append (bgkEncodeTags N τ₁) ω) (Fin.append (bgkEncodeTags N τ₂) ω) (c.outputs w)
      fun k hk => by
        by_cases hlt : k.val < 3 * N
        · have hkeq : k = Fin.castAdd m ⟨k.val, hlt⟩ := Fin.ext rfl
          rw [hkeq, Fin.append_left, Fin.append_left]
          simp only [bgkEncodeTags]
          have hmem : (⟨k.val / 3, by omega⟩ : Fin N) ∈ cone w :=
            Finset.mem_image.2 ⟨⟨k, mem_filter.2 ⟨hk, hlt⟩⟩, Finset.mem_attach _ _, rfl⟩
          rw [hagree _ hmem]
        · have hkeq : k = Fin.natAdd (3 * N) ⟨k.val - 3 * N, by have := k.isLt; omega⟩ :=
            Fin.ext (by dsimp [Fin.natAdd]; omega)
          rw [hkeq, Fin.append_right, Fin.append_right]

end Cslib.Quantum

