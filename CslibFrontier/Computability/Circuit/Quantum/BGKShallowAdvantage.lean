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
import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import CslibFrontier.Computability.Circuit.Support
import CslibFrontier.Foundations.Data.BitString.Sign.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Unconditional shallow quantum circuit advantage (`BGKT20` 1D Magic Square)

This module formalizes an unconditional separation between constant-depth quantum circuits and
constant-depth bounded fan-in classical Boolean circuits for a 1D search (relation) problem
following the **1D Magic Square Problem** of Bravyi, Gosset, König, and Tomamichel
[BravyiGossetKonigTomamichel2020] (`arXiv:1904.01502`, §II), which streamlines the foundational 2D
Hidden Linear Function separation of Bravyi, Gosset, and König [BravyiGossetKonig2018] by embedding
the Mermin–Peres magic square [Mermin1990], [Peres1990] into 1D entanglement swapping.

## Relation to the source

The construction and classical reduction follow [BravyiGossetKonigTomamichel2020]
(`arXiv:1904.01502`, §II, the 1D Magic Square problem) in the noiseless setting, with the following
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
  of the 1D light-cone reduction in [BravyiGossetKonigTomamichel2020], §II with explicit constants
  for this 2-track encoding.

## Construction and proof

1. **The 1D 2-track magic-square relation (`bgkAccepts`)**: on `N ≥ 2` sites (`bgkQubits N =
   2 * (2 * N - 1)` qubits arranged as two parallel 1D paths), an input configuration
   `bgkInputTag N i₁ i₂ r c : Fin N → BGKSiteTag` assigns each site `s` a local 3-bit control tag
   (`off`, `path`, `alice r`, or `bob c`; encoded bijectively via `bgkTagEquiv : BGKSiteTag ≃
   (Fin 3 → Bool)` and `bgkEncodeTags`) selecting two endpoints `i₁ < i₂` and magic-square
   questions `(r, c) ∈ Fin 3 × Fin 3`. Measuring internal path qubits in the `X`-basis and exterior
   qubits in the `Z`-basis teleports two Bell pairs to `(i₁, i₂)` up to a 4-bit Pauli frame
   `bgkPauliFrame N i₁ i₂ z ∈ Bool⁴`.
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
[BravyiGossetKonigTomamichel2020], §§III–IV.

## Main definitions

* `Cslib.Quantum.BGKSiteTag`, `Cslib.Quantum.bgkInputTag`, `Cslib.Quantum.bgkTagEquiv`,
  `Cslib.Quantum.bgkEncodeTags`: site tags and their 3-bit binary encoding.
* `Cslib.Quantum.bgkQubits`, `Cslib.Quantum.bgkTrackQubit`, `Cslib.Quantum.bgkInEmb`,
  `Cslib.Quantum.bgkWorkEmb`: 2-track 1D qubit indexing and coherent register embeddings.
* `Cslib.Quantum.bgkSymp`, `Cslib.Quantum.bgkSympInner`, `Cslib.Quantum.bgkPauliFrame`,
  `Cslib.Quantum.bgkAccepts`: magic-square symplectic inner product and relation verifier.
* `Cslib.Quantum.IsDisjointLayer`, `Cslib.Quantum.bgkLayeredCircuit`, `Cslib.Quantum.bgkCircuit`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit`, `Cslib.Quantum.bgkCoherentCircuit`: depth-4
  site-local and depth-6 input-independent coherent `QNC⁰` circuits.
* `Cslib.Quantum.HasLightCone`, `Cslib.Quantum.bgkAvgWin`: bounded light-cone model and uniform
  average winning probability.

## Main results

* `Cslib.Quantum.bgkSympInner_row_xor`, `Cslib.Quantum.bgkSympInner_col_xor`: exact `𝔽₂⁴`
  symplectic zero-sum invariance along every row and column of the magic square.
* `Cslib.Quantum.bgkLayeredCircuit_depth`, `Cslib.Quantum.bgkLayeredCircuit_disjoint`,
  `Cslib.Quantum.bgkLayeredCircuit_gate_arity`, `Cslib.Quantum.bgkLayeredCircuit_init_indep`,
  `Cslib.Quantum.bgkLayeredCircuit_layer4_site_local`,
  `Cslib.Quantum.bgkLayeredCircuit_nearestNeighbor`,
  `Cslib.Quantum.bgkCircuit_measure_accepts_eq_one`: depth-4 1D-local `QNC⁰` upper bound.
* `Cslib.Quantum.bgkCoherentLayeredCircuit_depth`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit_disjoint`,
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
  circuits*][BravyiGossetKonigTomamichel2020], §II (`arXiv:1904.01502`, 1D Magic Square problem and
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

/-- Symplectic representation `(x₀, z₀, x₁, z₁) ∈ Bool⁴` of the Mermin–Peres magic-square Pauli
operator `M_{r, c}`: row `0` is `(I⊗X, X⊗I, X⊗X)`, row `1` is `(Z⊗I, I⊗Z, Z⊗Z)`, and row `2` is
`(Z⊗X, X⊗Z, Y⊗Y)`. -/
@[expose] def bgkSymp : Fin 3 → Fin 3 → Bool × Bool × Bool × Bool
  | 0, 0 => (false, false, true, false)
  | 0, 1 => (true, false, false, false)
  | 0, 2 => (true, false, true, false)
  | 1, 0 => (false, true, false, false)
  | 1, 1 => (false, false, false, true)
  | 1, 2 => (false, true, false, true)
  | 2, 0 => (false, true, true, false)
  | 2, 1 => (true, false, false, true)
  | 2, 2 => (true, true, true, true)

/-- The `𝔽₂`-linear Pauli-frame sign bit `⟨M_{r, c}, f⟩` for a 4-bit frame `f = (qX₀, qZ₀, qX₁,
qZ₁)`. -/
@[expose] def bgkSympInner (r c : Fin 3) (f : Bool × Bool × Bool × Bool) : Bool :=
  let (mx₀, mz₀, mx₁, mz₁) := bgkSymp r c
  let (fx₀, fz₀, fx₁, fz₁) := f
  ((mx₀ && fx₀) ^^ (mz₀ && fz₀)) ^^ ((mx₁ && fx₁) ^^ (mz₁ && fz₁))

/-- Exact row zero-sum invariance: along every row `r` of the magic square, the three Pauli-frame
sign flips XOR to `false` for every `f ∈ Bool⁴`. -/
theorem bgkSympInner_row_xor (r : Fin 3) (f : Bool × Bool × Bool × Bool) :
    ((bgkSympInner r 0 f ^^ bgkSympInner r 1 f) ^^ bgkSympInner r 2 f) = false := by
  rcases f with ⟨a, b, c, d⟩
  fin_cases r <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Exact column zero-sum invariance: along every column `c` of the magic square, the three
Pauli-frame sign flips XOR to `false` for every `f ∈ Bool⁴`. -/
theorem bgkSympInner_col_xor (c : Fin 3) (f : Bool × Bool × Bool × Bool) :
    ((bgkSympInner 0 c f ^^ bgkSympInner 1 c f) ^^ bgkSympInner 2 c f) = false := by
  rcases f with ⟨a, b, d, e⟩
  fin_cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> rfl

/-- The `X`-frame bit on track `t` for endpoints `i₁, i₂ : Fin N` from outcome string `z`:
XOR of the exterior boundary bits `2 i₁ - 1` (if `i₁ > 0`), `2 i₂ + 1` (if `i₂ + 1 < N`), and
all internal even path bits `2 j` (`i₁ < j < i₂`). -/
private def bgkFrameX (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      (0 < i₁.val ∧ w.val + 1 = 2 * i₁.val) ∨
      (i₂.val + 1 < N ∧ w.val = 2 * i₂.val + 1) ∨
      (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0))
    (fun w => z (bgkTrackQubit N t w))

/-- The `Z`-frame bit on track `t` for endpoints `i₁, i₂ : Fin N` from outcome string `z`:
XOR of all internal odd path bits `2 j + 1` (`2 i₁ < w < 2 i₂`, `w` odd). -/
private def bgkFrameZ (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 1)
    (fun w => z (bgkTrackQubit N t w))

/-- The 4-bit Pauli frame `(qX₀, qZ₀, qX₁, qZ₁)` determined by the path and boundary outcomes. -/
def bgkPauliFrame (N : ℕ) (i₁ i₂ : Fin N)
    (z : Fin (bgkQubits N) → Bool) : Bool × Bool × Bool × Bool :=
  (bgkFrameX N i₁ i₂ 0 z, bgkFrameZ N i₁ i₂ 0 z,
   bgkFrameX N i₁ i₂ 1 z, bgkFrameZ N i₁ i₂ 1 z)

/-- Even track position `2 * s` in `Fin (2 * N - 1)` for a site `s : Fin N`. -/
private def bgkSitePos (N : ℕ) (s : Fin N) : Fin (2 * N - 1) :=
  ⟨2 * s.val, by have := s.isLt; omega⟩

/-- Alice's parity-encoded 3-bit row answer extracted from her 2-qubit outcome at site `i₁`. -/
private def bgkAliceBits (N : ℕ) (i₁ : Fin N) (z : Fin (bgkQubits N) → Bool) :
    Bool × Bool × Bool :=
  let a₀ := z (bgkTrackQubit N 0 (bgkSitePos N i₁))
  let a₁ := z (bgkTrackQubit N 1 (bgkSitePos N i₁))
  (a₀, a₁, a₀ ^^ a₁)

/-- Bob's parity-encoded 3-bit column answer extracted from his 2-qubit outcome at site `i₂` and
column question `c : Fin 3`. -/
private def bgkBobBits (N : ℕ) (i₂ : Fin N) (c : Fin 3) (z : Fin (bgkQubits N) → Bool) :
    Bool × Bool × Bool :=
  let b₀ := z (bgkTrackQubit N 0 (bgkSitePos N i₂))
  let b₁ := z (bgkTrackQubit N 1 (bgkSitePos N i₂))
  (b₀, b₁, (b₀ ^^ b₁) ^^ decide (c = 2))

/-- Acceptance relation for the 1D 2-track magic-square search problem (adapting the 1D Magic
Square problem of [BravyiGossetKonigTomamichel2020], §II; see `## Relation to the source`): Alice's
`c`-th entry and Bob's `r`-th entry differ by the Pauli-frame sign bit
`bgkSympInner r c (bgkPauliFrame ...)`. -/
def bgkAccepts (N : ℕ) (i₁ i₂ : Fin N) (r c : Fin 3)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  decide ((Cslib.PCP.TwoProverGame.entry₃ (bgkAliceBits N i₁ z) c ^^
      Cslib.PCP.TwoProverGame.entry₃ (bgkBobBits N i₂ c z) r) =
    bgkSympInner r c (bgkPauliFrame N i₁ i₂ z))

/-! ### Elementary 1- and 2-qubit Clifford gates and depth-4 `QNC⁰` circuit -/

/-- A list of placed gates forms a **disjoint layer** (depth 1) when every two distinct gates in
the list act on pairwise disjoint sets of wires. -/
@[expose] def IsDisjointLayer {m : ℕ} (L : List (PlacedGate m)) : Prop :=
  L.Pairwise fun g₁ g₂ => ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j

/-- Two-qubit `SWAP` gate exchanging wire `0` and wire `1`. -/
private noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun b : Fin 2 → Bool => ![b 1, b 0]) (fun b => by
    ext i; fin_cases i <;> rfl)

/-- Single-qubit Hadamard lifted to wire `0` of a 2-qubit gate (`H ⊗ I`). -/
private noncomputable def hadamardLeftGate : Gate 2 :=
  place ⟨fun _ => (0 : Fin 2), fun a b _ => Subsingleton.elim a b⟩ Gate.hadamard

/-- Single-qubit Hadamard lifted to wire `1` of a 2-qubit gate (`I ⊗ H`). -/
private noncomputable def hadamardRightGate : Gate 2 :=
  place ⟨fun _ => (1 : Fin 2), fun a b _ => Subsingleton.elim a b⟩ Gate.hadamard

/-- Two-qubit Clifford unitary `U_row[r]` diagonalizing row `r` of the Mermin–Peres magic square. -/
private noncomputable def rowGate : Fin 3 → Gate 2
  | 0 => hadamardLeftGate * hadamardRightGate * swapGate
  | 1 => 1
  | 2 => swapGate * hadamardLeftGate * Gate.cnot * hadamardRightGate

/-- Two-qubit Clifford unitary `U_col[c]` diagonalizing column `c` of the Mermin–Peres magic
square. -/
private noncomputable def colGate : Fin 3 → Gate 2
  | 0 => swapGate * hadamardRightGate
  | 1 => hadamardLeftGate
  | 2 => hadamardLeftGate * Gate.cnot

/-- Place a 1-qubit gate on wire `q`. -/
private def place1 {m : ℕ} (q : Fin m) (U : Gate 1) : PlacedGate m :=
  { arity := 1
    gate := U
    wires := ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩ }

/-- Place a 2-qubit gate on distinct wires `(q₀, q₁)`. -/
private def place2 {m : ℕ} (q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (U : Gate 2) : PlacedGate m :=
  { arity := 2
    gate := U
    wires := ⟨(![q₀, q₁] : Fin 2 → Fin m), fun a b hab => by
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (h (show q₀ = q₁ by simpa using hab))
      · exact False.elim (h (show q₁ = q₀ by simpa using hab).symm)
      · rfl⟩ }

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
  (List.finRange (bgkQubits N)).map fun q => place1 q Gate.hadamard

/-- Even-edge `CZ` pairs on track `t`: `(2 j, 2 j + 1)` for `j < N - 1`. -/
private noncomputable def bgkEvenCZTrack (N : ℕ) (t : Fin 2) : List (PlacedGate (bgkQubits N)) :=
  (List.finRange (N - 1)).map fun j =>
    let w₀ : Fin (2 * N - 1) := ⟨2 * j.val, by have := j.isLt; omega⟩
    let w₁ : Fin (2 * N - 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    place2 (bgkTrackQubit N t w₀) (bgkTrackQubit N t w₁)
      (fun h => by
        have hw := congrArg Fin.val (bgkTrackQubit_inj h).2
        dsimp only [w₀, w₁] at hw
        omega)
      (Gate.controlled Gate.pauliZ)

/-- Layer 2: `CZ` on all even edges of both tracks. -/
private noncomputable def bgkLayer2 (N : ℕ) : List (PlacedGate (bgkQubits N)) :=
  bgkEvenCZTrack N 0 ++ bgkEvenCZTrack N 1

/-- Odd-edge `CZ` pairs on track `t`: `(2 j + 1, 2 j + 2)` for `j < N - 1`. -/
private noncomputable def bgkOddCZTrack (N : ℕ) (t : Fin 2) : List (PlacedGate (bgkQubits N)) :=
  (List.finRange (N - 1)).map fun j =>
    let w₀ : Fin (2 * N - 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    let w₁ : Fin (2 * N - 1) := ⟨2 * j.val + 2, by have := j.isLt; omega⟩
    place2 (bgkTrackQubit N t w₀) (bgkTrackQubit N t w₁)
      (fun h => by
        have hw := congrArg Fin.val (bgkTrackQubit_inj h).2
        dsimp only [w₀, w₁] at hw
        omega)
      (Gate.controlled Gate.pauliZ)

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
      [place1 (bgkTrackQubit N 0 oddPos) Gate.hadamard,
       place1 (bgkTrackQubit N 1 oddPos) Gate.hadamard]
    else []
  match τ s with
  | .off => []
  | .path =>
      [place1 (bgkTrackQubit N 0 evenPos) Gate.hadamard,
       place1 (bgkTrackQubit N 1 evenPos) Gate.hadamard] ++ oddGates
  | .alice r =>
      [place2 (bgkTrackQubit N 0 evenPos) (bgkTrackQubit N 1 evenPos)
        (bgkTrackQubit_ne_track N evenPos) (rowGate r)] ++ oddGates
  | .bob c =>
      [place2 (bgkTrackQubit N 0 evenPos) (bgkTrackQubit N 1 evenPos)
        (bgkTrackQubit_ne_track N evenPos) (colGate c)]

/-- Layer 4: strictly site-local Clifford measurement layer controlled by `τ`. -/
private noncomputable def bgkLayer4 (N : ℕ) (τ : Fin N → BGKSiteTag) :
    List (PlacedGate (bgkQubits N)) :=
  (List.finRange N).flatMap (bgkSiteLayer4 N τ)

/-- The depth-4 geometrically 1D-local Clifford `QNC⁰` layered circuit for the 1D 2-track
magic-square relation. -/
noncomputable def bgkLayeredCircuit (N : ℕ) (τ : Fin N → BGKSiteTag) :
    List (List (PlacedGate (bgkQubits N))) :=
  [bgkLayer1 N, bgkLayer2 N, bgkLayer3 N, bgkLayer4 N τ]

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
    obtain ⟨_, -, rfl⟩ := hg; simp [place1]
  · simp only [bgkLayer2, bgkEvenCZTrack, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp [place2]
  · simp only [bgkLayer3, bgkOddCZTrack, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp [place2]
  · simp only [bgkLayer4, List.mem_flatMap] at hg
    obtain ⟨s, -, hs⟩ := hg
    unfold bgkSiteLayer4 at hs
    cases hτ : τ s with
    | off => simp [hτ] at hs
    | path =>
      simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (rfl | rfl) | hodd
      · simp [place1]
      · simp [place1]
      · split_ifs at hodd with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hodd
          rcases hodd with rfl | rfl <;> simp [place1]
        · simp at hodd
    | alice r =>
      simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | hodd
      · simp [place2]
      · split_ifs at hodd with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hodd
          rcases hodd with rfl | rfl <;> simp [place1]
        · simp at hodd
    | bob c =>
      simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl; simp [place2]

/-- Wire-position division helper for the optional odd-position Hadamard gates at site `s`. -/
private theorem bgkSiteLayer4_odd_wire_div (N : ℕ) (s : Fin N) {g : PlacedGate (bgkQubits N)}
    (hodd : g ∈ if hs : s.val + 1 < N then
      [place1 (bgkTrackQubit N 0 ⟨2 * s.val + 1, by omega⟩) Gate.hadamard,
       place1 (bgkTrackQubit N 1 ⟨2 * s.val + 1, by omega⟩) Gate.hadamard]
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
  have hodd_disj : ∀ (hs : s.val + 1 < N),
      ([place1 (bgkTrackQubit N 0 ⟨2 * s.val + 1, by omega⟩) Gate.hadamard,
        place1 (bgkTrackQubit N 1 ⟨2 * s.val + 1, by omega⟩) Gate.hadamard] :
        List (PlacedGate (bgkQubits N))).Pairwise
        (fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) := by
    intro hs
    rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    rintro g hg _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact bgkTrackQubit_ne_track N ⟨2 * s.val + 1, by omega⟩
  cases hτ : τ s with
  | off => exact List.Pairwise.nil
  | path =>
    split_ifs with hs
    · simp only [List.cons_append, List.nil_append]
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · rintro g hg _ _ h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact bgkTrackQubit_ne_track N (bgkSitePos N s) h
        · have := congrArg Fin.val (bgkTrackQubit_inj h).2
          dsimp only [bgkSitePos] at this; omega
        · have := congrArg Fin.val (bgkTrackQubit_inj h).2
          dsimp only [bgkSitePos] at this; omega
      · rw [List.pairwise_cons]
        refine ⟨?_, hodd_disj hs⟩
        rintro g hg _ _ h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;>
        · have := congrArg Fin.val (bgkTrackQubit_inj h).2
          dsimp only [bgkSitePos] at this; omega
    · simp only [List.append_nil]
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_singleton _ _⟩
      rintro g hg _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      exact bgkTrackQubit_ne_track N (bgkSitePos N s)
  | alice r =>
    split_ifs with hs
    · simp only [List.cons_append, List.nil_append]
      rw [List.pairwise_cons]
      refine ⟨?_, hodd_disj hs⟩
      rintro g hg i _ h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> fin_cases i <;>
      · have := congrArg Fin.val (bgkTrackQubit_inj h).2
        dsimp only [bgkSitePos] at this; omega
    · simp only [List.append_nil]
      exact List.pairwise_singleton _ _
  | bob c =>
    exact List.pairwise_singleton _ _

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
          place2 (bgkTrackQubit N 0 (w₀ j)) (bgkTrackQubit N 0 (w₁ j)) (hne 0 j)
            (Gate.controlled Gate.pauliZ)) ++
       ((List.finRange (N - 1)).map fun j =>
          place2 (bgkTrackQubit N 1 (w₀ j)) (bgkTrackQubit N 1 (w₁ j)) (hne 1 j)
            (Gate.controlled Gate.pauliZ))) := by
  unfold IsDisjointLayer
  rw [List.pairwise_append]
  have htr : ∀ t : Fin 2, IsDisjointLayer ((List.finRange (N - 1)).map fun j =>
      place2 (bgkTrackQubit N t (w₀ j)) (bgkTrackQubit N t (w₁ j)) (hne t j)
        (Gate.controlled Gate.pauliZ)) := fun t => by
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
      (fun j => ⟨2 * j.val, by have := j.isLt; omega⟩)
      (fun j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
      (fun j₁ j₂ hne => by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        · have := congrArg Fin.val h; dsimp at this; exact hne (Fin.ext (by omega)))
      (fun t j h => by have := congrArg Fin.val (bgkTrackQubit_inj h).2; dsimp at this; omega)
  · -- Layer 3: odd `CZ` edges on tracks `0` and `1`
    exact isDisjointLayer_cz_tracks N
      (fun j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
      (fun j => ⟨2 * j.val + 2, by have := j.isLt; omega⟩)
      (fun j₁ j₂ hne => by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        · have := congrArg Fin.val h; dsimp at this; exact hne (Fin.ext (by omega)))
      (fun t j h => by have := congrArg Fin.val (bgkTrackQubit_inj h).2; dsimp at this; omega)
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
  have h1q : ∀ (q : Fin (bgkQubits N)) (U : Gate 1) (i j : Fin (place1 q U).arity),
      ∃ (t₁ t₂ : Fin 2) (w₁ w₂ : Fin (2 * N - 1)),
        (place1 q U).wires i = bgkTrackQubit N t₁ w₁ ∧
        (place1 q U).wires j = bgkTrackQubit N t₂ w₂ ∧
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
          [place1 (bgkTrackQubit N 0 ⟨2 * s.val + 1, by omega⟩) Gate.hadamard,
           place1 (bgkTrackQubit N 1 ⟨2 * s.val + 1, by omega⟩) Gate.hadamard]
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

/-- Action of a single placed Hadamard gate on wire `q`. -/
private theorem eval_place1_hadamard {m : ℕ} (q : Fin m) (ψ : Qubits m) (z : Fin m → Bool) :
    ((place1 q Gate.hadamard).eval ψ).ofLp z =
      ((1 / √2 : ℝ) : ℂ) *
        (ψ.ofLp (Function.update z q false) +
          (signVal (z q) : ℂ) * ψ.ofLp (Function.update z q true)) := by
  classical
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply, place1]
  change (∑ x : Fin m → Bool,
      (if ∀ j, (¬∃ _ : Fin 1, q = j) → z j = x j then
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (z ∘ fun _ : Fin 1 => q) (x ∘ fun _ : Fin 1 => q)
      else 0) * ψ.ofLp x) = _
  have hsum : (∑ x : Fin m → Bool,
        (if ∀ j, (¬∃ _ : Fin 1, q = j) → z j = x j then
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (z ∘ fun _ : Fin 1 => q) (x ∘ fun _ : Fin 1 => q)
        else 0) * ψ.ofLp x) =
      ∑ b : Bool,
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ : Fin 1 => z q) (fun _ : Fin 1 => b) *
          ψ.ofLp (Function.update z q b) := by
    let S : Finset (Fin m → Bool) := {Function.update z q false, Function.update z q true}
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · have hne : Function.update z q false ≠ Function.update z q true := by
        intro h; have := congrFun h q; simp at this
      rw [Finset.sum_pair hne, Fintype.sum_bool, add_comm]
      have hcond : ∀ b : Bool, ∀ j : Fin m, (¬∃ _ : Fin 1, q = j) →
          z j = Function.update z q b j := fun b j hj => by
        have hqj : j ≠ q := fun h => hj ⟨0, h.symm⟩
        simp [Function.update_of_ne hqj]
      rw [ite_eq_left (hcond false), ite_eq_left (hcond true)]
      have hrow : (z ∘ fun _ : Fin 1 => q) = fun _ => z q := rfl
      have hcol : ∀ b : Bool, (Function.update z q b ∘ fun _ : Fin 1 => q) = fun _ => b :=
        fun b => by ext _; simp
      rw [hrow, hcol false, hcol true]
    · intro x _ hx
      have hbad : ¬ ∀ j : Fin m, (¬∃ _ : Fin 1, q = j) → z j = x j := by
        intro hall
        apply hx
        have heq : x = Function.update z q (x q) := by
          ext j
          by_cases hj : j = q
          · subst hj; simp
          · simp [Function.update_of_ne hj, (hall j (fun ⟨_, h⟩ => hj h.symm)).symm]
        cases hxq : x q <;> (rw [heq, hxq]; simp [S])
      rw [ite_eq_right hbad, zero_mul]
  rw [hsum, Fintype.sum_bool, add_comm]
  simp only [Gate.hadamard_apply, signVal]
  cases z q <;> simp <;> ring

/-- Applying a nodup list of single-qubit Hadamard gates expands as a sum over bit assignments on
the list, leaving coordinates outside the list fixed. -/
private theorem eval_hadamard_list {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup) (ψ : Qubits m)
    (z : Fin m → Bool) :
    (Circuit.eval (L.map fun q => place1 q Gate.hadamard) ψ).ofLp z =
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
    have hq_not : q ∉ L.toFinset := by simpa using hnd'.1
    have hinner : ∀ x : Fin m → Bool,
        (if ∀ r, r ∉ L → x r = z r then
          (∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ)) *
            ((place1 q Gate.hadamard).eval ψ).ofLp x
        else 0) =
        ((1 / √2 : ℝ) : ℂ) *
          ((if ∀ r, r ∉ L → x r = z r then
              (∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ)) * ψ.ofLp (Function.update x q false)
            else 0) +
           (if ∀ r, r ∉ L → x r = z r then
              (∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ)) * (signVal (z q) : ℂ) *
                ψ.ofLp (Function.update x q true)
            else 0)) := by
      intro x
      by_cases hx : ∀ r, r ∉ L → x r = z r
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, eval_place1_hadamard]
        have hxq : x q = z q := hx q hnd'.1
        rw [hxq]
        ring
      · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
        ring
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsplit : ∀ b : Bool,
        (∑ x : Fin m → Bool,
          if ∀ r, r ∉ L → x r = z r then
            (∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ)) * (signVal (z q && b) : ℂ) *
              ψ.ofLp (Function.update x q b)
          else 0) =
        ∑ y : Fin m → Bool,
          if (∀ r, r ∉ q :: L → y r = z r) ∧ y q = b then
            (∏ r ∈ insert q L.toFinset, (signVal (z r && y r) : ℂ)) * ψ.ofLp y
          else 0 := by
      intro b
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => Function.update x q b)
        (fun x hx => by
          have h1 := (mem_filter.1 hx).2
          refine mem_filter.2 ⟨mem_univ _, ⟨fun r hr => ?_, by simp⟩⟩
          have hrq : r ≠ q := fun h => hr (by simp [h])
          have hrL : r ∉ L := fun h => hr (by simp [h])
          simp [Function.update_of_ne hrq, h1 r hrL])
        (fun x₁ hx₁ x₂ hx₂ heq => by
          ext r
          by_cases hr : r = q
          · subst hr
            rw [(mem_filter.1 hx₁).2 r hnd'.1, (mem_filter.1 hx₂).2 r hnd'.1]
          · have := congrFun heq r
            simpa [Function.update_of_ne hr] using this)
        (fun y hy => by
          have hy' := (mem_filter.1 hy).2
          refine ⟨Function.update y q (z q), mem_filter.2 ⟨mem_univ _, fun r hr => ?_⟩, ?_⟩
          · by_cases hrq : r = q
            · subst hrq; simp
            · simp [Function.update_of_ne hrq, hy'.1 r (by simp [hrq, hr])]
          · ext r
            by_cases hrq : r = q
            · subst hrq; simp [hy'.2]
            · simp [Function.update_of_ne hrq])
        (fun x _ => by
          rw [Finset.prod_insert hq_not]
          have hprod : ∏ r ∈ L.toFinset, (signVal (z r && x r) : ℂ) =
              ∏ r ∈ L.toFinset, (signVal (z r && Function.update x q b r) : ℂ) := by
            refine prod_congr rfl fun r hr => ?_
            have hrq : r ≠ q := fun h => hq_not (h ▸ hr)
            simp [Function.update_of_ne hrq]
          rw [hprod]
          simp only [Function.update_self]
          ring)
    have hsplitF := hsplit false
    have hsplitT := hsplit true
    simp only [Bool.and_false] at hsplitF
    have hbF : (signVal false : ℂ) = 1 := by simp
    simp only [hbF, mul_one] at hsplitF
    simp only [Bool.and_true] at hsplitT
    rw [hsplitF, hsplitT, ← Finset.sum_add_distrib]
    have hcombine : ∀ y : Fin m → Bool,
        (if (∀ r, r ∉ q :: L → y r = z r) ∧ y q = false then
          (∏ r ∈ insert q L.toFinset, (signVal (z r && y r) : ℂ)) * ψ.ofLp y
        else 0) +
        (if (∀ r, r ∉ q :: L → y r = z r) ∧ y q = true then
          (∏ r ∈ insert q L.toFinset, (signVal (z r && y r) : ℂ)) * ψ.ofLp y
        else 0) =
        if ∀ r, r ∉ q :: L → y r = z r then
          (∏ r ∈ insert q L.toFinset, (signVal (z r && y r) : ℂ)) * ψ.ofLp y
        else 0 := by
      intro y
      by_cases hy : ∀ r, r ∉ q :: L → y r = z r
      · cases hyq : y q
        · rw [ite_eq_left ⟨hy, rfl⟩, ite_eq_right (by simp), ite_eq_left hy, add_zero]
        · rw [ite_eq_right (by simp), ite_eq_left ⟨hy, rfl⟩, ite_eq_left hy, zero_add]
      · rw [ite_eq_right (fun h => hy h.1), ite_eq_right (fun h => hy h.1),
          ite_eq_right hy, add_zero]
    simp_rw [hcombine]
    ring

/-- Action of a single `CZ` gate (`Gate.controlled Gate.pauliZ`) on distinct wires `(q₀, q₁)`. -/
private theorem eval_place2_cz {m : ℕ} (q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (ψ : Qubits m)
    (z : Fin m → Bool) :
    ((place2 q₀ q₁ h (Gate.controlled Gate.pauliZ)).eval ψ).ofLp z =
      (signVal (z q₀ && z q₁) : ℂ) * ψ.ofLp z := by
  classical
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply, place2, Gate.controlled_apply, Gate.pauliZ_apply]
  have hterm : ∀ x : Fin m → Bool,
      (if ∀ j, (¬∃ i : Fin 2, (![q₀, q₁] : Fin 2 → Fin m) i = j) → z j = x j then
        if (z ∘ ![q₀, q₁]) 0 = (x ∘ ![q₀, q₁]) 0 then
          if (x ∘ ![q₀, q₁]) 0 = true then
            if (z ∘ ![q₀, q₁]) 1 = (x ∘ ![q₀, q₁]) 1 then
              if (z ∘ ![q₀, q₁]) 1 = true then (-1 : ℂ) else 1
            else 0
          else if (z ∘ ![q₀, q₁]) 1 = (x ∘ ![q₀, q₁]) 1 then 1 else 0
        else 0
      else 0) * ψ.ofLp x =
      if x = z then (signVal (z q₀ && z q₁) : ℂ) * ψ.ofLp z else 0 := by
    intro x
    by_cases hx : x = z
    · subst hx
      cases hx0 : x q₀ <;> cases hx1 : x q₁ <;> simp [hx0, hx1]
    · rw [ite_eq_right hx]
      by_cases h1 : ∀ j, (¬∃ i : Fin 2, (![q₀, q₁] : Fin 2 → Fin m) i = j) → z j = x j
      · have hne : z q₀ ≠ x q₀ ∨ z q₁ ≠ x q₁ := by
          by_contra hboth
          push Not at hboth
          apply hx; ext j
          by_cases hj0 : j = q₀
          · subst hj0; exact hboth.1.symm
          · by_cases hj1 : j = q₁
            · subst hj1; exact hboth.2.symm
            · exact (h1 j fun ⟨i, hi⟩ => by fin_cases i <;> simp_all).symm
        rcases hne with hne0 | hne1
        · simp [hne0]
        · by_cases hx0 : x q₀ = true <;> simp [hne1, hx0]
      · rw [ite_eq_right h1, zero_mul]
  refine (Finset.sum_congr rfl fun x _ => hterm x).trans (by simp)

/-- Action of a general placed 2-qubit gate `U : Gate 2` on distinct wires `(q₀, q₁)`. -/
private theorem eval_place2 {m : ℕ} (q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (U : Gate 2) (ψ : Qubits m)
    (z : Fin m → Bool) :
    ((place2 q₀ q₁ h U).eval ψ).ofLp z =
      ∑ b₀ : Bool, ∑ b₁ : Bool,
        (U : Matrix _ _ ℂ) ![z q₀, z q₁] ![b₀, b₁] *
          ψ.ofLp (Function.update (Function.update z q₀ b₀) q₁ b₁) := by
  classical
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply, place2]
  change (∑ x : Fin m → Bool,
      (if ∀ j, (¬∃ i : Fin 2, (![q₀, q₁] : Fin 2 → Fin m) i = j) → z j = x j then
        (U : Matrix _ _ ℂ) (z ∘ ![q₀, q₁]) (x ∘ ![q₀, q₁]) else 0) * ψ.ofLp x) = _
  let upd (b : Bool × Bool) : Fin m → Bool := Function.update (Function.update z q₀ b.1) q₁ b.2
  have hupd_inj : Function.Injective upd := by
    rintro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ heq
    have h1 : a₁ = b₁ := by have := congrFun heq q₁; simpa [upd] using this
    have h0 : a₀ = b₀ := by
      have := congrFun heq q₀
      simpa [upd, Function.update_of_ne h] using this
    exact Prod.ext h0 h1
  let S : Finset (Fin m → Bool) := Finset.univ.image upd
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image (fun a _ b _ hab => hupd_inj hab), Fintype.sum_prod_type]
    refine sum_congr rfl fun b₀ _ => sum_congr rfl fun b₁ _ => ?_
    have hcond : ∀ j : Fin m, (¬∃ i : Fin 2, (![q₀, q₁] : Fin 2 → Fin m) i = j) →
        z j = upd (b₀, b₁) j := fun j hj => by
      have hj0 : j ≠ q₀ := fun he => hj ⟨0, he.symm⟩
      have hj1 : j ≠ q₁ := fun he => hj ⟨1, he.symm⟩
      simp [upd, Function.update_of_ne hj0, Function.update_of_ne hj1]
    rw [ite_eq_left hcond]
    congr 1
    have hrow : z ∘ ![q₀, q₁] = ![z q₀, z q₁] := by ext i; fin_cases i <;> rfl
    have hcol : upd (b₀, b₁) ∘ ![q₀, q₁] = ![b₀, b₁] := by
      ext i; fin_cases i <;> simp [upd, Function.update_of_ne h]
    rw [hrow, hcol]
  · intro x _ hx
    have hbad : ¬ ∀ j, (¬∃ i : Fin 2, (![q₀, q₁] : Fin 2 → Fin m) i = j) → z j = x j := by
      intro hall
      apply hx
      refine mem_image.2 ⟨(x q₀, x q₁), mem_univ _, ?_⟩
      ext j
      by_cases hj1 : j = q₁
      · subst hj1; simp [upd]
      · by_cases hj0 : j = q₀
        · subst hj0; simp [upd, Function.update_of_ne h]
        · simp only [upd, Function.update_of_ne hj1, Function.update_of_ne hj0]
          exact hall j (by rintro ⟨i, hi⟩; fin_cases i <;> simp_all)
    rw [ite_eq_right hbad, zero_mul]

/-- Expand a sum over `Fin 2 → Bool` into the 4 explicit 2-bit vectors. -/
private theorem sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool]
  ac_rfl

private theorem place_hadamard_fin2_apply (q r : Fin 2) (hne : q ≠ r) (y x : Fin 2 → Bool) :
    (place (⟨fun _ : Fin 1 => q, fun _ _ _ => Subsingleton.elim _ _⟩) Gate.hadamard :
      Matrix _ _ ℂ) y x =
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

private theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix _ _ ℂ) y x = if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  simp only [swapGate, Gate.ofInvolutive, Gate.ofPerm_apply]
  change (if y = ![x 1, x 0] then (1 : ℂ) else 0) = _
  have hiff : (y = (![x 1, x 0] : Fin 2 → Bool)) ↔ (y 0 = x 1 ∧ y 1 = x 0) := by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
  by_cases h : y 0 = x 1 ∧ y 1 = x 0
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

private theorem cnot_apply (y x : Fin 2 → Bool) :
    (Gate.cnot : Matrix _ _ ℂ) y x = if y 0 = x 0 ∧ y 1 = (x 0 ^^ x 1) then 1 else 0 := by
  simp only [Gate.cnot, Gate.ofInvolutive, Gate.ofPerm_apply]
  change (if y = Function.update x 1 (x 1 ^^ x 0) then (1 : ℂ) else 0) = _
  have hiff : (y = Function.update x 1 (x 1 ^^ x 0)) ↔ (y 0 = x 0 ∧ y 1 = (x 0 ^^ x 1)) := by
    constructor
    · intro h
      refine ⟨by simpa using congrFun h 0, ?_⟩
      have h1 := congrFun h 1
      simp only [Function.update_self] at h1
      rw [h1, Bool.xor_comm]
    · rintro ⟨h0, h1⟩
      ext i; fin_cases i
      · simpa using h0
      · simp [h1, Bool.xor_comm]
  by_cases h : y 0 = x 0 ∧ y 1 = (x 0 ^^ x 1)
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

/-- Local Alice and Bob involution identities across all 9 cells `(r, c) ∈ Fin 3 × Fin 3`. -/
private theorem rowGate_involution (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    let m := bgkSymp r c
    let ySign : ℂ := if m.1 && m.2.1 && m.2.2.1 && m.2.2.2 then -1 else 1
    (signVal ((m.2.1 && x₀) ^^ (m.2.2.2 && x₁)) : ℂ) *
      (rowGate r : Matrix _ _ ℂ) ![z₀, z₁] ![x₀ ^^ m.1, x₁ ^^ m.2.2.1] =
    ySign * (signVal (Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, z₀ ^^ z₁) c) : ℂ) *
      (rowGate r : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] := by
  fin_cases r <;> fin_cases c <;> cases z₀ <;> cases z₁ <;> cases x₀ <;> cases x₁ <;>
  · simp only [rowGate, bgkSymp, signVal, Cslib.PCP.TwoProverGame.entry₃,
      Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply, sum_fin2_bool,
      hadamardLeftGate_apply, hadamardRightGate_apply, swapGate_apply, cnot_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

private theorem colGate_involution (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    let m := bgkSymp r c
    let ySign : ℂ := if m.1 && m.2.1 && m.2.2.1 && m.2.2.2 then -1 else 1
    (signVal ((m.2.1 && x₀) ^^ (m.2.2.2 && x₁)) : ℂ) *
      (colGate c : Matrix _ _ ℂ) ![z₀, z₁] ![x₀ ^^ m.1, x₁ ^^ m.2.2.1] =
    ySign *
      (signVal (Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, (z₀ ^^ z₁) ^^ decide (c = 2)) r) : ℂ) *
      (colGate c : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] := by
  fin_cases r <;> fin_cases c <;> cases z₀ <;> cases z₁ <;> cases x₀ <;> cases x₁ <;>
  · simp only [colGate, bgkSymp, signVal, Cslib.PCP.TwoProverGame.entry₃,
      Submonoid.coe_mul, Matrix.mul_apply, sum_fin2_bool,
      hadamardLeftGate_apply, hadamardRightGate_apply, swapGate_apply, cnot_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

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
        place2 (w₀ j) (w₁ j) (hne j) (Gate.controlled Gate.pauliZ)) ψ).ofLp x =
      (∏ j : Fin k, (signVal (x (w₀ j) && x (w₁ j)) : ℂ)) * ψ.ofLp x := by
  have hgen : ∀ (L : List (Fin k)) (φ : Qubits m),
      (Circuit.eval (L.map fun j =>
        place2 (w₀ j) (w₁ j) (hne j) (Gate.controlled Gate.pauliZ)) φ).ofLp x =
      (L.map fun j => (signVal (x (w₀ j) && x (w₁ j)) : ℂ)).prod * φ.ofLp x := by
    intro L
    induction L with
    | nil => intro φ; simp
    | cons j L ih =>
      intro φ
      rw [List.map_cons, Circuit.eval_cons, ih, eval_place2_cz, List.map_cons, List.prod_cons]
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

/-- Product entry formula for two placed gates acting on disjoint wire sets. -/
private theorem placedGate_matrix_mul_apply_of_disjoint {m : ℕ} {g₁ g₂ : PlacedGate m}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) (y x : Fin m → Bool) :
    ((g₁.matrix * g₂.matrix : Matrix.unitaryGroup (Fin m → Bool) ℂ) : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp only [PlacedGate.matrix_apply, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  split_ifs with hP
  · let z₀ : Fin m → Bool := glue g₁.wires (x ∘ g₁.wires) y
    rw [Finset.sum_eq_single z₀]
    · have hz1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₀ j := fun j hj =>
        (glue_of_not g₁.wires _ y (forall_not_of_not_exists hj)).symm
      have hz2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₀ j = x j := fun j hj => by
        by_cases h1 : ∃ i, g₁.wires i = j
        · obtain ⟨i, rfl⟩ := h1
          exact glue_apply_emb g₁.wires (x ∘ g₁.wires) y i
        · exact (glue_of_not g₁.wires _ y (forall_not_of_not_exists h1)).trans (hP j h1 hj)
      have hzw1 : z₀ ∘ g₁.wires = x ∘ g₁.wires := glue_comp g₁.wires _ y
      have hzw2 : z₀ ∘ g₂.wires = y ∘ g₂.wires := funext fun j =>
        glue_of_not g₁.wires _ y fun i => hdisj i j
      rw [ite_eq_left ⟨hz2, hz1⟩, hzw1, hzw2]
    · intro z _ hz
      refine ite_eq_right fun ⟨h2, h1⟩ => hz (funext fun j => ?_)
      by_cases hj1 : ∃ i, g₁.wires i = j
      · obtain ⟨i, rfl⟩ := hj1
        dsimp only [z₀]
        rw [glue_apply_emb]
        exact h2 _ fun ⟨k, hk⟩ => hdisj i k hk.symm
      · dsimp only [z₀]
        rw [glue_of_not g₁.wires _ y (forall_not_of_not_exists hj1)]
        exact (h1 j hj1).symm
    · exact fun h => absurd (Finset.mem_univ z₀) h
  · refine Finset.sum_eq_zero fun z _ => ite_eq_right fun ⟨h2, h1⟩ =>
      hP fun j hj1 hj2 => (h1 j hj1).trans (h2 j hj2)

/-- Two placed gates on disjoint wires have commuting unitary matrices. -/
private theorem placedGate_matrix_comm_of_disjoint {m : ℕ} (g₁ g₂ : PlacedGate m)
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  rw [placedGate_matrix_mul_apply_of_disjoint hdisj,
    placedGate_matrix_mul_apply_of_disjoint (fun i j => (hdisj j i).symm)]
  have hiff : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j :=
    ⟨fun h j h2 h1 => h j h1 h2, fun h j h1 h2 => h j h2 h1⟩
  rw [if_congr hiff rfl rfl]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- Two circuits whose gates act on pairwise disjoint wires have commuting unitary matrices. -/
private theorem circuit_matrix_comm_of_disjoint {m : ℕ} {C₁ C₂ : Circuit m}
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₂ with
  | nil => simp
  | cons g₂ C₂ ih =>
    have hgate : Circuit.matrix C₁ * g₂.matrix = g₂.matrix * Circuit.matrix C₁ := by
      clear ih
      induction C₁ with
      | nil => simp
      | cons g₁ C₁ ih₁ =>
        have h12 := placedGate_matrix_comm_of_disjoint g₁ g₂
          (hdisj g₁ List.mem_cons_self g₂ List.mem_cons_self)
        rw [Circuit.matrix_cons, mul_assoc, h12, ← mul_assoc,
          ih₁ fun g' hg' => hdisj g' (List.mem_cons_of_mem _ hg'), mul_assoc]
    rw [Circuit.matrix_cons, ← mul_assoc,
      ih fun g₁ hg₁ g' hg' => hdisj g₁ hg₁ g' (List.mem_cons_of_mem _ hg'),
      mul_assoc, hgate, ← mul_assoc]

/-- Commutation of disjoint placed gates. -/
private theorem eval_comm_of_disjoint {m : ℕ} {g₁ g₂ : PlacedGate m}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) (ψ : Qubits m) :
    g₁.eval (g₂.eval ψ) = g₂.eval (g₁.eval ψ) := by
  simp only [PlacedGate.eval, ← unitaryEquiv_mul, placedGate_matrix_comm_of_disjoint g₁ g₂ hdisj]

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

private theorem image_place1_wires {m : ℕ} (q : Fin m) (U : Gate 1) :
    Finset.univ.image (place1 q U).wires = {q} := by
  ext x
  constructor
  · intro hx; obtain ⟨_, -, rfl⟩ := mem_image.1 hx; exact mem_singleton.2 rfl
  · intro hx; rw [mem_singleton.1 hx]; exact mem_image.2 ⟨(0 : Fin 1), mem_univ _, rfl⟩

/-- Helper: `place1 q₁ U = place1 q₂ U` implies `q₁ = q₂`. -/
private theorem place1_inj_wire {m : ℕ} {q₁ q₂ : Fin m} {U : Gate 1}
    (h : place1 q₁ U = place1 q₂ U) : q₁ = q₂ := by
  have hw := congrArg (fun g : PlacedGate m => Finset.univ.image g.wires) h
  rw [image_place1_wires, image_place1_wires, Finset.singleton_inj] at hw
  exact hw

/-- Helper: `place1 q U ≠ place2 q₀ q₁ h V` (different arities `1 ≠ 2`). -/
private theorem place1_ne_place2 {m : ℕ} (q q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (U : Gate 1) (V : Gate 2) :
    place1 q U ≠ place2 q₀ q₁ h V := fun heq => by
  have har := congrArg PlacedGate.arity heq
  simp [place1, place2] at har

/-- Layer 4 on a valid input `bgkInputTag N i₁ i₂ r c` (`i₁ < i₂`) is a permutation of:
internal path Hadamards `bgkInternalWires N i₁ i₂`, Alice's `rowGate r` at `i₁`, and Bob's
`colGate c` at `i₂`. -/
private theorem bgkLayer4_perm (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (r c : Fin 3) :
    (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)).Perm
      ((bgkInternalWires N i₁ i₂).map (fun q => place1 q Gate.hadamard) ++
       [place2 (bgkTrackQubit N 0 (bgkSitePos N i₁)) (bgkTrackQubit N 1 (bgkSitePos N i₁))
          (bgkTrackQubit_ne_track N (bgkSitePos N i₁)) (rowGate r),
        place2 (bgkTrackQubit N 0 (bgkSitePos N i₂)) (bgkTrackQubit N 1 (bgkSitePos N i₂))
          (bgkTrackQubit_ne_track N (bgkSitePos N i₂)) (colGate c)]) := by
  let gA : PlacedGate (bgkQubits N) :=
    place2 (bgkTrackQubit N 0 (bgkSitePos N i₁)) (bgkTrackQubit N 1 (bgkSitePos N i₁))
      (bgkTrackQubit_ne_track N (bgkSitePos N i₁)) (rowGate r)
  let gB : PlacedGate (bgkQubits N) :=
    place2 (bgkTrackQubit N 0 (bgkSitePos N i₂)) (bgkTrackQubit N 1 (bgkSitePos N i₂))
      (bgkTrackQubit_ne_track N (bgkSitePos N i₂)) (colGate c)
  have hndL : (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)).Nodup := by
    have hnodup_of_disj : ∀ (L : List (PlacedGate (bgkQubits N))),
        IsDisjointLayer L → (∀ g ∈ L, 0 < g.arity) → L.Nodup := by
      intro L
      induction L with
      | nil => intros; exact List.nodup_nil
      | cons a l ih =>
        intro hd har
        rw [List.nodup_cons]
        have hd' := List.pairwise_cons.1 hd
        refine ⟨fun hmem => ?_, ih hd'.2 fun g hg => har g (List.mem_cons_of_mem _ hg)⟩
        have hpos := har a List.mem_cons_self
        exact hd'.1 a hmem ⟨0, hpos⟩ ⟨0, hpos⟩ rfl
    exact hnodup_of_disj _
      (bgkLayeredCircuit_disjoint N (bgkInputTag N i₁ i₂ r c)
        (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)) (by simp [bgkLayeredCircuit]))
      (fun g hg => bgkLayer4_arity_pos N _ hg)
  have hndR :
      ((bgkInternalWires N i₁ i₂).map (fun q => place1 q Gate.hadamard) ++ [gA, gB]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(nodup_bgkInternalWires N i₁ i₂).map (fun q₁ q₂ h => place1_inj_wire h), ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun h => ?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton] at h
      have hset := congrArg (fun g : PlacedGate (bgkQubits N) => Finset.univ.image g.wires) h
      have hmem : bgkTrackQubit N 0 (bgkSitePos N i₁) ∈ Finset.univ.image gB.wires := by
        rw [← hset]
        exact mem_image.2 ⟨⟨0, by simp [gA, place2]⟩, mem_univ _, rfl⟩
      simp only [mem_image, mem_univ, true_and] at hmem
      obtain ⟨idx, hidx⟩ := hmem
      have hidx' : (![bgkTrackQubit N 0 (bgkSitePos N i₂),
          bgkTrackQubit N 1 (bgkSitePos N i₂)] : Fin 2 → Fin (bgkQubits N)) idx =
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
      · exact place1_ne_place2 _ _ _ _ _ _
      · exact place1_ne_place2 _ _ _ _ _ _
  refine (List.perm_ext_iff_of_nodup hndL hndR).2 fun g => ?_
  simp only [bgkLayer4, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, bgkInternalWires]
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
      · refine Or.inl ⟨bgkTrackQubit N 0 ⟨2 * s.val + 1, by omega⟩, ⟨⟨2 * s.val + 1, by omega⟩, ?_,
          by simp⟩, rfl⟩
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        omega
      · refine Or.inl ⟨bgkTrackQubit N 1 ⟨2 * s.val + 1, by omega⟩, ⟨⟨2 * s.val + 1, by omega⟩, ?_,
          by simp⟩, rfl⟩
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        omega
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
          · refine Or.inl ⟨bgkTrackQubit N 0 (bgkSitePos N s), ⟨bgkSitePos N s, ?_, by simp⟩, rfl⟩
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, bgkSitePos]
            omega
          · refine Or.inl ⟨bgkTrackQubit N 1 (bgkSitePos N s), ⟨bgkSitePos N s, ?_, by simp⟩, rfl⟩
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, bgkSitePos]
            omega
          · refine Or.inl ⟨bgkTrackQubit N 0 ⟨2 * s.val + 1, by omega⟩, ⟨⟨2 * s.val + 1, by omega⟩,
              ?_,
              by simp⟩, rfl⟩
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            omega
          · refine Or.inl ⟨bgkTrackQubit N 1 ⟨2 * s.val + 1, by omega⟩, ⟨⟨2 * s.val + 1, by omega⟩,
              ?_,
              by simp⟩, rfl⟩
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            omega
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
          have : s.val = i₁.val := congrArg Fin.val hs1; dsimp only [s] at this ⊢; omega)
        rw [hw_odd] at hqw
        simp only [htag, hsn, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false]
        rcases hqw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hs2 : s ≠ i₂ := fun h => by
          have : s.val = i₂.val := congrArg Fin.val h; dsimp only [s] at this; omega
        have hmid : i₁ < s ∧ s < i₂ := ⟨by
          have : s.val ≠ i₁.val := fun h => hs1 (Fin.ext h)
          change i₁.val < s.val; dsimp only [s] at this ⊢; omega,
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
      simp [bgkSiteLayer4, htag, gA]
    · refine ⟨i₂, ?_⟩
      have hne : i₂ ≠ i₁ := hlt.ne'
      have htag : bgkInputTag N i₁ i₂ r c i₂ = .bob c := by simp [bgkInputTag, hne]
      simp [bgkSiteLayer4, htag, gB]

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
  -- Compute per-block edge ratio for every `j : Fin (N - 1)`
  have hpair_diff : ∀ j : Fin (N - 1),
      (signVal (flip ⟨2 * j.val, by have := j.isLt; omega⟩ &&
          flip ⟨2 * j.val + 1, by have := j.isLt; omega⟩) : ℂ) *
        (signVal (flip ⟨2 * j.val + 1, by have := j.isLt; omega⟩ &&
          flip ⟨2 * j.val + 2, by have := j.isLt; omega⟩) : ℂ) =
      (signVal (if j.val + 1 = i₁.val then
          sx && z (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
        else if j.val = i₂.val then sx && z (bgkTrackQubit N t ⟨2 * j.val + 1,
            by have := j.isLt; omega⟩)
        else if i₁.val ≤ j.val ∧ j.val < i₂.val then
          sz && (x (bgkTrackQubit N t ⟨2 * j.val, by have := j.isLt; omega⟩) ^^
            x (bgkTrackQubit N t ⟨2 * j.val + 2, by have := j.isLt; omega⟩))
        else false) : ℂ) *
      ((signVal (x (bgkTrackQubit N t ⟨2 * j.val, by have := j.isLt; omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) := by
    intro j
    have hjlt := j.isLt
    have hfl0 : trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz (2 * j.val) =
        if i₁.val ≤ j.val ∧ j.val ≤ i₂.val then sx else false := by
      unfold trackFlipBit
      have hmod : (2 * j.val) % 2 = 0 := by omega
      have hiff : (2 * i₁.val ≤ 2 * j.val ∧ 2 * j.val ≤ 2 * i₂.val) ↔
          (i₁.val ≤ j.val ∧ j.val ≤ i₂.val) := by omega
      by_cases h : i₁.val ≤ j.val ∧ j.val ≤ i₂.val
      · rw [ite_eq_left (hiff.2 h), ite_eq_left hmod, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
    have hfl1 : trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz (2 * j.val + 1) =
        if i₁.val ≤ j.val ∧ j.val < i₂.val then sz else false := by
      unfold trackFlipBit
      have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hiff : (2 * i₁.val ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 ≤ 2 * i₂.val) ↔
          (i₁.val ≤ j.val ∧ j.val < i₂.val) := by omega
      by_cases h : i₁.val ≤ j.val ∧ j.val < i₂.val
      · rw [ite_eq_left (hiff.2 h), ite_eq_right hmod, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
    have hfl2 : trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz (2 * j.val + 2) =
        if i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val then sx else false := by
      unfold trackFlipBit
      have hmod : (2 * j.val + 2) % 2 = 0 := by omega
      have hiff : (2 * i₁.val ≤ 2 * j.val + 2 ∧ 2 * j.val + 2 ≤ 2 * i₂.val) ↔
          (i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val) := by omega
      by_cases h : i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val
      · rw [ite_eq_left (hiff.2 h), ite_eq_left hmod, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
    simp only [flip, hfl0, hfl1, hfl2]
    have hbnd : ∀ x0 z1 x2 sx0 sx2 : Bool, (sx0 = false ∨ sx2 = false) →
        (signVal ((x0 ^^ sx0) && (z1 ^^ false)) : ℂ) *
          (signVal ((z1 ^^ false) && (x2 ^^ sx2)) : ℂ) =
        (signVal ((sx0 ^^ sx2) && z1) : ℂ) *
          ((signVal (x0 && z1) : ℂ) * (signVal (z1 && x2) : ℂ)) := by
      intro x0 z1 x2 sx0 sx2 h
      rcases h with rfl | rfl
      · cases x0 <;> cases z1 <;> cases x2 <;> cases sx2 <;> simp [signVal]
      · cases x0 <;> cases z1 <;> cases x2 <;> cases sx0 <;> simp [signVal]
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
          cases x0 <;> cases x1 <;> cases x2 <;> cases sx <;> cases sz <;> simp [signVal]
        · have h1 : ¬ (i₁.val ≤ j.val ∧ j.val ≤ i₂.val) := by omega
          have h3 : ¬ (i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val) := by omega
          simp only [hA, hB, hM, h1, h3, ↓reduceIte]
          simp [signVal]
  -- Compute per-vertex internal Hadamard ratio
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
        (signVal (flip ⟨2 * j.val, by have := j.isLt; omega⟩ &&
          flip ⟨2 * j.val + 1, by have := j.isLt; omega⟩) : ℂ) *
        (signVal (flip ⟨2 * j.val + 1, by have := j.isLt; omega⟩ &&
          flip ⟨2 * j.val + 2, by have := j.isLt; omega⟩) : ℂ)) =
      (∏ j : Fin (N - 1),
        (signVal (if j.val + 1 = i₁.val then
            sx && z (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
          else if j.val = i₂.val then
            sx && z (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
          else if i₁.val ≤ j.val ∧ j.val < i₂.val then
            sz && (x (bgkTrackQubit N t ⟨2 * j.val, by have := j.isLt; omega⟩) ^^
              x (bgkTrackQubit N t ⟨2 * j.val + 2, by have := j.isLt; omega⟩))
          else false) : ℂ)) *
      (∏ j : Fin (N - 1),
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val, by have := j.isLt; omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) := by
    rw [Finset.prod_congr rfl (fun j _ => hpair_diff j), Finset.prod_mul_distrib]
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
  -- Evaluate the two `Cslib.parityOn` terms cleanly
  let Sedge : Finset (Fin (N - 1)) := Finset.univ
  let edgeF (j : Fin (N - 1)) : Bool :=
    if j.val + 1 = i₁.val then sx && z (bgkTrackQubit N t ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
    else if j.val = i₂.val then sx && z (bgkTrackQubit N t ⟨2 * j.val + 1,
        by have := j.isLt; omega⟩)
    else if i₁.val ≤ j.val ∧ j.val < i₂.val then
      sz && (x (bgkTrackQubit N t ⟨2 * j.val, by have := j.isLt; omega⟩) ^^
        x (bgkTrackQubit N t ⟨2 * j.val + 2, by have := j.isLt; omega⟩))
    else false
  have hedge_xor :
      Cslib.parityOn Sedge edgeF =
      ((if h : 0 < i₁.val then sx && z (bgkTrackQubit N t ⟨2 * i₁.val - 1,
          by have := i₁.isLt; omega⟩)
        else false) ^^
       (if h : i₂.val + 1 < N then sx && z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
        else false) ^^
       (sz && (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^
         x (bgkTrackQubit N t (bgkSitePos N i₂))))) := by
    -- Split `Sedge` into `j + 1 = i₁`, `j = i₂`, `i₁ ≤ j < i₂`, and the rest
    let sA : Finset (Fin (N - 1)) := Finset.univ.filter fun j => j.val + 1 = i₁.val
    let sB : Finset (Fin (N - 1)) := Finset.univ.filter fun j => j.val = i₂.val
    let sM : Finset (Fin (N - 1)) := Finset.univ.filter fun j => i₁.val ≤ j.val ∧ j.val < i₂.val
    let sO : Finset (Fin (N - 1)) :=
      Finset.univ.filter fun j =>
          j.val + 1 ≠ i₁.val ∧ j.val ≠ i₂.val ∧ ¬ (i₁.val ≤ j.val ∧ j.val < i₂.val)
    have hunion : Sedge = sA ∪ (sB ∪ (sM ∪ sO)) := by
      ext j; simp only [Sedge, sA, sB, sM, sO, mem_univ, mem_union, mem_filter, true_and, true_iff]
      tauto
    have hd1 : Disjoint sA (sB ∪ (sM ∪ sO)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [sA, sB, sM, sO, mem_filter, mem_univ, true_and, mem_union] at h1 h2; omega
    have hd2 : Disjoint sB (sM ∪ sO) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [sB, sM, sO, mem_filter, mem_univ, true_and, mem_union] at h1 h2; omega
    have hd3 : Disjoint sM sO := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [sM, sO, mem_filter, mem_univ, true_and] at h1 h2; tauto
    rw [hunion, Cslib.parityOn_union hd1, Cslib.parityOn_union hd2, Cslib.parityOn_union hd3]
    have hO : Cslib.parityOn sO edgeF = false := by
      rw [Cslib.parityOn_congr (y := fun _ => false) fun j hj => by
        have h := (mem_filter.1 hj).2; simp [edgeF, h.1, h.2.1, h.2.2]]
      rw [Cslib.parityOn_eq_sum]
      change ∑ _ ∈ _, (0 : Bool) = 0
      simp
    have hA : Cslib.parityOn sA edgeF =
        if h : 0 < i₁.val then sx && z (bgkTrackQubit N t ⟨2 * i₁.val - 1,
            by have := i₁.isLt; omega⟩)
        else false := by
      by_cases h0 : 0 < i₁.val
      · have hsA : sA = {⟨i₁.val - 1, by have := i₁.isLt; have := i₂.isLt; omega⟩} := by
          ext j; simp only [sA, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hsA, dite_eq_left h0, Cslib.parityOn_singleton]
        have hidx : (⟨2 * (i₁.val - 1) + 1, by have := i₁.isLt; omega⟩ : Fin (2 * N - 1)) =
            ⟨2 * i₁.val - 1, by have := i₁.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        have heq1 : (i₁.val - 1) + 1 = i₁.val := by omega
        simp only [edgeF, heq1, ↓reduceIte, hidx]
      · have hsA : sA = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
          have := (mem_filter.1 hj).2; omega
        rw [hsA, dite_eq_right h0, Cslib.parityOn_empty]
    have hB : Cslib.parityOn sB edgeF =
        if h : i₂.val + 1 < N then sx && z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
        else false := by
      by_cases hltN : i₂.val + 1 < N
      · have hsB : sB = {⟨i₂.val, by omega⟩} := by
          ext j; simp only [sB, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
        rw [hsB, dite_eq_left hltN, Cslib.parityOn_singleton]
        have hne : i₂.val + 1 ≠ i₁.val := by omega
        simp only [edgeF, hne, ↓reduceIte]
      · have hsB : sB = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
          have := (mem_filter.1 hj).2; have := j.isLt; omega
        rw [hsB, dite_eq_right hltN, Cslib.parityOn_empty]
    have hM : Cslib.parityOn sM edgeF =
        (sz && (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^
          x (bgkTrackQubit N t (bgkSitePos N i₂)))) := by
      cases hsz : sz
      · simp only [Bool.false_and]
        rw [Cslib.parityOn_congr (y := fun _ => false) fun j hj => by
          have h := (mem_filter.1 hj).2
          have h1 : j.val + 1 ≠ i₁.val := by omega
          have h2 : j.val ≠ i₂.val := by omega
          simp [edgeF, h1, h2, hsz]]
        rw [Cslib.parityOn_eq_sum]
        change ∑ _ ∈ _, (0 : Bool) = 0
        simp
      · simp only [Bool.true_and]
        let g (w : ℕ) : Bool :=
          if hw : w < 2 * N - 1 then x (bgkTrackQubit N t ⟨w, hw⟩) else false
        have hcard_eq : (sM.filter fun j => edgeF j = true).card =
            ((Finset.Ico i₁.val i₂.val).filter fun j => (g (2 * j) ^^ g (2 * j + 2)) = true).card :=
                by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => by
              have h1 := (mem_filter.1 (mem_filter.1 hj).1).2
              have h2 := (mem_filter.1 hj).2
              have hne1 : j.val + 1 ≠ i₁.val := by omega
              have hne2 : j.val ≠ i₂.val := by omega
              simp only [edgeF, hne1, hne2, h1, hsz, ↓reduceIte, Bool.true_and] at h2
              refine mem_filter.2 ⟨mem_Ico.2 h1, ?_⟩
              have hw0 : 2 * j.val < 2 * N - 1 := by have := j.isLt; omega
              have hw2 : 2 * j.val + 2 < 2 * N - 1 := by have := j.isLt; omega
              simpa [g, hw0, hw2] using h2)
            (fun j₁ _ j₂ _ h => Fin.ext h)
            (fun j hj => by
              have h1 := mem_Ico.1 (mem_filter.1 hj).1
              have h2 := (mem_filter.1 hj).2
              have hjN : j < N - 1 := by have := i₂.isLt; omega
              refine ⟨⟨j, hjN⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩, rfl⟩
              have hne1 : j + 1 ≠ i₁.val := by omega
              have hne2 : j ≠ i₂.val := by omega
              have hw0 : 2 * j < 2 * N - 1 := by omega
              have hw2 : 2 * j + 2 < 2 * N - 1 := by omega
              simp only [edgeF, hne1, hne2, h1, hsz, ↓reduceIte, Bool.true_and]
              simpa [g, hw0, hw2] using h2)
        have htel := parityOn_telescope_even g (show i₁.val ≤ i₂.val by omega)
        unfold Cslib.parityOn at htel ⊢
        rw [hcard_eq]
        have hw1 : 2 * i₁.val < 2 * N - 1 := by have := i₁.isLt; omega
        have hw2 : 2 * i₂.val < 2 * N - 1 := by have := i₂.isLt; omega
        simpa [g, hw1, hw2, bgkSitePos] using htel
    rw [hA, hB, hM, hO, Bool.xor_false, Bool.xor_assoc]
  -- Evaluate the internal Hadamard XOR and combine with boundary terms into `bgkFrameX`/`bgkFrameZ`
  change (Cslib.parityOn Sedge edgeF ^^ _) = _
  rw [hedge_xor]
  let sInt : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val
  let sIntE : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0
  let sIntO : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 1
  have hint_union : sInt = sIntE ∪ sIntO := by
    ext w; simp only [sInt, sIntE, sIntO, mem_filter, mem_univ, true_and, mem_union]; omega
  have hint_disj : Disjoint sIntE sIntO := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [sIntE, sIntO, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hint_xor :
      Cslib.parityOn sInt (fun w => z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) =
      ((sx && Cslib.parityOn sIntE (fun w => z (bgkTrackQubit N t w))) ^^
       (sz && bgkFrameZ N i₁ i₂ t z)) := by
    rw [hint_union, Cslib.parityOn_union hint_disj]
    have hE :
        Cslib.parityOn sIntE
          (fun w => z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) =
        (sx && Cslib.parityOn sIntE (fun w => z (bgkTrackQubit N t w))) := by
      cases hsx : sx
      · simp only [Bool.false_and]
        rw [Cslib.parityOn_congr (y := fun _ => false) fun w hw => by
          have hm := (mem_filter.1 hw).2.2.2; simp [hm]]
        rw [Cslib.parityOn_eq_sum]
        change ∑ _ ∈ _, (0 : Bool) = 0
        simp
      · simp only [Bool.true_and]
        exact Cslib.parityOn_congr fun w hw => by
          have hm := (mem_filter.1 hw).2.2.2; simp [hm]
    have hO :
        Cslib.parityOn sIntO
          (fun w => z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) =
        (sz && bgkFrameZ N i₁ i₂ t z) := by
      cases hsz : sz
      · simp only [Bool.false_and]
        rw [Cslib.parityOn_congr (y := fun _ => false) fun w hw => by
          have hm : w.val % 2 ≠ 0 := by have := (mem_filter.1 hw).2.2.2; omega
          simp [hm]]
        rw [Cslib.parityOn_eq_sum]
        change ∑ _ ∈ _, (0 : Bool) = 0
        simp
      · simp only [Bool.true_and]
        unfold bgkFrameZ
        exact Cslib.parityOn_congr fun w hw => by
          have hm : w.val % 2 ≠ 0 := by have := (mem_filter.1 hw).2.2.2; omega
          simp [hm]
    rw [hE, hO]
  -- Relate `bgkFrameX` to boundary bits + `sIntE`
  have hFX : bgkFrameX N i₁ i₂ t z =
      ((if h : 0 < i₁.val then z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by have := i₁.isLt; omega⟩)
        else false) ^^
       (if h : i₂.val + 1 < N then z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
        else false) ^^
       Cslib.parityOn sIntE (fun w => z (bgkTrackQubit N t w))) := by
    let sL : Finset (Fin (2 * N - 1)) :=
      Finset.univ.filter fun w => 0 < i₁.val ∧ w.val + 1 = 2 * i₁.val
    let sR : Finset (Fin (2 * N - 1)) :=
      Finset.univ.filter fun w => i₂.val + 1 < N ∧ w.val = 2 * i₂.val + 1
    have hu : (Finset.univ.filter fun w : Fin (2 * N - 1) =>
        (0 < i₁.val ∧ w.val + 1 = 2 * i₁.val) ∨
        (i₂.val + 1 < N ∧ w.val = 2 * i₂.val + 1) ∨
        (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0)) = sL ∪ (sR ∪ sIntE) := by
      ext w; simp only [sL, sR, sIntE, mem_filter, mem_univ, true_and, mem_union]
    have hd1 : Disjoint sL (sR ∪ sIntE) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [sL, sR, sIntE, mem_filter, mem_univ, true_and, mem_union] at h1 h2; omega
    have hd2 : Disjoint sR sIntE := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [sR, sIntE, mem_filter, mem_univ, true_and] at h1 h2; omega
    unfold bgkFrameX
    rw [hu, Cslib.parityOn_union hd1, Cslib.parityOn_union hd2]
    have hfilt_opt : ∀ (P : Prop) [Decidable P] (s : Finset (Fin (2 * N - 1)))
        (a : P → Fin (2 * N - 1)),
        (∀ h : P, s = {a h}) → (¬P → s = ∅) →
        Cslib.parityOn s (fun w => z (bgkTrackQubit N t w)) =
          if h : P then z (bgkTrackQubit N t (a h)) else false := by
      intro P _ s a hpos hneg
      by_cases h : P
      · rw [hpos h, dite_eq_left h, Cslib.parityOn_singleton]
      · rw [hneg h, dite_eq_right h, Cslib.parityOn_empty]
    have hL := hfilt_opt (0 < i₁.val) sL (fun _ => ⟨2 * i₁.val - 1, by have := i₁.isLt; omega⟩)
      (fun h0 => by
        ext w; simp only [sL, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega)
      (fun h0 => by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; have := (mem_filter.1 hw).2; omega)
    have hR := hfilt_opt (i₂.val + 1 < N) sR (fun hltN => ⟨2 * i₂.val + 1, by omega⟩)
      (fun hltN => by
        ext w; simp only [sR, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega)
      (fun hltN => by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; have := (mem_filter.1 hw).2; omega)
    rw [hL, hR, Bool.xor_assoc]
  rw [hint_xor, hFX]
  have hL_and :
      (if h : 0 < i₁.val then sx && z (bgkTrackQubit N t ⟨2 * i₁.val - 1,
          by have := i₁.isLt; omega⟩)
        else false) =
      (sx && if h : 0 < i₁.val then z (bgkTrackQubit N t ⟨2 * i₁.val - 1,
          by have := i₁.isLt; omega⟩)
        else false) := by split_ifs <;> simp
  have hR_and : (if h : i₂.val + 1 < N then sx && z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
      else false) =
      (sx && if h : i₂.val + 1 < N then z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
        else false) := by split_ifs <;> simp
  rw [hL_and, hR_and]
  generalize
    (if h : 0 < i₁.val then z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by have := i₁.isLt; omega⟩)
      else false) = bL
  generalize
    (if h : i₂.val + 1 < N then z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩) else false) = bR
  generalize Cslib.parityOn sIntE (fun w => z (bgkTrackQubit N t w)) = bE
  generalize bgkFrameZ N i₁ i₂ t z = bZ
  generalize
    (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^ x (bgkTrackQubit N t (bgkSitePos N i₂))) = bX
  cases sx <;> cases sz <;> cases bL <;> cases bR <;> cases bE <;> cases bZ <;> cases bX <;> rfl

/-- Every rejected outcome `z` (`bgkAccepts N i₁ i₂ r c z = false`) has exact amplitude `0`
under `bgkCircuit N (bgkInputTag N i₁ i₂ r c)`. -/
private theorem bgkCircuit_run_eq_zero_of_not_accepts (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) {z : Fin (bgkQubits N) → Bool} (hrej : bgkAccepts N i₁ i₂ r c z = false) :
    (Circuit.run (bgkCircuit N (bgkInputTag N i₁ i₂ r c)) (fun _ => false)).ofLp z = 0 := by
  classical
  -- Split `bgkCircuit = (L1 ++ L2 ++ L3) ++ L4` and reorder `L4` via `bgkLayer4_perm`
  have hflat : bgkCircuit N (bgkInputTag N i₁ i₂ r c) =
      (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N) ++ bgkLayer4 N (bgkInputTag N i₁ i₂ r c) := by
    simp [bgkCircuit, bgkLayeredCircuit, List.flatten, List.append_assoc]
  rw [Circuit.run, hflat, Circuit.eval_append]
  set ψ₃ := Circuit.eval (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N) (ket (fun _ => false))
  rw [eval_perm_of_disjoint (bgkLayer4_perm N hlt r c)
    (bgkLayeredCircuit_disjoint N (bgkInputTag N i₁ i₂ r c)
      (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)) (by simp [bgkLayeredCircuit])) ψ₃]
  rw [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  -- Evaluate `colGate c` at `i₂`, `rowGate r` at `i₁`, and `eval_hadamard_list` on internal wires
  let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
  let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
  let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
  let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
  have huv00 : u₀ ≠ v₀ := fun h => hlt.ne (Fin.ext (by
    have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega))
  have huv01 : u₀ ≠ v₁ := fun h => absurd (bgkTrackQubit_inj h).1 (by decide)
  have huv10 : u₁ ≠ v₀ := fun h => absurd (bgkTrackQubit_inj h).1 (by decide)
  have huv11 : u₁ ≠ v₁ := fun h => hlt.ne (Fin.ext (by
    have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega))
  rw [eval_place2 v₀ v₁ (bgkTrackQubit_ne_track N (bgkSitePos N i₂)) (colGate c)]
  have hrow_step : ∀ b₀ b₁ : Bool,
      ((place2 u₀ u₁ (bgkTrackQubit_ne_track N (bgkSitePos N i₁)) (rowGate r)).eval
        (Circuit.eval ((bgkInternalWires N i₁ i₂).map fun q => place1 q Gate.hadamard) ψ₃)).ofLp
        (Function.update (Function.update z v₀ b₀) v₁ b₁) =
      ∑ a₀ : Bool, ∑ a₁ : Bool,
        (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![a₀, a₁] *
        (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
        ∑ x : Fin (bgkQubits N) → Bool,
          if ∀ q, q ∉ bgkInternalWires N i₁ i₂ →
              x q = Function.update (Function.update
                (Function.update (Function.update z v₀ b₀) v₁ b₁) u₀ a₀) u₁ a₁ q
          then (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
            ((((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) * bgkEdgeSign N x)
          else 0 := by
    intro b₀ b₁
    rw [eval_place2 u₀ u₁ (bgkTrackQubit_ne_track N (bgkSitePos N i₁)) (rowGate r)]
    refine sum_congr rfl fun a₀ _ => sum_congr rfl fun a₁ _ => ?_
    simp only [Function.update_of_ne huv01, Function.update_of_ne huv00,
      Function.update_of_ne huv11, Function.update_of_ne huv10]
    rw [eval_hadamard_list _ (nodup_bgkInternalWires N i₁ i₂)]
    rw [← mul_assoc]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases hcond : ∀ q, q ∉ bgkInternalWires N i₁ i₂ →
        x q = Function.update (Function.update
          (Function.update (Function.update z v₀ b₀) v₁ b₁) u₀ a₀) u₁ a₁ q
    · rw [ite_eq_left hcond, ite_eq_left hcond, eval_layers123]
      congr 1
      refine prod_congr rfl fun q hq => ?_
      have hq' := List.mem_toFinset.1 hq
      have hq_not_end : q ≠ u₀ ∧ q ≠ u₁ ∧ q ≠ v₀ ∧ q ≠ v₁ := by
        simp only [bgkInternalWires, List.mem_flatMap, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hq'
        obtain ⟨w, hw, rfl | rfl⟩ := hq'
        · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega
          · exact absurd (bgkTrackQubit_inj h).1 (by decide)
          · have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega
          · exact absurd (bgkTrackQubit_inj h).1 (by decide)
        · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · exact absurd (bgkTrackQubit_inj h).1 (by decide)
          · have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega
          · exact absurd (bgkTrackQubit_inj h).1 (by decide)
          · have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega
      simp [Function.update_of_ne hq_not_end.1, Function.update_of_ne hq_not_end.2.1,
        Function.update_of_ne hq_not_end.2.2.1, Function.update_of_ne hq_not_end.2.2.2]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  refine (sum_congr rfl fun b₀ _ => sum_congr rfl fun b₁ _ =>
    congrArg _ (hrow_step b₀ b₁)).trans ?_
  -- Collapse the nested sum over `b₀, b₁, a₀, a₁, x` into a single sum over `x` agreeing with `z`
  -- outside `[2 i₁, 2 i₂]`!
  let validX (x : Fin (bgkQubits N) → Bool) : Prop :=
    ∀ (t : Fin 2) (w : Fin (2 * N - 1)), ¬ (2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val) →
      x (bgkTrackQubit N t w) = z (bgkTrackQubit N t w)
  let term (x : Fin (bgkQubits N) → Bool) : ℂ :=
    if validX x then
      (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
      (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
      (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
      bgkEdgeSign N x
    else 0
  have hcollapse :
      (∑ b₀ : Bool, ∑ b₁ : Bool,
        (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![b₀, b₁] *
          ∑ a₀ : Bool, ∑ a₁ : Bool,
            (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![a₀, a₁] *
            (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
            ∑ x : Fin (bgkQubits N) → Bool,
              if ∀ q, q ∉ bgkInternalWires N i₁ i₂ →
                  x q = Function.update (Function.update
                    (Function.update (Function.update z v₀ b₀) v₁ b₁) u₀ a₀) u₁ a₁ q
              then (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
                ((((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) * bgkEdgeSign N x)
              else 0) =
      (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
        (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) *
        ∑ x : Fin (bgkQubits N) → Bool, term x := by
    simp_rw [Finset.mul_sum]
    -- Move `∑ x` to the outside
    have hswap : ∀ f : Bool → Bool → Bool → Bool → (Fin (bgkQubits N) → Bool) → ℂ,
        (∑ b₀, ∑ b₁, ∑ a₀, ∑ a₁, ∑ x, f b₀ b₁ a₀ a₁ x) =
        ∑ x, ∑ b₀, ∑ b₁, ∑ a₀, ∑ a₁, f b₀ b₁ a₀ a₁ x := by
      intro f
      calc (∑ b₀, ∑ b₁, ∑ a₀, ∑ a₁, ∑ x, f b₀ b₁ a₀ a₁ x)
          = ∑ b₀, ∑ b₁, ∑ a₀, ∑ x, ∑ a₁, f b₀ b₁ a₀ a₁ x :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
              sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₀, ∑ b₁, ∑ x, ∑ a₀, ∑ a₁, f b₀ b₁ a₀ a₁ x :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₀, ∑ x, ∑ b₁, ∑ a₀, ∑ a₁, f b₀ b₁ a₀ a₁ x :=
            sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x, ∑ b₀, ∑ b₁, ∑ a₀, ∑ a₁, f b₀ b₁ a₀ a₁ x :=
            Finset.sum_comm
    -- For fixed `x`, only `(b₀, b₁, a₀, a₁) = (x v₀, x v₁, x u₀, x u₁)` survives
    have hpull : ∀ (b₀ b₁ a₀ a₁ : Bool) (x : Fin (bgkQubits N) → Bool),
        (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![b₀, b₁] *
          ((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![a₀, a₁] *
            ((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length *
            if ∀ q, q ∉ bgkInternalWires N i₁ i₂ →
                x q = Function.update (Function.update
                  (Function.update (Function.update z v₀ b₀) v₁ b₁) u₀ a₀) u₁ a₁ q
            then (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
              (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N) * bgkEdgeSign N x)
            else 0) =
        if validX x ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁ then
          (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
            (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) *
            ((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
             (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
             (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
             bgkEdgeSign N x)
        else 0 := by
      intro b₀ b₁ a₀ a₁ x
      have hu01 : u₀ ≠ u₁ := bgkTrackQubit_ne_track N (bgkSitePos N i₁)
      have hv01 : v₀ ≠ v₁ := bgkTrackQubit_ne_track N (bgkSitePos N i₂)
      have hiff : (∀ q, q ∉ bgkInternalWires N i₁ i₂ →
            x q = Function.update (Function.update
              (Function.update (Function.update z v₀ b₀) v₁ b₁) u₀ a₀) u₁ a₁ q) ↔
          (validX x ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁) := by
        have hnot_int : ∀ q ∈ ([u₀, u₁, v₀, v₁] : List _), q ∉ bgkInternalWires N i₁ i₂ := by
          intro q hq hmem
          simp only [bgkInternalWires, List.mem_flatMap, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
          obtain ⟨w, hw, rfl | rfl⟩ := hmem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h | h | h
            · have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega
            · exact absurd (bgkTrackQubit_inj h).1 (by decide)
            · have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega
            · exact absurd (bgkTrackQubit_inj h).1 (by decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h | h | h
            · exact absurd (bgkTrackQubit_inj h).1 (by decide)
            · have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega
            · exact absurd (bgkTrackQubit_inj h).1 (by decide)
            · have := congrArg Fin.val (bgkTrackQubit_inj h).2; simp [bgkSitePos] at this; omega
        constructor
        · intro hall
          refine ⟨fun t w hw => ?_, ?_, ?_, ?_, ?_⟩
          · have hnot : bgkTrackQubit N t w ∉ bgkInternalWires N i₁ i₂ := by
              intro hm
              simp only [bgkInternalWires, List.mem_flatMap, List.mem_filter, List.mem_finRange,
                true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hm
              obtain ⟨w', hw', h | h⟩ := hm <;>
              · have := congrArg Fin.val (bgkTrackQubit_inj h).2; omega
            have hne_end : bgkTrackQubit N t w ≠ u₀ ∧ bgkTrackQubit N t w ≠ u₁ ∧
                bgkTrackQubit N t w ≠ v₀ ∧ bgkTrackQubit N t w ≠ v₁ := by
              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
              · have := congrArg Fin.val (bgkTrackQubit_inj h).2
                simp only [bgkSitePos] at this; omega
            have := hall _ hnot
            simpa [Function.update_of_ne hne_end.1, Function.update_of_ne hne_end.2.1,
              Function.update_of_ne hne_end.2.2.1, Function.update_of_ne hne_end.2.2.2] using this
          · have := hall v₀ (hnot_int v₀ (by simp))
            simpa [Function.update_of_ne huv00.symm, Function.update_of_ne huv10.symm,
              Function.update_of_ne hv01] using this.symm
          · have := hall v₁ (hnot_int v₁ (by simp))
            simpa [Function.update_of_ne huv01.symm, Function.update_of_ne huv11.symm]
              using this.symm
          · have := hall u₀ (hnot_int u₀ (by simp))
            simpa [Function.update_of_ne hu01] using this.symm
          · have := hall u₁ (hnot_int u₁ (by simp))
            simpa using this.symm
        · rintro ⟨hvX, rfl, rfl, rfl, rfl⟩ q hq
          have hdecomp : ∃ (t : Fin 2) (w : Fin (2 * N - 1)), q = bgkTrackQubit N t w := by
            let m := 2 * N - 1
            have hm : 0 < m := by have := i₂.isLt; omega
            have hqlt : q.val < 2 * m := by have := q.isLt; unfold bgkQubits at this; omega
            refine ⟨⟨q.val / m, Nat.div_lt_of_lt_mul (by linarith)⟩,
              ⟨q.val % m, Nat.mod_lt q.val hm⟩, Fin.ext ?_⟩
            simp only [bgkTrackQubit, m]
            linarith [Nat.div_add_mod q.val (2 * N - 1)]
          obtain ⟨t, w, rfl⟩ := hdecomp
          by_cases hw : 2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val
          · have hend : w = bgkSitePos N i₁ ∨ w = bgkSitePos N i₂ := by
              by_contra hnot
              push Not at hnot
              have hlt1 : 2 * i₁.val < w.val := by
                have : w.val ≠ 2 * i₁.val := fun h => hnot.1 (Fin.ext h); omega
              have hlt2 : w.val < 2 * i₂.val := by
                have : w.val ≠ 2 * i₂.val := fun h => hnot.2 (Fin.ext h); omega
              apply hq
              simp only [bgkInternalWires, List.mem_flatMap, List.mem_filter, List.mem_finRange,
                true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨w, ⟨hlt1, hlt2⟩, by fin_cases t <;> simp⟩
            rcases hend with rfl | rfl <;> fin_cases t
            · simp [u₀, u₁, Function.update_of_ne hu01]
            · simp [u₁]
            · simp [v₀, v₁, u₀, u₁, Function.update_of_ne huv00.symm,
                Function.update_of_ne huv10.symm, Function.update_of_ne hv01]
            · simp [v₁, u₀, u₁, Function.update_of_ne huv01.symm, Function.update_of_ne huv11.symm]
          · have hne_end : bgkTrackQubit N t w ≠ u₀ ∧ bgkTrackQubit N t w ≠ u₁ ∧
                bgkTrackQubit N t w ≠ v₀ ∧ bgkTrackQubit N t w ≠ v₁ := by
              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
              · have := congrArg Fin.val (bgkTrackQubit_inj h).2
                simp only [bgkSitePos] at this; omega
            simp only [Function.update_of_ne hne_end.1, Function.update_of_ne hne_end.2.1,
              Function.update_of_ne hne_end.2.2.1, Function.update_of_ne hne_end.2.2.2]
            exact hvX t w hw
      by_cases h : validX x ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
        rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
        ring
      · rw [ite_eq_right (fun h1 => h (hiff.1 h1)), ite_eq_right h]
        ring
    simp_rw [hpull]
    have houter :
        (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ a₀ : Bool, ∑ a₁ : Bool, ∑ x : Fin (bgkQubits N) → Bool,
          if validX x ∧ b₀ = x v₀ ∧ b₁ = x v₁ ∧ a₀ = x u₀ ∧ a₁ = x u₁ then
            (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
              (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) *
              ((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
               (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
               (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) *
               bgkEdgeSign N x)
          else 0) =
        ∑ x : Fin (bgkQubits N) → Bool,
          (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalWires N i₁ i₂).length) *
            (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) * term x := by
      rw [hswap]
      refine sum_congr rfl fun x _ => ?_
      by_cases hv : validX x
      · simp [hv, term, ite_and]
      · simp [hv, term]
    exact houter
  rw [hcollapse]
  -- Apply our involutive basis-flip `φ` on `Fin (bgkQubits N) → Bool` to prove `∑ x, term x = 0`!
  let m := bgkSymp r c
  let mask (q : Fin (bgkQubits N)) : Bool :=
    let L := 2 * N - 1
    if q.val < L then trackFlipBit (2 * i₁.val) (2 * i₂.val) m.1 m.2.1 q.val
    else trackFlipBit (2 * i₁.val) (2 * i₂.val) m.2.2.1 m.2.2.2 (q.val - L)
  let φ : Equiv.Perm (Fin (bgkQubits N) → Bool) :=
    { toFun := fun x q => x q ^^ mask q
      invFun := fun x q => x q ^^ mask q
      left_inv := fun x => by ext q; simp
      right_inv := fun x => by ext q; simp }
  have hmask_track : ∀ (t : Fin 2) (w : Fin (2 * N - 1)),
      mask (bgkTrackQubit N t w) =
        if t = 0 then trackFlipBit (2 * i₁.val) (2 * i₂.val) m.1 m.2.1 w.val
        else trackFlipBit (2 * i₁.val) (2 * i₂.val) m.2.2.1 m.2.2.2 w.val := by
    intro t w
    fin_cases t
    · simp only [mask, bgkTrackQubit, zero_mul, zero_add, w.isLt, ↓reduceIte]
      rfl
    · have hnot : ¬ ((2 * N - 1) + w.val < 2 * N - 1) := by omega
      have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
      simp only [mask, bgkTrackQubit, one_mul, hnot, h10, ↓reduceIte, Nat.add_sub_cancel_left]
  have hterm_neg : ∀ x : Fin (bgkQubits N) → Bool, term (φ x) = -(term x) := by
    intro x
    have hvalid_iff : validX (φ x) ↔ validX x := by
      refine forall₂_congr fun t w => forall_congr' fun hw => ?_
      have hm0 : mask (bgkTrackQubit N t w) = false := by
        rw [hmask_track]
        split_ifs <;> (unfold trackFlipBit; rw [ite_eq_right hw])
      simp [φ, hm0]
    by_cases hv : validX x
    · rw [show term (φ x) = _ from ite_eq_left (hvalid_iff.2 hv),
        show term x = _ from ite_eq_left hv]
      -- Split internal product and `bgkEdgeSign` into track `0` and track `1`
      have hint_prod : ∀ y : Fin (bgkQubits N) → Bool,
          (∏ q ∈ (bgkInternalWires N i₁ i₂).toFinset, (signVal (z q && y q) : ℂ)) =
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 0 w) && y (bgkTrackQubit N 0 w)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 1 w) && y (bgkTrackQubit N 1 w)) : ℂ)) := by
        intro y
        let S₀ : Finset (Fin (bgkQubits N)) :=
          (Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val)).image
            (bgkTrackQubit N 0)
        let S₁ : Finset (Fin (bgkQubits N)) :=
          (Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val)).image
            (bgkTrackQubit N 1)
        have hu : (bgkInternalWires N i₁ i₂).toFinset = S₀ ∪ S₁ := by
          ext q
          simp only [List.mem_toFinset, bgkInternalWires, List.mem_flatMap, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
            or_false, mem_union, S₀, S₁, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨w, hw, rfl | rfl⟩
            · exact Or.inl ⟨w, hw, rfl⟩
            · exact Or.inr ⟨w, hw, rfl⟩
          · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
            · exact ⟨w, hw, Or.inl rfl⟩
            · exact ⟨w, hw, Or.inr rfl⟩
        have hdisj : Disjoint S₀ S₁ := by
          rw [Finset.disjoint_left]; intro q h0 h1
          simp only [S₀, S₁, mem_image] at h0 h1
          obtain ⟨w₀, -, rfl⟩ := h0
          obtain ⟨w₁, -, heq⟩ := h1
          exact absurd (bgkTrackQubit_inj heq).1 (by decide)
        rw [hu, Finset.prod_union hdisj,
          Finset.prod_image (fun _ _ _ _ h => (bgkTrackQubit_inj h).2),
          Finset.prod_image (fun _ _ _ _ h => (bgkTrackQubit_inj h).2)]
      rw [hint_prod (φ x), hint_prod x, bgkEdgeSign, bgkEdgeSign,
        Fin.prod_univ_two, Fin.prod_univ_two]
      have htr0 := track_edge_h_flip N hlt 0 m.1 m.2.1 z x (hv 0)
      have htr1 := track_edge_h_flip N hlt 1 m.2.2.1 m.2.2.2 z x (hv 1)
      have hφt : ∀ (t : Fin 2) (w : Fin (2 * N - 1)),
          φ x (bgkTrackQubit N t w) =
            (x (bgkTrackQubit N t w) ^^
              if t = 0 then trackFlipBit (2 * i₁.val) (2 * i₂.val) m.1 m.2.1 w.val
              else trackFlipBit (2 * i₁.val) (2 * i₂.val) m.2.2.1 m.2.2.2 w.val) :=
        fun t w => by simp [φ, hmask_track t w]
      have hφ0 := fun w => by simpa using hφt 0 w
      have hφ1 := fun w => by simpa using hφt 1 w
      simp_rw [hφ0, hφ1]
      have hφ_site : ∀ (t : Fin 2) (s : Fin N), i₁.val ≤ s.val → s.val ≤ i₂.val →
          φ x (bgkTrackQubit N t (bgkSitePos N s)) =
            (x (bgkTrackQubit N t (bgkSitePos N s)) ^^ if t = 0 then m.1 else m.2.2.1) := by
        intro t s hs1 hs2
        fin_cases t
        · simp [hφ0, bgkSitePos, trackFlipBit, hs1, hs2]
        · simp [hφ1, bgkSitePos, trackFlipBit, hs1, hs2]
      have hφ0_site := fun s hs1 hs2 => by simpa using hφ_site 0 s hs1 hs2
      have hφ1_site := fun s hs1 hs2 => by simpa using hφ_site 1 s hs1 hs2
      have hle : i₁.val ≤ i₂.val := by omega
      rw [hφ0_site i₁ le_rfl hle, hφ1_site i₁ le_rfl hle,
        hφ0_site i₂ hle le_rfl, hφ1_site i₂ hle le_rfl]
      -- Apply local Alice & Bob involution identities and combine all signs
      have hA := rowGate_involution r c (z u₀) (z u₁) (x u₀) (x u₁)
      have hB := colGate_involution r c (z v₀) (z v₁) (x v₀) (x v₁)
      have hySq : ((if m.1 && m.2.1 && m.2.2.1 && m.2.2.2 then (-1 : ℂ) else 1) *
          (if m.1 && m.2.1 && m.2.2.1 && m.2.2.2 then (-1 : ℂ) else 1)) = 1 := by
        split_ifs <;> norm_num
      have hsign_neg :
          (signVal ((m.1 && bgkFrameX N i₁ i₂ 0 z) ^^ (m.2.1 && bgkFrameZ N i₁ i₂ 0 z)) : ℂ) *
          (signVal ((m.2.2.1 && bgkFrameX N i₁ i₂ 1 z) ^^ (m.2.2.2 && bgkFrameZ N i₁ i₂ 1 z)) : ℂ) *
          (signVal (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c) : ℂ) *
          (signVal (Cslib.PCP.TwoProverGame.entry₃
            (z v₀, z v₁, (z v₀ ^^ z v₁) ^^ decide (c = 2)) r) : ℂ) =
          -1 := by
        have hne_s :
            (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c ^^
             Cslib.PCP.TwoProverGame.entry₃ (z v₀, z v₁, (z v₀ ^^ z v₁) ^^ decide (c = 2)) r) ≠
            (((m.1 && bgkFrameX N i₁ i₂ 0 z) ^^ (m.2.1 && bgkFrameZ N i₁ i₂ 0 z)) ^^
             ((m.2.2.1 && bgkFrameX N i₁ i₂ 1 z) ^^ (m.2.2.2 && bgkFrameZ N i₁ i₂ 1 z))) := by
          dsimp only [bgkAccepts, bgkAliceBits, bgkBobBits, bgkSympInner, bgkPauliFrame] at hrej
          exact of_decide_eq_false hrej
        rw [← ofReal_signVal_xor, ← ofReal_signVal_xor, ← ofReal_signVal_xor]
        change (signVal _ : ℂ) = -1
        have hxor_ne : ∀ ea eb s : Bool, (ea ^^ eb) ≠ s → (s ^^ ea ^^ eb) = true := by decide
        rw [hxor_ne _ _ _ hne_s]; simp
      -- Assemble all factors algebraically
      have hrearr : ∀ R C h0 h1 p0 p1 : ℂ,
          R * C * (h0 * h1) * (p0 * p1) = R * C * (p0 * h0) * (p1 * h1) :=
        fun _ _ _ _ _ _ => by ring
      dsimp only at htr0 htr1
      rw [hrearr, htr0, htr1]
      -- Factor out the local `Z` phases `(m.2.1 && x u₀) ^^ (m.2.2.2 && x u₁)` and for `v`
      have hxor_and : ∀ a b c d : Bool,
          (a ^^ (b && (c ^^ d))) = (a ^^ (b && c) ^^ (b && d)) := by decide
      have hsplit0 : (signVal ((m.1 && bgkFrameX N i₁ i₂ 0 z) ^^ (m.2.1 && bgkFrameZ N i₁ i₂ 0 z) ^^
            (m.2.1 && (x u₀ ^^ x v₀))) : ℂ) =
          (signVal ((m.1 && bgkFrameX N i₁ i₂ 0 z) ^^ (m.2.1 && bgkFrameZ N i₁ i₂ 0 z)) : ℂ) *
          (signVal (m.2.1 && x u₀) : ℂ) * (signVal (m.2.1 && x v₀) : ℂ) := by
        rw [← ofReal_signVal_xor, ← ofReal_signVal_xor, hxor_and]
      have hsplit1 :
          (signVal ((m.2.2.1 && bgkFrameX N i₁ i₂ 1 z) ^^ (m.2.2.2 && bgkFrameZ N i₁ i₂ 1 z) ^^
            (m.2.2.2 && (x u₁ ^^ x v₁))) : ℂ) =
          (signVal ((m.2.2.1 && bgkFrameX N i₁ i₂ 1 z) ^^ (m.2.2.2 && bgkFrameZ N i₁ i₂ 1 z)) : ℂ) *
          (signVal (m.2.2.2 && x u₁) : ℂ) * (signVal (m.2.2.2 && x v₁) : ℂ) := by
        rw [← ofReal_signVal_xor, ← ofReal_signVal_xor, hxor_and]
      rw [show bgkTrackQubit N 0 (bgkSitePos N i₁) = u₀ from rfl,
        show bgkTrackQubit N 0 (bgkSitePos N i₂) = v₀ from rfl,
        show bgkTrackQubit N 1 (bgkSitePos N i₁) = u₁ from rfl,
        show bgkTrackQubit N 1 (bgkSitePos N i₂) = v₁ from rfl, hsplit0, hsplit1]
      have hA' : (signVal (m.2.1 && x u₀) : ℂ) * (signVal (m.2.2.2 && x u₁) : ℂ) *
            (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀ ^^ m.1, x u₁ ^^ m.2.2.1] =
          (if m.1 && m.2.1 && m.2.2.1 && m.2.2.2 then (-1 : ℂ) else 1) *
            (signVal (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c) : ℂ) *
            (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] := by
        simpa [ofReal_signVal_xor, m] using hA
      have hB' : (signVal (m.2.1 && x v₀) : ℂ) * (signVal (m.2.2.2 && x v₁) : ℂ) *
            (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀ ^^ m.1, x v₁ ^^ m.2.2.1] =
          (if m.1 && m.2.1 && m.2.2.1 && m.2.2.2 then (-1 : ℂ) else 1) *
            (signVal (Cslib.PCP.TwoProverGame.entry₃
              (z v₀, z v₁, (z v₀ ^^ z v₁) ^^ decide (c = 2)) r) : ℂ) *
            (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] := by
        simpa [ofReal_signVal_xor, m] using hB
      linear_combination
        ((signVal ((m.1 && bgkFrameX N i₁ i₂ 0 z) ^^ (m.2.1 && bgkFrameZ N i₁ i₂ 0 z)) : ℂ) *
          (signVal ((m.2.2.1 && bgkFrameX N i₁ i₂ 1 z) ^^ (m.2.2.2 && bgkFrameZ N i₁ i₂ 1 z)) : ℂ) *
          (signVal (m.2.1 && x v₀) : ℂ) * (signVal (m.2.2.2 && x v₁) : ℂ) *
          (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀ ^^ m.1, x v₁ ^^ m.2.2.1] *
          (∏ j : Fin (N - 1),
            (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
            (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 0 ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 0 w) && x (bgkTrackQubit N 0 w)) : ℂ)) *
          (∏ j : Fin (N - 1),
            (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
            (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 1 ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 1 w) && x (bgkTrackQubit N 1 w)) : ℂ))) * hA' +
        ((signVal ((m.1 && bgkFrameX N i₁ i₂ 0 z) ^^ (m.2.1 && bgkFrameZ N i₁ i₂ 0 z)) : ℂ) *
          (signVal ((m.2.2.1 && bgkFrameX N i₁ i₂ 1 z) ^^ (m.2.2.2 && bgkFrameZ N i₁ i₂ 1 z)) : ℂ) *
          (if m.1 && m.2.1 && m.2.2.1 && m.2.2.2 then (-1 : ℂ) else 1) *
          (signVal (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c) : ℂ) *
          (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
          (∏ j : Fin (N - 1),
            (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
            (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 0 ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 0 w) && x (bgkTrackQubit N 0 w)) : ℂ)) *
          (∏ j : Fin (N - 1),
            (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
            (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 1 ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 1 w) && x (bgkTrackQubit N 1 w)) : ℂ))) * hB' +
        ((signVal ((m.1 && bgkFrameX N i₁ i₂ 0 z) ^^ (m.2.1 && bgkFrameZ N i₁ i₂ 0 z)) : ℂ) *
          (signVal ((m.2.2.1 && bgkFrameX N i₁ i₂ 1 z) ^^ (m.2.2.2 && bgkFrameZ N i₁ i₂ 1 z)) : ℂ) *
          (signVal (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c) : ℂ) *
          (signVal (Cslib.PCP.TwoProverGame.entry₃
            (z v₀, z v₁, (z v₀ ^^ z v₁) ^^ decide (c = 2)) r) : ℂ) *
          (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
          (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
          (∏ j : Fin (N - 1),
            (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
            (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 0 ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 0 w) && x (bgkTrackQubit N 0 w)) : ℂ)) *
          (∏ j : Fin (N - 1),
            (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
            (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 1 ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 1 w) && x (bgkTrackQubit N 1 w)) : ℂ))) * hySq +
        ((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
          (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
          (∏ j : Fin (N - 1),
            (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
            (signVal (x (bgkTrackQubit N 0 ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 0 ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 0 w) && x (bgkTrackQubit N 0 w)) : ℂ)) *
          (∏ j : Fin (N - 1),
            (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) : ℂ) *
            (signVal (x (bgkTrackQubit N 1 ⟨2 * j.val + 1, by have := j.isLt; omega⟩) &&
              x (bgkTrackQubit N 1 ⟨2 * j.val + 2, by have := j.isLt; omega⟩)) : ℂ)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
              2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
            (signVal (z (bgkTrackQubit N 1 w) && x (bgkTrackQubit N 1 w)) : ℂ))) * hsign_neg
    · rw [show term (φ x) = 0 from ite_eq_right (fun h => hv (hvalid_iff.1 h)),
        show term x = 0 from ite_eq_right hv, neg_zero]
  have hsum_zero : ∑ x : Fin (bgkQubits N) → Bool, term x = 0 := by
    have heq : ∑ x : Fin (bgkQubits N) → Bool, term x =
        -(∑ x : Fin (bgkQubits N) → Bool, term x) := by
      calc ∑ x, term x = ∑ x, term (φ x) := (Equiv.sum_comp φ term).symm
        _ = ∑ x, -(term x) := sum_congr rfl fun x _ => hterm_neg x
        _ = -(∑ x, term x) := Finset.sum_neg_distrib term
    have h2 : (2 : ℂ) * ∑ x, term x = 0 := by linear_combination heq
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  rw [hsum_zero, mul_zero]

/-- **Exact probability-`1` quantum success (`QNC⁰` upper bound)**: following the 1D Magic Square
protocol of [BravyiGossetKonigTomamichel2020], §II (see `## Relation to the source`), on every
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
private def bgkValidPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2

/-- Uniform average winning probability of a classical function `C` over all valid inputs
`(i₁ < i₂, r, c) ∈ bgkValidPairs N × Fin 3 × Fin 3`. -/
noncomputable def bgkAvgWin (N : ℕ)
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
      ((s ×ˢ s).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        have h := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 h.1).2, (mem_product.1 h.1).1⟩, h.2⟩)
      (fun p₁ _ p₂ _ h => by rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨c, d⟩; simp_all)
      (fun p hp => by
        have h := mem_filter.1 hp
        exact ⟨(p.2, p.1), mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 h.1).2,
          (mem_product.1 h.1).1⟩, h.2⟩, by simp⟩)
  have hoff : s.offDiag = ((s ×ˢ s).filter fun p => p.1 < p.2) ∪
      ((s ×ˢ s).filter fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr ⟨⟨ha, hb⟩, h⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
      · exact ⟨ha, hb, ne_of_lt h⟩
      · exact ⟨ha, hb, ne_of_gt h⟩
  have hdisj : Disjoint ((s ×ˢ s).filter fun p => p.1 < p.2)
      ((s ×ˢ s).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    exact lt_asymm (mem_filter.1 h1).2 (mem_filter.1 h2).2
  have hc := congrArg Finset.card hoff
  rw [Finset.card_union_of_disjoint hdisj, hgt, Finset.offDiag_card] at hc
  have hsq : s.card * s.card - s.card = s.card * (s.card - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

/-- Cardinality of `bgkValidPairs N` is `N.choose 2`. -/
private theorem card_bgkValidPairs (N : ℕ) :
    2 * (bgkValidPairs N).card = N * (N - 1) := by
  have h : bgkValidPairs N =
      ((Finset.univ : Finset (Fin N)) ×ˢ Finset.univ).filter fun p => p.1 < p.2 := by
    ext p; simp [bgkValidPairs]
  rw [h, two_mul_card_lt_pairs]
  simp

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
  -- Decompose every output bit `w` as `zA(r, w) ⊕ zB(c, w)` using `hunc`:
  --   if `i₁ ∈ cone w` (so `i₂ ∉ cone w`): depends only on `r` (evaluate at `c = 0`)
  --   else (`i₁ ∉ cone w`): depends only on `c` (evaluate at `r = 0`)
  let zA (r : Fin 3) (w : Fin (bgkQubits N)) : Bool :=
    if i₁ ∈ cone w then C (bgkInputTag N i₁ i₂ r 0) w else false
  let zB (c : Fin 3) (w : Fin (bgkQubits N)) : Bool :=
    if i₁ ∈ cone w then false else C (bgkInputTag N i₁ i₂ 0 c) w
  have hz_split : ∀ (r c : Fin 3) (w : Fin (bgkQubits N)),
      C (bgkInputTag N i₁ i₂ r c) w = (zA r w ^^ zB c w) := by
    intro r c w
    by_cases hi1 : i₁ ∈ cone w
    · have hi2 : i₂ ∉ cone w := fun h2 => hunc w ⟨hi1, h2⟩
      simp only [zA, zB, hi1, ↓reduceIte, Bool.xor_false]
      refine hdep w fun s hs => ?_
      have hs2 : s ≠ i₂ := fun h => hi2 (h ▸ hs)
      simp [bgkInputTag, hs2]
    · simp only [zA, zB, hi1, ↓reduceIte, Bool.false_xor]
      refine hdep w fun s hs => ?_
      have hs1 : s ≠ i₁ := fun h => hi1 (h ▸ hs)
      simp [bgkInputTag, hs1]
  -- Pauli frame decomposes additively as `fA(r) ⊕ fB(c)`
  have hframeX : ∀ (r c : Fin 3) (t : Fin 2),
      bgkFrameX N i₁ i₂ t (C (bgkInputTag N i₁ i₂ r c)) =
        (bgkFrameX N i₁ i₂ t (zA r) ^^ bgkFrameX N i₁ i₂ t (zB c)) := by
    intro r c t
    unfold bgkFrameX
    rw [← Cslib.parityOn_add]
    exact Cslib.parityOn_congr fun w _ => (hz_split r c _).trans (Bool.add_eq_xor _ _).symm
  have hframeZ : ∀ (r c : Fin 3) (t : Fin 2),
      bgkFrameZ N i₁ i₂ t (C (bgkInputTag N i₁ i₂ r c)) =
        (bgkFrameZ N i₁ i₂ t (zA r) ^^ bgkFrameZ N i₁ i₂ t (zB c)) := by
    intro r c t
    unfold bgkFrameZ
    rw [← Cslib.parityOn_add]
    exact Cslib.parityOn_congr fun w _ => (hz_split r c _).trans (Bool.add_eq_xor _ _).symm
  have hsymp_split : ∀ r c : Fin 3,
      bgkSympInner r c (bgkPauliFrame N i₁ i₂ (C (bgkInputTag N i₁ i₂ r c))) =
        (bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zA r)) ^^
         bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zB c))) := by
    intro r c
    simp only [bgkSympInner, bgkPauliFrame, hframeX, hframeZ, Bool.and_xor_distrib_left]
    simp only [← Bool.add_eq_xor]
    ring
  -- Alice's bits depend only on `r` and Bob's bits depend only on `c`
  have hA_indep : ∀ r c : Fin 3,
      bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r c)) =
        bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r 0)) := by
    intro r c
    have h0 : C (bgkInputTag N i₁ i₂ r c) (bgkTrackQubit N 0 (bgkSitePos N i₁)) =
        C (bgkInputTag N i₁ i₂ r 0) (bgkTrackQubit N 0 (bgkSitePos N i₁)) :=
      hdep _ fun s hs => by
        have hs2 : s ≠ i₂ := fun h => hA0 (h ▸ hs)
        simp [bgkInputTag, hs2]
    have h1 : C (bgkInputTag N i₁ i₂ r c) (bgkTrackQubit N 1 (bgkSitePos N i₁)) =
        C (bgkInputTag N i₁ i₂ r 0) (bgkTrackQubit N 1 (bgkSitePos N i₁)) :=
      hdep _ fun s hs => by
        have hs2 : s ≠ i₂ := fun h => hA1 (h ▸ hs)
        simp [bgkInputTag, hs2]
    simp only [bgkAliceBits, h0, h1]
  have hB_indep : ∀ r c : Fin 3,
      bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ r c)) =
        bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ 0 c)) := by
    intro r c
    have h0 : C (bgkInputTag N i₁ i₂ r c) (bgkTrackQubit N 0 (bgkSitePos N i₂)) =
        C (bgkInputTag N i₁ i₂ 0 c) (bgkTrackQubit N 0 (bgkSitePos N i₂)) :=
      hdep _ fun s hs => by
        have hs1 : s ≠ i₁ := fun h => hB0 (h ▸ hs)
        simp [bgkInputTag, hs1]
    have h1 : C (bgkInputTag N i₁ i₂ r c) (bgkTrackQubit N 1 (bgkSitePos N i₂)) =
        C (bgkInputTag N i₁ i₂ 0 c) (bgkTrackQubit N 1 (bgkSitePos N i₂)) :=
      hdep _ fun s hs => by
        have hs1 : s ≠ i₁ := fun h => hB1 (h ▸ hs)
        simp [bgkInputTag, hs1]
    simp only [bgkBobBits, h0, h1]
  -- Simultaneous parity-normalization flip `χ(r, c) = (r = 2 ∧ c ∈ {0, 1})`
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
  -- Verify `ha r` has even parity `false` and `hb c` has odd parity `true`
  have hxor3_distrib : ∀ a0 a1 a2 s0 s1 s2 c0 c1 c2 : Bool,
      (((a0 ^^ s0 ^^ c0) ^^ (a1 ^^ s1 ^^ c1)) ^^ (a2 ^^ s2 ^^ c2)) =
      ((((a0 ^^ a1) ^^ a2) ^^ ((s0 ^^ s1) ^^ s2)) ^^ ((c0 ^^ c1) ^^ c2)) := by
    decide
  have ha_xor : ∀ r : Fin 3, Cslib.PCP.TwoProverGame.xor₃ (ha r) = false := by
    intro r
    have hsymp := bgkSympInner_row_xor r (bgkPauliFrame N i₁ i₂ (zA r))
    have hchi : ((chi r 0 ^^ chi r 1) ^^ chi r 2) = false := by fin_cases r <;> decide
    simp only [Cslib.PCP.TwoProverGame.xor₃, ha, bgkAliceBits]
    rw [hxor3_distrib, hsymp, hchi]
    simp
  have hb_xor : ∀ c : Fin 3, Cslib.PCP.TwoProverGame.xor₃ (hb c) = true := by
    intro c
    have hsymp := bgkSympInner_col_xor c (bgkPauliFrame N i₁ i₂ (zB c))
    have hchi : ((chi 0 c ^^ chi 1 c) ^^ chi 2 c) = !decide (c = 2) := by fin_cases c <;> decide
    simp only [Cslib.PCP.TwoProverGame.xor₃, hb, bgkBobBits]
    rw [hxor3_distrib, hsymp, hchi]
    cases C (bgkInputTag N i₁ i₂ 0 c) (bgkTrackQubit N 0 (bgkSitePos N i₂)) <;>
      cases C (bgkInputTag N i₁ i₂ 0 c) (bgkTrackQubit N 1 (bgkSitePos N i₂)) <;>
      cases decide (c = 2) <;> rfl
  -- Every question `(r, c)` accepted by `C` is accepted by `Cslib.PCP.TwoProverGame.magicSquare`
  have hred : ∀ r c : Fin 3,
      bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true →
      Cslib.PCP.TwoProverGame.magicSquare.accepts r c (ha r) (hb c) := by
    intro r c hacc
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
    generalize Cslib.PCP.TwoProverGame.entry₃
      (bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r 0))) c = av at hacc ⊢
    generalize Cslib.PCP.TwoProverGame.entry₃
      (bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ 0 c))) r = bv at hacc ⊢
    generalize bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zA r)) = sa at hacc ⊢
    generalize bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zB c)) = sb at hacc ⊢
    cases av <;> cases bv <;> cases sa <;> cases sb <;> cases chi r c <;> simp_all
  -- Apply `Cslib.PCP.TwoProverGame.exists_not_accepts_magicSquare` (`MagicSquare.lean`)!
  obtain ⟨r₀, c₀, hfail⟩ := Cslib.PCP.TwoProverGame.exists_not_accepts_magicSquare ha hb
  have hnotmem : (r₀, c₀) ∉ Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
      bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true) := by
    intro hmem
    exact hfail (hred r₀ c₀ (mem_filter.1 hmem).2)
  have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true) ⊆
      Finset.univ.erase (r₀, c₀) :=
    Finset.subset_erase.2 ⟨Finset.subset_univ _, hnotmem⟩
  calc (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
          bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true).card
      ≤ (Finset.univ.erase (r₀, c₀)).card := Finset.card_le_card hsub
    _ = 8 := by simp

/-- **Unconditional bounded light-cone average-case lower bound**: following the 1D light-cone
reduction to the magic square game of [BravyiGossetKonigTomamichel2020], §II (see
`## Relation to the source`), any deterministic classical function `C` of light-cone size at most
`L` achieves uniform average winning probability at most `8 / 9 + 4 * L ^ 2 / (9 * (N - 1))` for
all `N ≥ 2`. -/
theorem bgk_lightCone_avg_win_le {N L : ℕ} (hN : 2 ≤ N)
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)} (hC : HasLightCone L C) :
    bgkAvgWin N C ≤ 8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
  classical
  obtain ⟨cone, hcard, hdep⟩ := hC
  let isBad (p : Fin N × Fin N) : Prop :=
    (∃ w, p.1 ∈ cone w ∧ p.2 ∈ cone w) ∨
    p.2 ∈ cone (bgkTrackQubit N 0 (bgkSitePos N p.1)) ∨
    p.2 ∈ cone (bgkTrackQubit N 1 (bgkSitePos N p.1)) ∨
    p.1 ∈ cone (bgkTrackQubit N 0 (bgkSitePos N p.2)) ∨
    p.1 ∈ cone (bgkTrackQubit N 1 (bgkSitePos N p.2))
  let badPairs : Finset (Fin N × Fin N) := (bgkValidPairs N).filter isBad
  -- Count bad pairs: `badPairs.card ≤ 2 * N * L ^ 2`
  have hbad_bound : badPairs.card ≤ 2 * N * L ^ 2 := by
    let ordPair (s j : Fin N) : Fin N × Fin N := if s < j then (s, j) else (j, s)
    let bad1 : Finset (Fin N × Fin N) :=
      Finset.univ.biUnion fun w : Fin (bgkQubits N) =>
        (cone w ×ˢ cone w).filter fun p => p.1 < p.2
    let bad2 : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N × Fin 2)).biUnion fun st =>
        (cone (bgkTrackQubit N st.2 (bgkSitePos N st.1))).image (ordPair st.1)
    have hsub : badPairs ⊆ bad1 ∪ bad2 := by
      intro p hp
      have hvp := (mem_filter.1 hp).1
      have hlt : p.1 < p.2 := (mem_filter.1 hvp).2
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
    have h1 : 2 * bad1.card ≤ (bgkQubits N) * (L * (L - 1)) := by
      have hstep : ∀ w : Fin (bgkQubits N),
          2 * ((cone w ×ˢ cone w).filter fun p => p.1 < p.2).card ≤ L * (L - 1) := by
        intro w
        rw [two_mul_card_lt_pairs]
        exact Nat.mul_le_mul (hcard w) (Nat.sub_le_sub_right (hcard w) 1)
      calc 2 * bad1.card
          ≤ 2 * ∑ w : Fin (bgkQubits N), ((cone w ×ˢ cone w).filter fun p => p.1 < p.2).card :=
            Nat.mul_le_mul_left 2 Finset.card_biUnion_le
        _ = ∑ w : Fin (bgkQubits N), 2 * ((cone w ×ˢ cone w).filter fun p => p.1 < p.2).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _w : Fin (bgkQubits N), L * (L - 1) := Finset.sum_le_sum fun w _ => hstep w
        _ = (bgkQubits N) * (L * (L - 1)) := by simp
    have h2 : bad2.card ≤ 2 * N * L := by
      calc bad2.card
          ≤ ∑ st : Fin N × Fin 2,
              ((cone (bgkTrackQubit N st.2 (bgkSitePos N st.1))).image _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _st : Fin N × Fin 2, L := Finset.sum_le_sum fun st _ =>
            Finset.card_image_le.trans (hcard _)
        _ = 2 * N * L := by simp [mul_comm]
    have hQ : bgkQubits N ≤ 4 * N := by unfold bgkQubits; omega
    have h1' : 2 * bad1.card ≤ 4 * N * (L * (L - 1)) :=
      h1.trans (Nat.mul_le_mul_right _ hQ)
    have h2' : 2 * bad2.card ≤ 4 * N * L := by
      have : 2 * (2 * N * L) = 4 * N * L := by ring
      linarith [h2]
    have htot : 2 * badPairs.card ≤ 4 * N * (L * (L - 1)) + 4 * N * L := by
      have hu : badPairs.card ≤ bad1.card + bad2.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    cases L with
    | zero =>
      simp only [Nat.zero_sub, mul_zero, add_zero] at htot ⊢
      omega
    | succ k =>
      have hsub1 : k + 1 - 1 = k := by omega
      have h4 : 4 * N * ((k + 1) * k) + 4 * N * (k + 1) = 4 * N * (k + 1) ^ 2 := by ring
      rw [hsub1, h4] at htot
      have hdiv : 2 * (2 * N * (k + 1) ^ 2) = 4 * N * (k + 1) ^ 2 := by ring
      omega
  -- Sum accepted `(r, c)` over all pairs in `bgkValidPairs N`: `≤ 9` on bad pairs, `≤ 8` on good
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
      refine sum_congr rfl fun p hp => ?_
      refine Finset.card_bij (fun x _ => x.2)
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
      ∑ p ∈ bgkValidPairs N, (8 + if isBad p then 1 else 0) := by
      refine Finset.sum_le_sum fun p hp => ?_
      by_cases hb : isBad p
      · rw [ite_eq_left hb]
        exact (Finset.card_filter_le _ _).trans (by simp)
      · rw [ite_eq_right hb, add_zero]
        dsimp only [isBad] at hb
        push Not at hb
        exact bgk_good_pair_win_le hdep (fun w hw => hb.1 w hw.1 hw.2)
          hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
    refine hsplit.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.sum_boole]
    exact le_rfl
  -- Convert to rational inequality for `bgkAvgWin N C`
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
    nlinarith [hvpR]
  linarith

/-- **Exact bounded light-cone impossibility**: following [BravyiGossetKonigTomamichel2020], §II
(see `## Relation to the source`), whenever `4 * L ^ 2 + 1 < N`, no deterministic classical
function `C` with light-cone size at most `L` satisfies `bgkAccepts` on all valid inputs. -/
theorem bgk_lightCone_not_exact {N L : ℕ} (hN : 4 * L ^ 2 + 1 < N)
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)} (hC : HasLightCone L C) :
    ∃ (i₁ i₂ : Fin N) (r c : Fin 3), i₁ < i₂ ∧
      bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = false := by
  by_contra h
  push Not at h
  have hall : ∀ x ∈ bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3)),
      bgkAccepts N x.1.1 x.1.2 x.2.1 x.2.2
        (C (bgkInputTag N x.1.1 x.1.2 x.2.1 x.2.2)) = true := by
    rintro ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ hx
    have hlt : i₁ < i₂ := (mem_filter.1 (mem_product.1 hx).1).2
    exact Bool.eq_true_of_not_eq_false (h i₁ i₂ r c hlt)
  have havg1 : bgkAvgWin N C = 1 := by
    unfold bgkAvgWin
    rw [Finset.filter_true_of_mem hall, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    have hvp_pos : (0 : ℝ) < ((bgkValidPairs N).card : ℝ) := by
      have hvp := card_bgkValidPairs N
      have h1 : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
      have h2 : 0 < (bgkValidPairs N).card := by omega
      exact_mod_cast h2
    push_cast
    field_simp
  have hle := bgk_lightCone_avg_win_le (show 2 ≤ N by omega) hC
  rw [havg1] at hle
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
    linarith
  have hlt1 : 4 * (L : ℝ) ^ 2 < (N : ℝ) - 1 := by
    have : (4 * L ^ 2 + 1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hfrac : 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) < 1 / 9 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- **Unconditional mixture bounded light-cone lower bound**: following
[BravyiGossetKonigTomamichel2020], §II (see `## Relation to the source`), any finite probability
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

/-- Block-diagonal controlled gate on `k + m` qubits: reads the `k`-bit control string on wires
`0, …, k - 1` (leaving them unchanged) and applies the unitary `U c : Gate m` to target wires
`k, …, k + m - 1`. -/
private noncomputable def ctrlGate {k m : ℕ} (U : (Fin k → Bool) → Gate m) : Gate (k + m) :=
  ⟨Matrix.of fun y x =>
      if (fun i : Fin k => y ⟨i.val, by omega⟩) = (fun i : Fin k => x ⟨i.val, by omega⟩) then
        (U (fun i : Fin k => x ⟨i.val, by omega⟩) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
          (fun j : Fin m => y ⟨k + j.val, by omega⟩)
          (fun j : Fin m => x ⟨k + j.val, by omega⟩)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv : (Fin (k + m) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) :=
      { toFun := fun z => (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨k + j.val, by omega⟩)
        invFun := fun p i =>
          if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k, by have := i.isLt; omega⟩
        left_inv := fun z => by
          ext i; dsimp; split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun ⟨a, b⟩ => by
          ext i
          · simp [i.isLt]
          · have h : ¬ k + i.val < k := by omega
            simp [h] }
    have hsum : (∑ z : Fin (k + m) → Bool,
        (if (fun i : Fin k => y ⟨i.val, by omega⟩) = (fun i : Fin k => z ⟨i.val, by omega⟩) then
          (U (fun i : Fin k => z ⟨i.val, by omega⟩) : Matrix _ _ ℂ)
            (fun j : Fin m => y ⟨k + j.val, by omega⟩) (fun j : Fin m => z ⟨k + j.val, by omega⟩)
        else 0) *
        star (if (fun i : Fin k => x ⟨i.val, by omega⟩) = (fun i : Fin k => z ⟨i.val,
            by omega⟩) then
          (U (fun i : Fin k => z ⟨i.val, by omega⟩) : Matrix _ _ ℂ)
            (fun j : Fin m => x ⟨k + j.val, by omega⟩) (fun j : Fin m => z ⟨k + j.val, by omega⟩)
        else 0)) =
        ∑ c : Fin k → Bool, ∑ w : Fin m → Bool,
          (if (fun i : Fin k => y ⟨i.val, by omega⟩) = c then
            (U c : Matrix _ _ ℂ) (fun j : Fin m => y ⟨k + j.val, by omega⟩) w
          else 0) *
          star (if (fun i : Fin k => x ⟨i.val, by omega⟩) = c then
            (U c : Matrix _ _ ℂ) (fun j : Fin m => x ⟨k + j.val, by omega⟩) w
          else 0) :=
      (Fintype.sum_equiv eqv _ (fun p =>
        (if (fun i : Fin k => y ⟨i.val, by omega⟩) = p.1 then
          (U p.1 : Matrix _ _ ℂ) (fun j : Fin m => y ⟨k + j.val, by omega⟩) p.2
        else 0) *
        star (if (fun i : Fin k => x ⟨i.val, by omega⟩) = p.1 then
          (U p.1 : Matrix _ _ ℂ) (fun j : Fin m => x ⟨k + j.val, by omega⟩) p.2
        else 0)) (fun _ => rfl)).trans (Fintype.sum_prod_type _)
    rw [hsum]
    set yc : Fin k → Bool := fun i => y ⟨i.val, by omega⟩
    set xc : Fin k → Bool := fun i => x ⟨i.val, by omega⟩
    set yt : Fin m → Bool := fun j => y ⟨k + j.val, by omega⟩
    set xt : Fin m → Bool := fun j => x ⟨k + j.val, by omega⟩
    have hyx_iff : y = x ↔ yc = xc ∧ yt = xt := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hc, ht⟩
        funext i
        by_cases hi : i.val < k
        · exact congrFun hc ⟨i.val, hi⟩
        · have := congrFun ht ⟨i.val - k, by have := i.isLt; omega⟩
          have heq : (⟨k + (i.val - k), by omega⟩ : Fin (k + m)) = i := Fin.ext (by dsimp; omega)
          simpa [yt, xt, heq] using this
    rw [if_congr hyx_iff rfl rfl]
    by_cases hcx : yc = xc
    · rw [Finset.sum_eq_single xc]
      · simp only [hcx, ↓reduceIte, true_and]
        have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (U xc).property) yt) xt
        rw [Matrix.mul_apply, Matrix.one_apply] at hU
        simpa [Matrix.star_apply] using hU
      · intro c _ hne
        simp [hcx, Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right (fun h => hcx h.1)]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases hy : yc = c
      · have hx : xc ≠ c := fun h => hcx (hy.trans h.symm)
        simp [hy, hx]
      · simp [hy]⟩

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
private def bgkCoherentLayer4Wires (N : ℕ) (s : Fin N) : Fin (3 + 2) ↪ Fin (3 * N + bgkQubits N) :=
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
  place2 (bgkInEmb N ⟨3 * s.val, by have := s.isLt; omega⟩)
    (bgkWorkEmb N (bgkTrackQubit N t ⟨2 * s.val + 1, by have := s.isLt; omega⟩))
    (fun h => by
      have hv := congrArg Fin.val h
      simp only [bgkInEmb, bgkWorkEmb, blockEmb_apply_val] at hv
      have := s.isLt; omega)
    (Gate.controlled Gate.hadamard)

/-- Coherent Layer 5 (`t = 0`) and Layer 6 (`t = 1`): controlled-Hadamard (`Gate.controlled
Gate.hadamard`) from input bit `0` of site `s` to the odd-position qubit `(t, 2*s + 1)`. -/
private noncomputable def bgkCoherentOddLayer (N : ℕ) (t : Fin 2) :
    List (PlacedGate (3 * N + bgkQubits N)) :=
  (List.finRange (N - 1)).map (bgkCoherentOddGate N t)

/-- **Single input-independent coherent `QNC⁰` layered circuit**: adapting the 1D Magic Square
protocol of [BravyiGossetKonigTomamichel2020], §II (see `## Relation to the source`) to a fixed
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
    obtain ⟨_, -, rfl⟩ := hg; simp [bgkCoherentOddGate, place2]
  · simp only [bgkCoherentOddLayer, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg; simp [bgkCoherentOddGate, place2]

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
    · have ha := h₁.1 hi; have hb := h₂.1 hj; rw [hv] at ha; exact hne (Fin.ext (by omega))
    · have ha := h₁.1 hi; have hb := h₂.2 (by omega); omega
    · have ha := h₁.2 (by omega); have hb := h₂.1 hj; omega
    · have ha := h₁.2 (by omega); have hb := h₂.2 (by omega)
      rw [hv] at ha; exact hne (Fin.ext (by omega))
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
      [place2 (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
        (bgkTrackQubit_ne_track N (bgkSitePos N s)) (bgkEvenSiteGate (τ s))] := by
  intro y x hx
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
    bgkCoherentLayer4Gate, place2]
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
    (place2 (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
      (bgkTrackQubit_ne_track N (bgkSitePos N s)) (bgkEvenSiteGate (τ s))).wires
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
      (if bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0 then
        [place1 (bgkTrackQubit N t ⟨2 * s.val + 1, by have := s.isLt; omega⟩) Gate.hadamard]
      else []) := by
  let ctrlQ : Fin (3 * N + bgkQubits N) := bgkInEmb N ⟨3 * s.val, by have := s.isLt; omega⟩
  let tgtQ : Fin (bgkQubits N) := bgkTrackQubit N t ⟨2 * s.val + 1, by have := s.isLt; omega⟩
  intro y x hx
  have hctrl_bit : x ctrlQ = bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0 := by
    have hx' := congrFun hx ⟨3 * s.val, by have := s.isLt; omega⟩
    have hbit := bgkEncodeTags_site_bit N τ ⟨s.val, by have := s.isLt; omega⟩ 0
    simpa [ctrlQ, Function.comp, Nat.add_zero] using hx'.trans hbit
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
    bgkCoherentOddGate, place2, Gate.controlled_apply, Function.comp_apply]
  change (if ∀ j, (¬ ∃ i : Fin 2, (![ctrlQ, bgkWorkEmb N tgtQ] : Fin 2 → _) i = j) → y j = x j then
      if y ctrlQ = x ctrlQ then
        if x ctrlQ = true then
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (bgkWorkEmb N tgtQ))
            (fun _ => x (bgkWorkEmb N tgtQ))
        else if y (bgkWorkEmb N tgtQ) = x (bgkWorkEmb N tgtQ) then 1 else 0
      else 0
    else 0) = _
  rw [hctrl_bit]
  have hout_in : ∀ (b : Bool), bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0 = b →
      (∀ j, (¬ ∃ i : Fin 2, (![ctrlQ, bgkWorkEmb N tgtQ] : Fin 2 → _) i = j) → y j = x j) →
      y ctrlQ = b → y ∘ bgkInEmb N = bgkEncodeTags N τ := by
    intro b hbit hout hyc
    funext idx
    by_cases heq : bgkInEmb N idx = ctrlQ
    · have hidx : idx = ⟨3 * s.val, by have := s.isLt; omega⟩ := (bgkInEmb N).injective heq
      have hbit' := bgkEncodeTags_site_bit N τ ⟨s.val, by have := s.isLt; omega⟩ 0
      rw [Function.comp_apply, heq, hyc, hidx]
      simpa [Nat.add_zero, hbit] using hbit'.symm
    · rw [← congrFun hx idx]
      refine hout (bgkInEmb N idx) fun ⟨i, hi⟩ => ?_
      fin_cases i
      · exact heq hi.symm
      · have hv := congrArg Fin.val hi
        dsimp at hv
        rw [bgkWorkEmb_val, bgkInEmb_val] at hv
        have := idx.isLt; omega
  have hout_work :
      (∀ j, (¬ ∃ i : Fin 2, (![ctrlQ, bgkWorkEmb N tgtQ] : Fin 2 → _) i = j) → y j = x j) →
      ∀ q, q ≠ tgtQ → (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q := by
    intro hout q hne
    refine hout (bgkWorkEmb N q) fun ⟨i, hi⟩ => ?_
    fin_cases i
    · have hv := congrArg Fin.val hi
      dsimp [ctrlQ] at hv
      rw [bgkInEmb_val, bgkWorkEmb_val] at hv
      have := s.isLt; omega
    · exact hne ((bgkWorkEmb N).injective hi).symm
  have hyc_of_in : ∀ (b : Bool), bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0 = b →
      y ∘ bgkInEmb N = bgkEncodeTags N τ → y ctrlQ = b := by
    intro b hbit hyin
    have := congrFun hyin ⟨3 * s.val, by have := s.isLt; omega⟩
    have hbit' := bgkEncodeTags_site_bit N τ ⟨s.val, by have := s.isLt; omega⟩ 0
    simpa [ctrlQ, Function.comp, Nat.add_zero, hbit] using this.trans hbit'
  cases hbit : bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0
  · -- Control bit is `false`: identity on work register (`[]`)
    simp only [Bool.false_eq_true, ↓reduceIte, Circuit.matrix_nil, OneMemClass.coe_one,
      Matrix.one_apply]
    have hiff : ((∀ j, (¬ ∃ i : Fin 2, (![ctrlQ, bgkWorkEmb N tgtQ] : Fin 2 → _) i = j) →
          y j = x j) ∧ y ctrlQ = false ∧ y (bgkWorkEmb N tgtQ) = x (bgkWorkEmb N tgtQ)) ↔
        (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧ y ∘ bgkWorkEmb N = x ∘ bgkWorkEmb N) := by
      constructor
      · rintro ⟨hout, hyc, hyt⟩
        refine ⟨hout_in false hbit hout hyc, funext fun q => ?_⟩
        by_cases heq : q = tgtQ
        · subst heq; exact hyt
        · exact hout_work hout q heq
      · rintro ⟨hyin, hyw⟩
        refine ⟨fun j _ => eq_of_agree_in_and_work hx hyin j fun q _ => congrFun hyw q,
          hyc_of_in false hbit hyin, congrFun hyw tgtQ⟩
    rw [← ite_and, ← ite_and, ← ite_and, if_congr (by simpa [and_assoc] using hiff) rfl rfl]
  · -- Control bit is `true`: applies `Gate.hadamard` on `tgtQ`
    simp only [↓reduceIte, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix_apply, place1]
    have hiff : ((∀ j, (¬ ∃ i : Fin 2, (![ctrlQ, bgkWorkEmb N tgtQ] : Fin 2 → _) i = j) →
          y j = x j) ∧ y ctrlQ = true) ↔
        (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧
          ∀ q, (¬ ∃ i : Fin 1, (fun _ => tgtQ) i = q) →
            (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q) := by
      constructor
      · rintro ⟨hout, hyc⟩
        exact ⟨hout_in true hbit hout hyc, fun q hq =>
          hout_work hout q fun heq => hq ⟨0, heq.symm⟩⟩
      · rintro ⟨hyin, hyw⟩
        refine ⟨fun j hj => eq_of_agree_in_and_work hx hyin j fun q hjeq =>
          hyw q fun ⟨_, hi⟩ => hj ⟨1, (congrArg (bgkWorkEmb N) hi).trans hjeq.symm⟩,
          hyc_of_in true hbit hyin⟩
    rw [← ite_and, ← ite_and]
    exact if_congr hiff rfl rfl

/-- Matrix equality between `place2 q₀ q₁ hne (bgkEvenSiteGate tag)` and the even-position gates
of `bgkSiteLayer4`. -/
private theorem place2_evenSiteGate_matrix_eq {m : ℕ} (q₀ q₁ : Fin m) (hne : q₀ ≠ q₁)
    (tag : BGKSiteTag) :
    Circuit.matrix [place2 q₀ q₁ hne (bgkEvenSiteGate tag)] =
      match tag with
      | .off => Circuit.matrix []
      | .path => Circuit.matrix [place1 q₀ Gate.hadamard, place1 q₁ Gate.hadamard]
      | .alice r => Circuit.matrix [place2 q₀ q₁ hne (rowGate r)]
      | .bob c => Circuit.matrix [place2 q₀ q₁ hne (colGate c)] := by
  cases tag with
  | off =>
    apply Subtype.ext
    ext y x
    simp only [bgkEvenSiteGate, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix_apply, place2, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      split_ifs with hout h2
      · exfalso; apply hyx; funext j
        by_cases h0 : j = q₀
        · subst h0; exact congrFun h2 0
        · by_cases h1 : j = q₁
          · subst h1; exact congrFun h2 1
          · refine hout j fun ⟨i, hi⟩ => ?_
            fin_cases i
            · exact h0 hi.symm
            · exact h1 hi.symm
      · rfl
      · rfl
  | path =>
    apply Subtype.ext
    ext y x
    simp only [bgkEvenSiteGate, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply, place1, place2]
    have hprod :
        ((hadamardLeftGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
          (hadamardRightGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))
        ![y q₀, y q₁] ![x q₀, x q₁] =
        ((1 / √2 : ℝ) : ℂ) * (signVal (y q₁ && x q₁) : ℂ) *
          (((1 / √2 : ℝ) : ℂ) * (signVal (y q₀ && x q₀) : ℂ)) := by
      rw [Matrix.mul_apply, sum_fin2_bool]
      simp only [hadamardLeftGate_apply, hadamardRightGate_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      cases y q₀ <;> cases y q₁ <;> cases x q₀ <;> cases x q₁ <;>
        simp [signVal, one_div]
    have hH : ∀ a b : Bool,
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
        ((1 / √2 : ℝ) : ℂ) * (signVal (a && b) : ℂ) := by
      intro a b
      rw [Gate.hadamard_apply]
      cases a <;> cases b <;> simp [signVal, one_div]
    have hy2 : y ∘ (![q₀, q₁] : Fin 2 → Fin m) = ![y q₀, y q₁] :=
      funext fun i => by fin_cases i <;> rfl
    have hx2 : x ∘ (![q₀, q₁] : Fin 2 → Fin m) = ![x q₀, x q₁] :=
      funext fun i => by fin_cases i <;> rfl
    change (if ∀ j, (¬ ∃ i : Fin 2, (![q₀, q₁] : Fin 2 → Fin m) i = j) → y j = x j then
        ((hadamardLeftGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
          (hadamardRightGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))
        (y ∘ (![q₀, q₁] : Fin 2 → Fin m)) (x ∘ (![q₀, q₁] : Fin 2 → Fin m))
      else 0) = _
    rw [hy2, hx2, hprod]
    let z₀ : Fin m → Bool := Function.update x q₀ (y q₀)
    rw [Finset.sum_eq_single z₀]
    · have hiff : (∀ j, (¬ ∃ i : Fin 2, (![q₀, q₁] : Fin 2 → Fin m) i = j) → y j = x j) ↔
          ((∀ j, (¬ ∃ i : Fin 1, (fun _ => q₁) i = j) → y j = z₀ j) ∧
            (∀ j, (¬ ∃ i : Fin 1, (fun _ => q₀) i = j) → z₀ j = x j)) := by
        constructor
        · intro h
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · have hj1 : j ≠ q₁ := fun heq => hj ⟨0, heq.symm⟩
            by_cases hj0 : j = q₀
            · subst hj0; simp [z₀]
            · simp only [z₀, Function.update_of_ne hj0]
              refine h j fun ⟨i, hi⟩ => ?_
              fin_cases i
              · exact hj0 hi.symm
              · exact hj1 hi.symm
          · have hj0 : j ≠ q₀ := fun heq => hj ⟨0, heq.symm⟩
            simp [z₀, Function.update_of_ne hj0]
        · rintro ⟨h1, h0⟩ j hj
          have hj0 : j ≠ q₀ := fun heq => hj ⟨0, heq.symm⟩
          have hj1 : j ≠ q₁ := fun heq => hj ⟨1, heq.symm⟩
          exact (h1 j fun ⟨_, hi⟩ => hj1 hi.symm).trans (h0 j fun ⟨_, hi⟩ => hj0 hi.symm)
      have hz0_q0 : z₀ q₀ = y q₀ := Function.update_self ..
      have hz0_q1 : z₀ q₁ = x q₁ := Function.update_of_ne hne.symm ..
      change _ =
        (if ∀ j, (¬ ∃ i : Fin 1, (fun _ => q₁) i = j) → y j = z₀ j then
            (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => y q₁) (fun _ => z₀ q₁)
          else 0) *
        (if ∀ j, (¬ ∃ i : Fin 1, (fun _ => q₀) i = j) → z₀ j = x j then
            (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => z₀ q₀) (fun _ => x q₀)
          else 0)
      rw [hz0_q0, hz0_q1, hH, hH, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and,
        if_congr hiff rfl rfl]
    · intro z _ hne_z
      split_ifs with h1 h0
      · exfalso; apply hne_z; funext j
        by_cases hj0 : j = q₀
        · rw [hj0]
          simpa [z₀] using (h1 q₀ fun ⟨_, hi⟩ => hne hi.symm).symm
        · simpa [z₀, Function.update_of_ne hj0] using h0 j fun ⟨_, hi⟩ => hj0 hi.symm
      · simp
      · simp
      · simp
    · intro h; exact absurd (mem_univ _) h
  | alice r => rfl
  | bob c => rfl

/-- Layer 4 of `bgkLayeredCircuit N τ` has the exact same unitary matrix as the three-layer
decomposition (all even site gates, then track-0 odd Hadamards, then track-1 odd Hadamards). -/
private theorem bgkLayer4_matrix_eq_split (N : ℕ) (τ : Fin N → BGKSiteTag) :
    let evenC : Circuit (bgkQubits N) :=
      (List.finRange N).flatMap fun s =>
        [place2 (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
          (bgkTrackQubit_ne_track N (bgkSitePos N s)) (bgkEvenSiteGate (τ s))]
    let oddC (t : Fin 2) : Circuit (bgkQubits N) :=
      (List.finRange (N - 1)).flatMap fun s =>
        if bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0 then
          [place1 (bgkTrackQubit N t ⟨2 * s.val + 1, by have := s.isLt; omega⟩) Gate.hadamard]
        else []
    Circuit.matrix (evenC ++ oddC 0 ++ oddC 1) = Circuit.matrix (bgkLayer4 N τ) := by
  intro evenC oddC
  let siteEv (s : Fin N) : Circuit (bgkQubits N) :=
    [place2 (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
      (bgkTrackQubit_ne_track N (bgkSitePos N s)) (bgkEvenSiteGate (τ s))]
  let siteOd (t : Fin 2) (s : Fin N) : Circuit (bgkQubits N) :=
    if hs : s.val + 1 < N then
      if bgkTagEquiv (τ s) 0 then
        [place1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩) Gate.hadamard]
      else []
    else []
  have hsite_eq : ∀ s : Fin N,
      Circuit.matrix (bgkSiteLayer4 N τ s) =
      Circuit.matrix (siteOd 1 s) * Circuit.matrix (siteOd 0 s) * Circuit.matrix (siteEv s) := by
    intro s
    have hev := place2_evenSiteGate_matrix_eq
      (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
      (bgkTrackQubit_ne_track N (bgkSitePos N s)) (τ s)
    dsimp only [bgkSiteLayer4, siteOd, siteEv]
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
  have hcomm_ev_od : ∀ (L₁ L₂ : List (Fin N)) (t : Fin 2),
      Circuit.matrix (L₁.flatMap siteEv) * Circuit.matrix (L₂.flatMap (siteOd t)) =
      Circuit.matrix (L₂.flatMap (siteOd t)) * Circuit.matrix (L₁.flatMap siteEv) := by
    intro L₁ L₂ t
    refine circuit_matrix_comm_of_disjoint fun g₁ hg₁ g₂ hg₂ i j heq => ?_
    simp only [List.mem_flatMap, siteEv, siteOd, List.mem_cons, List.not_mem_nil,
      or_false] at hg₁ hg₂
    obtain ⟨s₁, -, rfl⟩ := hg₁
    obtain ⟨s₂, -, hg₂⟩ := hg₂
    split_ifs at hg₂ with hs₂ hbit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
      subst hg₂
      have hw : ∀ i : Fin 2, ∃ t',
          (place2 (bgkTrackQubit N 0 (bgkSitePos N s₁)) (bgkTrackQubit N 1 (bgkSitePos N s₁))
            (bgkTrackQubit_ne_track N (bgkSitePos N s₁)) (bgkEvenSiteGate (τ s₁))).wires i =
          bgkTrackQubit N t' (bgkSitePos N s₁) := by
        intro i; fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      obtain ⟨t', ht'⟩ := hw i
      rw [ht'] at heq
      have hpos := congrArg Fin.val (bgkTrackQubit_inj heq).2
      dsimp only [bgkSitePos, place1] at hpos
      omega
    · cases hg₂
    · cases hg₂
  have hcomm_od01 : ∀ (L₁ L₂ : List (Fin N)),
      Circuit.matrix (L₁.flatMap (siteOd 0)) * Circuit.matrix (L₂.flatMap (siteOd 1)) =
      Circuit.matrix (L₂.flatMap (siteOd 1)) * Circuit.matrix (L₁.flatMap (siteOd 0)) := by
    intro L₁ L₂
    refine circuit_matrix_comm_of_disjoint fun g₁ hg₁ g₂ hg₂ i j heq => ?_
    simp only [List.mem_flatMap, siteOd] at hg₁ hg₂
    obtain ⟨s₁, -, hg₁⟩ := hg₁
    obtain ⟨s₂, -, hg₂⟩ := hg₂
    split_ifs at hg₁ hg₂
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      subst hg₁; subst hg₂
      exact absurd (bgkTrackQubit_inj heq).1 (by decide)
    all_goals cases hg₁ <;> cases hg₂
  have hflat : ∀ L : List (Fin N),
      Circuit.matrix (L.flatMap (bgkSiteLayer4 N τ)) =
      Circuit.matrix (L.flatMap (siteOd 1)) * Circuit.matrix (L.flatMap (siteOd 0)) *
        Circuit.matrix (L.flatMap siteEv) := by
    intro L
    induction L with
    | nil => simp
    | cons s L ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append,
        ih, hsite_eq s]
      have hc1 : Circuit.matrix (L.flatMap siteEv) * Circuit.matrix (siteOd 1 s) =
          Circuit.matrix (siteOd 1 s) * Circuit.matrix (L.flatMap siteEv) := by
        simpa using hcomm_ev_od L [s] 1
      have hc0 : Circuit.matrix (L.flatMap siteEv) * Circuit.matrix (siteOd 0 s) =
          Circuit.matrix (siteOd 0 s) * Circuit.matrix (L.flatMap siteEv) := by
        simpa using hcomm_ev_od L [s] 0
      have hc01 : Circuit.matrix (L.flatMap (siteOd 0)) * Circuit.matrix (siteOd 1 s) =
          Circuit.matrix (siteOd 1 s) * Circuit.matrix (L.flatMap (siteOd 0)) := by
        simpa using hcomm_od01 L [s]
      calc Circuit.matrix (L.flatMap (siteOd 1)) * Circuit.matrix (L.flatMap (siteOd 0)) *
              Circuit.matrix (L.flatMap siteEv) *
              (Circuit.matrix (siteOd 1 s) * Circuit.matrix (siteOd 0 s) *
                Circuit.matrix (siteEv s))
          = Circuit.matrix (L.flatMap (siteOd 1)) * Circuit.matrix (L.flatMap (siteOd 0)) *
              (Circuit.matrix (L.flatMap siteEv) * Circuit.matrix (siteOd 1 s)) *
              Circuit.matrix (siteOd 0 s) * Circuit.matrix (siteEv s) := by simp [mul_assoc]
        _ = Circuit.matrix (L.flatMap (siteOd 1)) *
              (Circuit.matrix (L.flatMap (siteOd 0)) * Circuit.matrix (siteOd 1 s)) *
              (Circuit.matrix (L.flatMap siteEv) * Circuit.matrix (siteOd 0 s)) *
              Circuit.matrix (siteEv s) := by rw [hc1]; simp [mul_assoc]
        _ = Circuit.matrix (L.flatMap (siteOd 1)) * Circuit.matrix (siteOd 1 s) *
              (Circuit.matrix (L.flatMap (siteOd 0)) * Circuit.matrix (siteOd 0 s)) *
              (Circuit.matrix (L.flatMap siteEv) * Circuit.matrix (siteEv s)) := by
            rw [hc01, hc0]; simp [mul_assoc]
  have hodd_eq : ∀ t : Fin 2, (List.finRange N).flatMap (siteOd t) = oddC t := by
    intro t
    cases N with
    | zero => simp [oddC]
    | succ k =>
      have hfr : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
        rw [List.finRange_succ_last]
      rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      have hlast : siteOd t (Fin.last k) = [] := by
        simp [siteOd, Fin.last]
      rw [hlast, List.append_nil]
      dsimp only [oddC]
      change (List.finRange k).flatMap (fun s => siteOd t s.castSucc) =
        (List.finRange k).flatMap fun s =>
          if bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0 then
            [place1 (bgkTrackQubit (k + 1) t ⟨2 * s.val + 1,
                by have := s.isLt; omega⟩) Gate.hadamard]
          else []
      congr 1; funext s
      have hs : (s.castSucc : Fin (k + 1)) = ⟨s.val, by have := s.isLt; omega⟩ := rfl
      simp [siteOd, hs, s.isLt]
  rw [Circuit.matrix_append, Circuit.matrix_append, bgkLayer4, hflat (List.finRange N),
    hodd_eq 0, hodd_eq 1, mul_assoc]

/-- **Exact probability-`1` quantum success of the single input-independent coherent `QNC⁰`
circuit**: following [BravyiGossetKonigTomamichel2020], §II (see `## Relation to the source`),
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
        [place2 (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
          (bgkTrackQubit_ne_track N (bgkSitePos N s)) (bgkEvenSiteGate (τ s))]) := by
    rw [bgkCoherentLayer4, hmap_flat]
    exact simulatesOn_list_flatMap N (bgkEncodeTags N τ) (List.finRange N) _ _
      fun s _ => simulatesOn_coherentLayer4_gate N τ s
  have hsimOdd : ∀ t : Fin 2, SimulatesOn N (bgkEncodeTags N τ) (bgkCoherentOddLayer N t)
      ((List.finRange (N - 1)).flatMap fun s =>
        if bgkTagEquiv (τ ⟨s.val, by have := s.isLt; omega⟩) 0 then
          [place1 (bgkTrackQubit N t ⟨2 * s.val + 1, by have := s.isLt; omega⟩) Gate.hadamard]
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
Magic Square classical lower bound of [BravyiGossetKonigTomamichel2020], §II (see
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
[BravyiGossetKonigTomamichel2020], §II (see `## Relation to the source`), any canonical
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
following [BravyiGossetKonigTomamichel2020], §II (see `## Relation to the source`), any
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

