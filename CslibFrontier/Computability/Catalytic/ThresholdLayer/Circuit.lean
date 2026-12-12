/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Prime-free `ZMod N` indicator algebra and skip-layer symmetric circuits

This module defines the prime-free indirect-address indicator algebra over `ZMod N` (together with
the 2-state linearity obstruction motivating table addressing) and the depth-bounded skip-layer
symmetric-gate circuit representation `Cslib.Catalytic.SymLayerCircuit`.

## Main definitions

* `Cslib.Catalytic.LeafSource`, `Cslib.Catalytic.LeafSource.eval`: depth-0 input/constant sources.
* `Cslib.Catalytic.SymLayerCircuit`, `Cslib.Catalytic.SymLayerCircuit.evalGateAux`,
  `Cslib.Catalytic.SymLayerCircuit.evalGate`, `Cslib.Catalytic.SymLayerCircuit.childWeight`:
  depth-bounded skip-layer symmetric-gate circuits and their Boolean semantics.

## Main results

* `Cslib.Catalytic.sum_indicator_update_add`, `Cslib.Catalytic.sum_indicator_add_single`:
  prime-free `ZMod N` indirect-address indicator identity cancelling arbitrary initial table `A`
  and arbitrary offset `σ` whenever `m < N`.
* `Cslib.Catalytic.linear_of_two_state_translation`,
  `Cslib.Catalytic.not_two_state_translation_nonadditive`: why 2-state translations over `ZMod N`
  can only compute linear functions of the child sum, motivating indirect table addressing.
* `Cslib.Catalytic.SymLayerCircuit.evalGate_of_depth_zero`,
  `Cslib.Catalytic.SymLayerCircuit.evalGate_of_depth_pos`,
  `Cslib.Catalytic.SymLayerCircuit.childWeight_natCast_eq`: depth-0/positive-depth evaluation and
  `ZMod N` child-weight bridge.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Catalytic

/-! ### Prime-free `ZMod N` indicator algebra -/

/-- For any modulus `N ≥ 2`, `1 ≠ 0` in `ZMod N`. -/
theorem one_ne_zero_zmod {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  exact one_ne_zero

/-- Natural numbers `a, b ≤ m < N` represent the same residue in `ZMod N` iff `a = b`. -/
theorem zmod_natCast_eq_iff_of_le {N m a b : ℕ} (hN : m < N) (ha : a ≤ m) (hb : b ≤ m) :
    (a : ZMod N) = (b : ZMod N) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For `s, a ≤ m < N` and any offset `σ : ZMod N`, `σ + s - a = σ ↔ s = a`. -/
theorem zmod_add_sub_eq_self_iff {N m s a : ℕ} (hN : m < N) (hs : s ≤ m) (ha : a ≤ m)
    (σ : ZMod N) :
    σ + (s : ZMod N) - (a : ZMod N) = σ ↔ s = a := by
  rw [add_sub_assoc, add_eq_left, sub_eq_zero, zmod_natCast_eq_iff_of_le hN hs ha]

/-- **Prime-free indirect-address indicator lemma (`Function.update` form)**: bumping arbitrary
table `A : ZMod N → ZMod N` at arbitrary offset `σ` by `c`, then summing the difference
`A'[σ + s - a] - A[σ + s - a]` over `a ∈ F ⊆ {0, …, m}`, cancels `A` and `σ` identically and
yields `c` if `s ∈ F` and `0` otherwise whenever `m < N` and `s ≤ m`. -/
theorem sum_indicator_update_add {N m : ℕ} (hN : m < N) (F : Finset ℕ) (hF : ∀ a ∈ F, a ≤ m)
    (A : ZMod N → ZMod N) (σ c : ZMod N) {s : ℕ} (hs : s ≤ m) :
    ∑ a ∈ F, (Function.update A σ (A σ + c) (σ + (s : ZMod N) - (a : ZMod N)) -
        A (σ + (s : ZMod N) - (a : ZMod N))) =
      if s ∈ F then c else 0 := by
  have hterm :
      ∀ a ∈ F,
        Function.update A σ (A σ + c) (σ + (s : ZMod N) - (a : ZMod N)) -
            A (σ + (s : ZMod N) - (a : ZMod N)) =
          if a = s then c else 0 := by
    intro a ha
    rw [Function.update_apply]
    by_cases heq : σ + (s : ZMod N) - (a : ZMod N) = σ
    · have hsa : s = a := (zmod_add_sub_eq_self_iff hN hs (hF a ha) σ).mp heq
      rw [heq]
      simp only [hsa.symm, ↓reduceIte, add_sub_cancel_left]
    · have hne : a ≠ s := fun h =>
        heq ((zmod_add_sub_eq_self_iff hN hs (hF a ha) σ).mpr h.symm)
      simp only [heq, hne, ↓reduceIte, sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- **Prime-free indirect-address indicator lemma (`Pi.single` form)**: equivalent formulation
using `A + Pi.single σ 1`. -/
theorem sum_indicator_add_single {N m : ℕ} (hN : m < N) (F : Finset ℕ) (hF : ∀ a ∈ F, a ≤ m)
    (A : ZMod N → ZMod N) (σ : ZMod N) {s : ℕ} (hs : s ≤ m) :
    ∑ a ∈ F, ((A + Pi.single (M := fun _ => ZMod N) σ (1 : ZMod N))
        (σ + (s : ZMod N) - (a : ZMod N)) -
        A (σ + (s : ZMod N) - (a : ZMod N))) =
      if s ∈ F then (1 : ZMod N) else 0 := by
  have hupd : A + Pi.single (M := fun _ => ZMod N) σ (1 : ZMod N) =
      Function.update A σ (A σ + 1) := by
    funext y
    simp only [Pi.add_apply, Pi.single_apply, Function.update_apply]
    split_ifs with h
    · subst h
      rfl
    · rw [add_zero]
  rw [hupd]
  exact sum_indicator_update_add hN F hF A σ 1 hs

/-- **Why 2-state finite differences fail (linearity obstruction)**: if a single function
`G : ZMod N → ZMod N` satisfies `G (u + s) - G u = h s` for all arbitrary offsets `u` and all
`s ≤ m`, then `h` is necessarily linear: `h s = (s : ZMod N) * h 1` for all `s ≤ m`. -/
theorem linear_of_two_state_translation {N m : ℕ} (G : ZMod N → ZMod N) (h : ℕ → ZMod N)
    (hG : ∀ (u : ZMod N) (s : ℕ), s ≤ m → G (u + (s : ZMod N)) - G u = h s) :
    ∀ s ≤ m, h s = (s : ZMod N) * h 1 := by
  intro s hs
  induction s with
  | zero =>
    have h0 := hG 0 0 (Nat.zero_le m)
    simpa using h0.symm
  | succ s ih =>
    have hstep : h (s + 1) = h s + h 1 := by
      have h1 := hG 0 (s + 1) hs
      have h2 := hG 0 s (by omega)
      have h3 := hG (s : ZMod N) 1 (by omega)
      rw [← h1, ← h2, ← h3, zero_add, zero_add, Nat.cast_add, Nat.cast_one]
      abel
    rw [hstep, ih (by omega), Nat.cast_succ]
    ring

/-- Consequently, for `2 ≤ m`, no 2-state translation `G (u + s) - G u` independent of `u` can
compute a function with `h 2 ≠ 2 * h 1` (such as `AND_2` or `OR_2` when `2 ≤ N`). -/
theorem not_two_state_translation_nonadditive {N m : ℕ} (hm : 2 ≤ m)
    (G : ZMod N → ZMod N) (h : ℕ → ZMod N)
    (hG : ∀ (u : ZMod N) (s : ℕ), s ≤ m → G (u + (s : ZMod N)) - G u = h s) :
    h 2 = (2 : ZMod N) * h 1 := by
  simpa using linear_of_two_state_translation G h hG 2 hm

/-! ### Depth-bounded skip-layer symmetric-gate circuits (`SymLayerCircuit`) -/

/-- Source of a depth-0 (leaf) gate in a `SymLayerCircuit`. -/
inductive LeafSource (n : ℕ) where
  /-- Read input bit `i : Fin n`. -/
  | input (i : Fin n)
  /-- Boolean constant `b`. -/
  | const (b : Bool)
  deriving DecidableEq

/-- Evaluate a leaf source on input assignment `x`. -/
@[expose] def LeafSource.eval {n : ℕ} (x : Fin n → Bool) : LeafSource n → Bool
  | .input i => x i
  | .const b => b

/-- A depth-bounded layered (with skip-layer edges permitted) circuit of unbounded-fan-in symmetric
gates. Gates with `gateDepth g = 0` are leaves reading inputs or constants; gates with
`1 ≤ gateDepth g ≤ maxDepth` compute `decide (weight(children) ∈ acceptSet g)` with child
multiplicity preserved by `children g : List (Fin numGates)`. -/
structure SymLayerCircuit where
  /-- Number of Boolean inputs. -/
  numInputs : ℕ
  /-- Total number of gates (leaves and internal gates combined). -/
  numGates : ℕ
  /-- Maximum gate depth (`∀ g, gateDepth g ≤ maxDepth`). -/
  maxDepth : ℕ
  /-- Maximum fan-in across internal gates. -/
  maxFanIn : ℕ
  /-- Depth assignment (`0` for leaves, `1 ≤ gateDepth g ≤ maxDepth` for internal gates). -/
  gateDepth : Fin numGates → ℕ
  /-- Leaf specification (consulted when `gateDepth g = 0`). -/
  leafSpec : Fin numGates → LeafSource numInputs
  /-- Ordered child list (multiplicity counts toward Hamming weight; consulted when
  `1 ≤ gateDepth g`). -/
  children : Fin numGates → List (Fin numGates)
  /-- Accepting Hamming-weight set of each internal gate. -/
  acceptSet : Fin numGates → Finset ℕ
  /-- Every gate has depth at most `maxDepth`. -/
  gateDepth_le : ∀ g, gateDepth g ≤ maxDepth
  /-- Strict DAG discipline: every child of an internal gate has strictly smaller depth
  (skip-layer edges are allowed). -/
  child_depth_lt : ∀ g, 1 ≤ gateDepth g → ∀ h ∈ children g, gateDepth h < gateDepth g
  /-- Fan-in bound for every internal gate. -/
  children_length_le : ∀ g, 1 ≤ gateDepth g → (children g).length ≤ maxFanIn
  /-- Every accepting weight of an internal gate lies in `0 .. (children g).length`. -/
  acceptSet_le : ∀ g, 1 ≤ gateDepth g → ∀ a ∈ acceptSet g, a ≤ (children g).length

namespace SymLayerCircuit

/-- Structural fuel-bounded gate evaluator (reduces cleanly without well-founded recursion
overhead). -/
@[expose] def evalGateAux (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    ℕ → Fin C.numGates → Bool
  | 0, g => (C.leafSpec g).eval x
  | fuel + 1, g =>
    if C.gateDepth g = 0 then (C.leafSpec g).eval x
    else
      let s := ((C.children g).map fun h => if C.evalGateAux x fuel h then 1 else 0).sum
      decide (s ∈ C.acceptSet g)

/-- Direct Boolean semantics of gate `g` in `C` on input `x`. -/
@[expose] def evalGate (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) : Bool :=
  C.evalGateAux x C.maxDepth g

/-- Exact Hamming weight (counting multiplicity) of the children of gate `g` on input `x`. -/
@[expose] def childWeight (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) : ℕ :=
  ((C.children g).map fun h => if C.evalGate x h then 1 else 0).sum

private theorem evalGateAux_eq_of_le (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    ∀ (fuel₁ fuel₂ : ℕ) (g : Fin C.numGates),
      C.gateDepth g ≤ fuel₁ → C.gateDepth g ≤ fuel₂ →
      C.evalGateAux x fuel₁ g = C.evalGateAux x fuel₂ g
  | 0, 0, _, _, _ => rfl
  | 0, fuel₂ + 1, g, h1, _ => by
    have hg : C.gateDepth g = 0 := by omega
    simp [evalGateAux, hg]
  | fuel₁ + 1, 0, g, _, h2 => by
    have hg : C.gateDepth g = 0 := by omega
    simp [evalGateAux, hg]
  | fuel₁ + 1, fuel₂ + 1, g, h1, h2 => by
    simp only [evalGateAux]
    split_ifs with hg
    · rfl
    · congr 1
      have hmap :
          (C.children g).map (fun h => if C.evalGateAux x fuel₁ h then 1 else 0) =
            (C.children g).map (fun h => if C.evalGateAux x fuel₂ h then 1 else 0) := by
        refine List.map_congr_left fun h hh => ?_
        have hlt := C.child_depth_lt g (by omega) h hh
        rw [evalGateAux_eq_of_le C x fuel₁ fuel₂ h (by omega) (by omega)]
      rw [hmap]

theorem evalGate_eq_evalGateAux (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    {fuel : ℕ} {g : Fin C.numGates} (hfuel : C.gateDepth g ≤ fuel) :
    C.evalGate x g = C.evalGateAux x fuel g :=
  evalGateAux_eq_of_le C x C.maxDepth fuel g (C.gateDepth_le g) hfuel

theorem evalGate_of_depth_zero (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    {g : Fin C.numGates} (hg : C.gateDepth g = 0) :
    C.evalGate x g = (C.leafSpec g).eval x := by
  rw [evalGate_eq_evalGateAux C x (fuel := 0) (by omega), evalGateAux]

theorem evalGate_of_depth_pos (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    {g : Fin C.numGates} (hg : 1 ≤ C.gateDepth g) :
    C.evalGate x g = decide (C.childWeight x g ∈ C.acceptSet g) := by
  have hd : C.gateDepth g = (C.gateDepth g - 1) + 1 := by omega
  rw [evalGate_eq_evalGateAux C x (fuel := C.gateDepth g) le_rfl, hd, evalGateAux]
  simp only [show ¬ C.gateDepth g = 0 by omega, ↓reduceIte, childWeight]
  congr 1
  have hmap :
      (C.children g).map (fun h => if C.evalGateAux x (C.gateDepth g - 1) h then 1 else 0) =
        (C.children g).map (fun h => if C.evalGate x h then 1 else 0) := by
    refine List.map_congr_left fun h hh => ?_
    have hlt := C.child_depth_lt g hg h hh
    rw [evalGate_eq_evalGateAux C x (fuel := C.gateDepth g - 1) (by omega)]
  rw [hmap]

private theorem list_sum_ite_one_zero_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.map fun a => if p a then (1 : ℕ) else 0).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem childWeight_le_length (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) : C.childWeight x g ≤ (C.children g).length :=
  list_sum_ite_one_zero_le (C.evalGate x) (C.children g)

theorem childWeight_le_maxFanIn (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    {g : Fin C.numGates} (hg : 1 ≤ C.gateDepth g) : C.childWeight x g ≤ C.maxFanIn :=
  (C.childWeight_le_length x g).trans (C.children_length_le g hg)

theorem childWeight_natCast_eq (C : SymLayerCircuit) (N : ℕ) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) :
    ((C.childWeight x g : ℕ) : ZMod N) =
      ((C.children g).map fun h => BitString.bitVal (ZMod N) (C.evalGate x h)).sum := by
  unfold childWeight
  induction C.children g with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    cases C.evalGate x h <;> simp

end SymLayerCircuit

end Cslib.Catalytic
