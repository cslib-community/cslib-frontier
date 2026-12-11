/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.ThresholdLayer.Circuit
public import CslibFrontier.Computability.Catalytic.TransparentProgram.Basic
import Mathlib.Tactic.Abel

/-!
# Catalytic bank state, oblivious 4-call schedule, and exact layer execution

This module defines the catalytic memory banks (`LayerBankState`), the oblivious 4-call symmetric
layer schedule (`LayerOp`, `layerProg`), the recursive layer executor (`layerExec`), and the
two-pass restoring bank evaluator (`evalTopBank`), together with the main algebraic layer theorem
(`layerExec_eq`) and top-level restoration theorem (`evalTopBank_eq`).

## Main definitions

* `Cslib.Catalytic.LayerBankState`, `Cslib.Catalytic.LayerBankState.addOut`: catalytic memory
  banks over `ZMod N` and top-level output translation.
* `Cslib.Catalytic.LayerOp`, `Cslib.Catalytic.layerProg`, `Cslib.Catalytic.applyLeaves`,
  `Cslib.Catalytic.bumpTbl`, `Cslib.Catalytic.addChildSums`, `Cslib.Catalytic.accumLookup`,
  `Cslib.Catalytic.execLayerOp`, `Cslib.Catalytic.layerExec`, `Cslib.Catalytic.evalTopBank`:
  oblivious 4-call layer schedule, atomic bank updates, recursive layer execution, and abstract
  two-pass bank evaluator.

## Main results

* `Cslib.Catalytic.layerExec_eq`, `Cslib.Catalytic.layerExec_inv`,
  `Cslib.Catalytic.layerExec_top_out_sub`, `Cslib.Catalytic.evalTopBank_eq`: exact functional
  correctness and catalytic-bank restoration for arbitrary initial bank contents whenever
  `C.maxFanIn < N`.
-/

public section

namespace Cslib.Catalytic

/-- Catalytic memory banks for a depth-`d`, `numGates`-gate circuit over `ZMod N`.
For each level `ℓ : Fin (d + 1)` and gate `g : Fin numGates`:
* `out ℓ g` holds the output cell `O_{ℓ, g}`,
* `sum ℓ g` holds the child-sum accumulator cell `S_{ℓ, g}`,
* `tbl ℓ g` holds the indirect-address table `A_{ℓ, g} : ZMod N → ZMod N`. -/
@[ext]
structure LayerBankState (d numGates N : ℕ) where
  /-- Output cell `O_{ℓ, g}` at level `ℓ`, gate `g`. -/
  out : Fin (d + 1) → Fin numGates → ZMod N
  /-- Child-sum accumulator cell `S_{ℓ, g}` at level `ℓ`, gate `g`. -/
  sum : Fin (d + 1) → Fin numGates → ZMod N
  /-- Indirect-address lookup table `A_{ℓ, g}` indexed by `ZMod N`. -/
  tbl : Fin (d + 1) → Fin numGates → ZMod N → ZMod N

namespace LayerBankState

/-- Translate `out ℓ` by `Δ : Fin numGates → ZMod N`, leaving all other levels, all `sum`, and
all `tbl` cells unchanged. -/
@[expose] def addOut {d numGates N : ℕ} (ℓ : Fin (d + 1)) (Δ : Fin numGates → ZMod N)
    (st : LayerBankState d numGates N) : LayerBankState d numGates N where
  out := Function.update st.out ℓ (fun g => st.out ℓ g + Δ g)
  sum := st.sum
  tbl := st.tbl

theorem addOut_addOut {d numGates N : ℕ} (ℓ : Fin (d + 1))
    (Δ₁ Δ₂ : Fin numGates → ZMod N) (st : LayerBankState d numGates N) :
    (st.addOut ℓ Δ₁).addOut ℓ Δ₂ = st.addOut ℓ (fun g => Δ₁ g + Δ₂ g) := by
  ext ℓ' g y
  · simp only [addOut, Function.update_apply]
    split_ifs with h
    · subst h
      dsimp only
      rw [add_assoc]
    · rfl
  · rfl
  · rfl

theorem addOut_zero {d numGates N : ℕ} (ℓ : Fin (d + 1)) (st : LayerBankState d numGates N) :
    st.addOut ℓ (fun _ => 0) = st := by
  ext ℓ' g y
  · simp only [addOut, Function.update_apply, add_zero]
    split_ifs with h
    · subst h
      rfl
    · rfl
  · rfl
  · rfl

end LayerBankState

/-- Atomic operations and child-layer calls in one layer body of the oblivious 4-call schedule. -/
inductive LayerOp where
  /-- Leaf update `L0`: `O_{ℓ, g} += signedOne dir * evalLeaf(g)` for depth-0 gates. -/
  | applyLeaves (dir : Bool)
  /-- Table entry bump `L1`/`L5`: `A_{ℓ, g}[S_{ℓ, g}] += signedOne inc` for active gates. -/
  | bumpTbl (inc : Bool)
  /-- Child-output shift: `S_{ℓ, g} += signedOne add * ∑_{h ∈ ch(g)} O_{ℓ-1, h}` for active
  internal gates. -/
  | addChildSums (add : Bool)
  /-- Indirect lookup accumulation `L3`/`L7`:
  `O_{ℓ, g} += signedOne sign * ∑_{a ∈ F_g} A_{ℓ, g}[S_{ℓ, g} - a]` for active internal gates. -/
  | accumLookup (sign : Bool)
  /-- Recursive call to the immediately lower layer `ℓ - 1` with direction `dir`. -/
  | callChild (dir : Bool)
  deriving DecidableEq

/-- Oblivious syntactic layer program at level `ℓ` with direction `dir`:
independent of `numGates`, `maxFanIn`, `acceptSet`, `x`, and `N`. -/
@[expose] def layerProg : ℕ → Bool → List LayerOp
  | 0, dir => [.applyLeaves dir]
  | _ + 1, dir =>
    [ .applyLeaves dir, .bumpTbl true,
      .addChildSums false, .callChild true, .addChildSums true,
      .accumLookup dir,
      .addChildSums false, .callChild false, .addChildSums true,
      .bumpTbl false,
      .addChildSums false, .callChild true, .addChildSums true,
      .accumLookup (!dir),
      .addChildSums false, .callChild false, .addChildSums true ]

/-- Leaf update `L0` at level `L`: add `signedOne dir * evalLeaf(g)` into `out L g` for every leaf
gate (`gateDepth g = 0`). -/
@[expose] def applyLeaves {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (L : Fin (C.maxDepth + 1)) (dir : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerBankState C.maxDepth C.numGates N :=
  st.addOut L fun g =>
    if C.gateDepth g = 0 then
      signedOne dir * BitString.bitVal (ZMod N) ((C.leafSpec g).eval x)
    else 0

/-- Indirect table bump `L1`/`L5` at level `L`: add `signedOne inc` to `tbl L g (sum L g)` for
every active internal gate (`1 ≤ gateDepth g ≤ L.val`). -/
@[expose] def bumpTbl {N : ℕ} (C : SymLayerCircuit) (L : Fin (C.maxDepth + 1)) (inc : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerBankState C.maxDepth C.numGates N where
  out := st.out
  sum := st.sum
  tbl := Function.update st.tbl L fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
      Function.update (st.tbl L g) (st.sum L g) (st.tbl L g (st.sum L g) + signedOne inc)
    else st.tbl L g

/-- Child-sum shift at level `L` reading outputs from level `Lprev`:
`sum L g += signedOne add * ∑_{h ∈ ch(g)} out Lprev h` for every active internal gate. -/
@[expose] def addChildSums {N : ℕ} (C : SymLayerCircuit) (L Lprev : Fin (C.maxDepth + 1))
    (add : Bool) (st : LayerBankState C.maxDepth C.numGates N) :
    LayerBankState C.maxDepth C.numGates N where
  out := st.out
  sum := Function.update st.sum L fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
      st.sum L g + signedOne add * ((C.children g).map (st.out Lprev)).sum
    else st.sum L g
  tbl := st.tbl

/-- Indirect lookup accumulation `L3`/`L7` at level `L`:
`out L g += signedOne sign * ∑_{a ∈ F_g} tbl L g (sum L g - a)` for every active internal gate. -/
@[expose] def accumLookup {N : ℕ} (C : SymLayerCircuit) (L : Fin (C.maxDepth + 1)) (sign : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerBankState C.maxDepth C.numGates N :=
  st.addOut L fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
      signedOne sign * ∑ a ∈ C.acceptSet g, st.tbl L g (st.sum L g - (a : ZMod N))
    else 0

/-- Execute a single `LayerOp` at level `L = ⟨ℓ + 1, hℓ⟩` with child-layer callback `childCall`. -/
@[expose] def execLayerOp {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (L Lprev : Fin (C.maxDepth + 1))
    (childCall : Bool → LayerBankState C.maxDepth C.numGates N →
      LayerBankState C.maxDepth C.numGates N)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerOp →
    LayerBankState C.maxDepth C.numGates N
  | .applyLeaves dir => applyLeaves C x L dir st
  | .bumpTbl inc => bumpTbl C L inc st
  | .addChildSums add => addChildSums C L Lprev add st
  | .accumLookup sign => accumLookup C L sign st
  | .callChild cdir => childCall cdir st

/-- Recursive execution of the 4-call symmetric-gate layer program `P_ℓ^{dir}` on bank state
`st`. -/
@[expose] def layerExec {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    (ℓ : ℕ) → (hℓ : ℓ ≤ C.maxDepth) → Bool →
    LayerBankState C.maxDepth C.numGates N → LayerBankState C.maxDepth C.numGates N
  | 0, h0, dir, st =>
    applyLeaves C x ⟨0, by omega⟩ dir st
  | ℓ + 1, hℓ, dir, st =>
    let L : Fin (C.maxDepth + 1) := ⟨ℓ + 1, by omega⟩
    let Lprev : Fin (C.maxDepth + 1) := ⟨ℓ, by omega⟩
    (layerProg (ℓ + 1) dir).foldl
      (execLayerOp C x L Lprev (layerExec C x ℓ (by omega))) st

private theorem list_map_add_sum {α R : Type*} [AddCommMonoid R] (l : List α) (f g : α → R) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private theorem list_map_mul_sum {α R : Type*} [Ring R] (l : List α) (c : R) (f : α → R) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- Net effect of one toggle block `S_g -= ∑ O_{ℓ}; P_ℓ^{cdir}; S_g += ∑ O_{ℓ}` at level `ℓ + 1`. -/
private def toggleOut {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (cdir : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerBankState C.maxDepth C.numGates N where
  out := Function.update st.out ⟨ℓ, by omega⟩ fun h =>
    st.out ⟨ℓ, by omega⟩ h +
      if C.gateDepth h ≤ ℓ then signedOne cdir * BitString.bitVal (ZMod N) (C.evalGate x h) else 0
  sum := Function.update st.sum ⟨ℓ + 1, by omega⟩ fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ ℓ + 1 then
      st.sum ⟨ℓ + 1, by omega⟩ g + signedOne cdir * ((C.childWeight x g : ℕ) : ZMod N)
    else st.sum ⟨ℓ + 1, by omega⟩ g
  tbl := st.tbl

private theorem toggle_step_eq {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (cdir : Bool)
    (st : LayerBankState C.maxDepth C.numGates N)
    (hrec : ∀ s, layerExec C x ℓ (by omega) cdir s =
      s.addOut ⟨ℓ, by omega⟩ fun h =>
        if C.gateDepth h ≤ ℓ then
          signedOne cdir * BitString.bitVal (ZMod N) (C.evalGate x h)
        else 0) :
    let L : Fin (C.maxDepth + 1) := ⟨ℓ + 1, by omega⟩
    let Lprev : Fin (C.maxDepth + 1) := ⟨ℓ, by omega⟩
    addChildSums C L Lprev true
      (layerExec C x ℓ (by omega) cdir (addChildSums C L Lprev false st)) =
      toggleOut C x ℓ hℓ cdir st := by
  dsimp only
  rw [hrec]
  ext ℓ' g y
  · rfl
  · simp only [addChildSums, LayerBankState.addOut, toggleOut, Function.update_apply]
    by_cases hL : ℓ' = ⟨ℓ + 1, by omega⟩
    · subst hL
      simp only [↓reduceIte]
      by_cases hact : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ ℓ + 1
      · simp only [hact, and_self, ↓reduceIte]
        have hchild :
            (C.children g).map (fun h =>
                st.out ⟨ℓ, by omega⟩ h +
                  if C.gateDepth h ≤ ℓ then
                    signedOne cdir * BitString.bitVal (ZMod N) (C.evalGate x h)
                  else 0) =
              (C.children g).map (fun h =>
                st.out ⟨ℓ, by omega⟩ h +
                  signedOne cdir * BitString.bitVal (ZMod N) (C.evalGate x h)) := by
          refine List.map_congr_left fun h hh => ?_
          have hlt := C.child_depth_lt g hact.1 h hh
          simp only [show C.gateDepth h ≤ ℓ by omega, ↓reduceIte]
        rw [hchild, list_map_add_sum, list_map_mul_sum, ← C.childWeight_natCast_eq N x g]
        simp only [signedOne_false, signedOne_true, neg_mul, one_mul]
        abel
      · simp only [hact, ↓reduceIte]
    · simp only [hL, ↓reduceIte]
  · rfl

private theorem toggleOut_sum_cancel {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (s : LayerBankState C.maxDepth C.numGates N)
    (Δ : Fin C.numGates → ZMod N) :
    (toggleOut C x ℓ hℓ false ((toggleOut C x ℓ hℓ true s).addOut ⟨ℓ + 1, by omega⟩ Δ)).sum =
      s.sum := by
  ext ℓ' g
  simp only [toggleOut, LayerBankState.addOut, Function.update_apply,
    signedOne_true, signedOne_false, one_mul, neg_mul]
  by_cases hL : ℓ' = ⟨ℓ + 1, by omega⟩
  · subst hL
    simp only [↓reduceIte]
    by_cases hact : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ ℓ + 1
    · simp only [hact, and_self, ↓reduceIte]
      abel
    · simp only [hact, ↓reduceIte]
  · simp only [hL, ↓reduceIte]

private theorem toggleOut_out_cancel {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (s : LayerBankState C.maxDepth C.numGates N)
    (Δ : Fin C.numGates → ZMod N) :
    (toggleOut C x ℓ hℓ false ((toggleOut C x ℓ hℓ true s).addOut ⟨ℓ + 1, by omega⟩ Δ)).out =
      (s.addOut ⟨ℓ + 1, by omega⟩ Δ).out := by
  have hLne : (⟨ℓ + 1, by omega⟩ : Fin (C.maxDepth + 1)) ≠ ⟨ℓ, by omega⟩ := fun h => by
    have := congrArg Fin.val h
    dsimp only at this
    omega
  ext ℓ' g
  simp only [toggleOut, LayerBankState.addOut, Function.update_apply]
  by_cases hp : ℓ' = ⟨ℓ, by omega⟩
  · subst hp
    simp only [↓reduceIte, hLne.symm, signedOne_true, signedOne_false, one_mul, neg_mul]
    split_ifs <;> abel
  · simp only [hp, ↓reduceIte, hLne]

private theorem accumToggle_eq {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (sign : Bool)
    (s : LayerBankState C.maxDepth C.numGates N) :
    let L : Fin (C.maxDepth + 1) := ⟨ℓ + 1, by omega⟩
    toggleOut C x ℓ hℓ false (accumLookup C L sign (toggleOut C x ℓ hℓ true s)) =
      s.addOut L fun g =>
        if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
          signedOne sign *
            ∑ a ∈ C.acceptSet g,
              s.tbl L g (s.sum L g + ((C.childWeight x g : ℕ) : ZMod N) - (a : ZMod N))
        else 0 := by
  dsimp only
  set L : Fin (C.maxDepth + 1) := ⟨ℓ + 1, by omega⟩
  set s' := toggleOut C x ℓ hℓ true s
  set Δ : Fin C.numGates → ZMod N := fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
      signedOne sign * ∑ a ∈ C.acceptSet g, s'.tbl L g (s'.sum L g - (a : ZMod N))
    else 0
  have hΔ : Δ = fun g =>
      if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
        signedOne sign *
          ∑ a ∈ C.acceptSet g,
            s.tbl L g (s.sum L g + ((C.childWeight x g : ℕ) : ZMod N) - (a : ZMod N))
      else 0 := by
    funext g
    dsimp only [Δ]
    split_ifs with hact
    · have hact' : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ ℓ + 1 := hact
      have hsum : s'.sum L g = s.sum L g + ((C.childWeight x g : ℕ) : ZMod N) := by
        simp only [s', toggleOut, L, Function.update_self, hact', and_self, ↓reduceIte,
          signedOne_true, one_mul]
      rw [hsum]
      rfl
    · rfl
  refine LayerBankState.ext ?_ (toggleOut_sum_cancel C x ℓ hℓ s Δ) rfl
  rw [← hΔ]
  exact toggleOut_out_cancel C x ℓ hℓ s Δ

private theorem bumpTbl_cancel_tbl {N : ℕ} (C : SymLayerCircuit)
    (L : Fin (C.maxDepth + 1)) (s : LayerBankState C.maxDepth C.numGates N)
    (Δ : Fin C.numGates → ZMod N) :
    bumpTbl C L false ((bumpTbl C L true s).addOut L Δ) = s.addOut L Δ := by
  refine LayerBankState.ext rfl rfl ?_
  ext ℓ' g y
  simp only [bumpTbl, LayerBankState.addOut, Function.update_apply,
    signedOne_true, signedOne_false]
  by_cases hL : ℓ' = L
  · subst ℓ'
    simp only [↓reduceIte]
    by_cases hact : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val
    · simp only [hact, and_self, ↓reduceIte, Function.update_apply]
      by_cases hy : y = s.sum L g
      · subst hy
        simp only [↓reduceIte]
        abel
      · simp only [hy, ↓reduceIte]
    · simp only [hact, ↓reduceIte]
  · simp only [hL, ↓reduceIte]

/-- **Main algebraic layer theorem**: for any modulus `N` with `C.maxFanIn < N`, any level
`ℓ ≤ C.maxDepth`, any direction `dir : Bool`, any input `x`, and any arbitrary initial catalytic
bank state `st`, `layerExec C x ℓ hℓ dir st` adds
`signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)` to `st.out ⟨ℓ, _⟩ g` for every gate `g`
of depth `≤ ℓ`, and restores every other output cell, every accumulator `sum`, and every lookup
table `tbl` identically. -/
theorem layerExec_eq {N : ℕ} (C : SymLayerCircuit) (hN : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ C.maxDepth) (dir : Bool)
      (st : LayerBankState C.maxDepth C.numGates N),
      layerExec C x ℓ hℓ dir st =
        st.addOut ⟨ℓ, by omega⟩ fun g =>
          if C.gateDepth g ≤ ℓ then
            signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)
          else 0
  | 0, h0, dir, st => by
    simp only [layerExec, applyLeaves]
    congr 1
    funext g
    by_cases hg : C.gateDepth g = 0
    · simp [hg, C.evalGate_of_depth_zero x hg]
    · simp [hg, show ¬ C.gateDepth g ≤ 0 by omega]
  | ℓ + 1, hℓ, dir, st => by
    set L : Fin (C.maxDepth + 1) := ⟨ℓ + 1, by omega⟩
    have ihPlus := layerExec_eq C hN x ℓ (by omega) true
    have ihMinus := layerExec_eq C hN x ℓ (by omega) false
    simp only [layerExec, layerProg, List.foldl_cons, List.foldl_nil, execLayerOp]
    rw [toggle_step_eq C x ℓ hℓ true _ ihPlus,
        toggle_step_eq C x ℓ hℓ false _ ihMinus,
        toggle_step_eq C x ℓ hℓ true _ ihPlus,
        toggle_step_eq C x ℓ hℓ false _ ihMinus,
        accumToggle_eq C x ℓ hℓ dir,
        bumpTbl_cancel_tbl,
        accumToggle_eq C x ℓ hℓ (!dir)]
    simp only [applyLeaves, LayerBankState.addOut_addOut]
    congr 1
    funext g
    by_cases hg0 : C.gateDepth g = 0
    · simp only [hg0, show ¬(1 ≤ 0) by decide, false_and, ↓reduceIte, Nat.zero_le,
        add_zero, C.evalGate_of_depth_zero x hg0]
    · by_cases hgle : C.gateDepth g ≤ ℓ + 1
      · have hact : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val := by
          dsimp only [L]
          omega
        simp only [hg0, hact, and_self, hgle, ↓reduceIte, zero_add, bumpTbl, LayerBankState.addOut,
          Function.update_self, signedOne_true, signedOne_not, neg_mul]
        rw [← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
        have hF : ∀ a ∈ C.acceptSet g, a ≤ C.maxFanIn := fun a ha =>
          (C.acceptSet_le g hact.1 a ha).trans (C.children_length_le g hact.1)
        rw [sum_indicator_update_add hN (C.acceptSet g) hF (st.tbl L g) (st.sum L g) 1
          (C.childWeight_le_maxFanIn x hact.1), C.evalGate_of_depth_pos x hact.1]
        by_cases hmem : C.childWeight x g ∈ C.acceptSet g <;> simp [hmem]
      · simp only [hg0, hgle, and_false, ↓reduceIte, add_zero]

/-- Exact inversion: running `layerExec` with `!dir` after `dir` restores arbitrary catalytic
memory state `st` identically. -/
theorem layerExec_inv {N : ℕ} (C : SymLayerCircuit) (hN : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) (ℓ : ℕ) (hℓ : ℓ ≤ C.maxDepth) (dir : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) :
    layerExec C x ℓ hℓ (!dir) (layerExec C x ℓ hℓ dir st) = st := by
  rw [layerExec_eq C hN x ℓ hℓ dir st, layerExec_eq C hN x ℓ hℓ (!dir),
    LayerBankState.addOut_addOut]
  have hzero :
      (fun g =>
        (if C.gateDepth g ≤ ℓ then
          signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)
        else 0) +
        (if C.gateDepth g ≤ ℓ then
          signedOne (!dir) * BitString.bitVal (ZMod N) (C.evalGate x g)
        else 0)) =
        (fun _ => (0 : ZMod N)) := by
    funext g
    split_ifs <;> simp [signedOne_not]
  rw [hzero, LayerBankState.addOut_zero]

/-- Top-level exact catalytic evaluation on bank state `st`:
1. Save `ρ := st.out top outGate`,
2. Run forward pass `st₁ := layerExec C x C.maxDepth le_rfl true st`,
3. Read output bit `decide (st₁.out top outGate ≠ ρ)`,
4. Run backward pass `layerExec C x C.maxDepth le_rfl false st₁` to restore `st`. -/
@[expose] def evalTopBank {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (outGate : Fin C.numGates) (st : LayerBankState C.maxDepth C.numGates N) :
    Bool × LayerBankState C.maxDepth C.numGates N :=
  let top : Fin (C.maxDepth + 1) := ⟨C.maxDepth, Nat.lt_succ_self _⟩
  let ρ := st.out top outGate
  let st₁ := layerExec C x C.maxDepth le_rfl true st
  (decide (st₁.out top outGate ≠ ρ), layerExec C x C.maxDepth le_rfl false st₁)

/-- Forward-pass top output cell shift equals `BitString.bitVal (ZMod N) (C.evalGate x outGate)`. -/
theorem layerExec_top_out_sub {N : ℕ} (C : SymLayerCircuit) (hN : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates)
    (st : LayerBankState C.maxDepth C.numGates N) :
    let top : Fin (C.maxDepth + 1) := ⟨C.maxDepth, Nat.lt_succ_self _⟩
    (layerExec C x C.maxDepth le_rfl true st).out top outGate - st.out top outGate =
      BitString.bitVal (ZMod N) (C.evalGate x outGate) := by
  dsimp only
  rw [layerExec_eq C hN x C.maxDepth le_rfl true st]
  simp only [LayerBankState.addOut, Function.update_self, C.gateDepth_le outGate, ↓reduceIte,
    signedOne_true, one_mul, add_sub_cancel_left]

/-- **Top-level exact read and restoration theorem**: for any `N` with `2 ≤ N` and
`C.maxFanIn < N`, any input `x`, any gate `outGate`, and arbitrary catalytic bank state `st`,
`evalTopBank C x outGate st` returns `(C.evalGate x outGate, st)`. -/
theorem evalTopBank_eq {N : ℕ} (C : SymLayerCircuit) (hN2 : 2 ≤ N) (hNm : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates)
    (st : LayerBankState C.maxDepth C.numGates N) :
    evalTopBank C x outGate st = (C.evalGate x outGate, st) := by
  unfold evalTopBank
  dsimp only
  refine Prod.ext ?_ (layerExec_inv C hNm x C.maxDepth le_rfl true st)
  rw [layerExec_eq C hNm x C.maxDepth le_rfl true st]
  simp only [LayerBankState.addOut, Function.update_self, C.gateDepth_le outGate, ↓reduceIte,
    signedOne_true, one_mul, ne_eq, add_eq_left]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases C.evalGate x outGate <;> simp [one_ne_zero_zmod hN2]

end Cslib.Catalytic
