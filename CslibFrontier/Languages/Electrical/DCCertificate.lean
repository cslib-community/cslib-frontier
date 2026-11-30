/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.LinearCircuit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Negative certificates for the DC equations of a linear circuit

A netlist's modified nodal equations are `E ż = F z + G u + b` (`Cslib.Electrical.Netlist.mna`,
with the rows `eRows`, `fRows`, `gRows` and `bList`). For a constant input `u₀`, a **DC operating
point** is a constant circuit trajectory (`Netlist.IsTrajectoryOn` with constant potentials and
currents). On a time set with unique derivatives it is exactly a solution of the DC equations

  `F z + G u₀ + b = 0`,

in which a capacitor row says `i = 0` (open) and an inductor row says `v = 0` (short). This module
checks, exactly over `ℚ`, three kinds of certificate that the DC equations are faulty.

* **Contradiction** (`Netlist.checkDCContradiction`): a weight `w_r` per equation (the KCL rows of
  the nodes, then one row per branch) with `wᵀ F = 0` and `wᵀ (G u₀ + b) ≠ 0`. Summing the
  weighted equations gives `0 = wᵀ (G u₀ + b) ≠ 0`, so there is no operating point. The nonzero
  entries of `w` name the equations that clash, for instance the two branch rows of two different
  voltage sources in parallel.
* **Contradiction for all trajectories** (`Netlist.checkTrajectoryContradiction`): in addition
  `wᵀ E = 0`. The weighted sum then involves no derivative, so `wᵀ (G u t + b) = 0` along every
  trajectory at every time `t`; no trajectory ever has the input `u₀`. The two levels differ: a
  current source charging a capacitor has no operating point, but its trajectories (ramps) exist.
* **Ambiguity** (`Netlist.checkDCAmbiguity`): a solution `z` of the DC equations and a direction
  `k` with `F k = 0` that changes a probe's reading (`Cslib.Electrical.Probe`). Then `z + λ k` is
  an operating point for every real `λ`, and the reading takes every real value, as for the
  potential of a node attached only through a capacitor.

Over `ℚ` the first and the third certificate are complete (the finite-dimensional Fredholm
alternative, proved here from Mathlib's separation of a vector from a subspace by a linear
functional): a contradiction vector exists exactly when there is no operating point, and an
ambiguity certificate exists exactly when there is an operating point and two operating points
with different readings. The trajectory-level check is not complete: it finds only the
contradictions that involve no derivative. Its completeness question is milestone 4 of
cslib-community/cslib-frontier#9589, not addressed here.

The certificates are untrusted data. Exact elimination produces them: `w` from a kernel basis of
`Fᵀ` (stacked over `Eᵀ` at the trajectory level), `z` from a solver and `k` from a kernel basis of
`F` (`Cslib.LinearAlgebra.ratKernelBasis`, `Cslib.LinearAlgebra.ratSolve`). A basis is enough: if
no basis vector is accepted, no certificate exists.

## Main definitions

* `Cslib.Electrical.DCAmbiguityCert`: an operating point and a direction.
* `Cslib.Electrical.Netlist.checkDCContradiction`, `Netlist.checkTrajectoryContradiction`,
  `Netlist.checkDCAmbiguity`: the exact checkers, evaluated by the kernel.

## Main results

* `Cslib.Electrical.Netlist.not_isTrajectoryOn_const_of_checkDCContradiction`: an accepted
  contradiction excludes every operating point.
* `Cslib.Electrical.Netlist.IsTrajectoryOn.input_ne_of_checkTrajectoryContradiction`: an accepted
  trajectory-level contradiction excludes the input `u₀` at every time of every trajectory.
* `Cslib.Electrical.Netlist.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity`: under an
  accepted ambiguity certificate, every real number is the probe reading at some operating point.
* `Cslib.Electrical.Netlist.exists_checkDCContradiction_iff`,
  `Netlist.exists_checkDCAmbiguity_iff`: completeness over `ℚ`.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-- A certificate that the DC equations `F z + G u₀ + b = 0` of a netlist do not determine a probe
reading: a solution and a null direction of `F` along which the reading changes. -/
structure DCAmbiguityCert where
  /-- A solution `z` of the DC equations (potentials, then branch currents). -/
  point : List ℚ
  /-- A vector `k` with `F k = 0` whose probe reading is nonzero. -/
  direction : List ℚ

namespace Netlist

variable (c : Netlist)

/-- **Contradiction check for the DC equations** with constant input `u₀`: `wᵀ F = 0` and
`wᵀ (G u₀ + b) ≠ 0`, with one weight per modified nodal equation. -/
@[expose] def checkDCContradiction (u₀ w : List ℚ) : Bool :=
  (rowsMulVec c.size c.size (ListMatrix.transpose c.size c.fRows) w).all (· == 0) &&
    rowDot (w.take c.size) (rowsMulVec c.size c.inputs c.gRows u₀) +
      rowDot (w.take c.size) c.bList != 0

/-- **Trajectory-level contradiction check**: `checkDCContradiction` and, in addition,
`wᵀ E = 0`. -/
@[expose] def checkTrajectoryContradiction (u₀ w : List ℚ) : Bool :=
  c.checkDCContradiction u₀ w &&
    (rowsMulVec c.size c.size (ListMatrix.transpose c.size c.eRows) w).all (· == 0)

/-- **Ambiguity check for the DC equations** with constant input `u₀` and the probe `p`: the
point `z` solves `F z + G u₀ + b = 0`, the direction `k` solves `F k = 0`, and the probe row
`p` has `pᵀ k ≠ 0`. -/
@[expose] def checkDCAmbiguity (u₀ : List ℚ) (p : Probe) (a : DCAmbiguityCert) : Bool :=
  (List.zipWith (· + ·) (List.zipWith (· + ·) (rowsMulVec c.size c.size c.fRows a.point)
      (rowsMulVec c.size c.inputs c.gRows u₀)) c.bList).all (· == 0) &&
    (rowsMulVec c.size c.size c.fRows a.direction).all (· == 0) &&
    (rowsMulVec 1 c.size (c.probeRows [p]) a.direction).headD 0 != 0

end Netlist

/-! ### Exact checks as matrix identities -/

section Rows

private theorem getD_of_lt {l : List ℚ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem all_eq_zero_iff {n : ℕ} {l : List ℚ} (hl : l.length = n) :
    l.all (· == 0) = true ↔ ofList n l = 0 := by
  subst hl
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    funext i
    rw [ofList_apply, getD_of_lt i.is_lt]
    exact h _ (List.getElem_mem _)
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := congrFun h ⟨j, hj⟩
    rwa [ofList_apply, getD_of_lt hj] at this

private theorem length_rowsMulVec (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) :
    (rowsMulVec m n A v).length = m := by
  simp [rowsMulVec]

private theorem ofList_zipWith_add {n : ℕ} {l₁ l₂ : List ℚ} (h₁ : l₁.length = n)
    (h₂ : l₂.length = n) :
    ofList n (List.zipWith (· + ·) l₁ l₂) = ofList n l₁ + ofList n l₂ := by
  funext i
  have hi₁ : i.val < l₁.length := h₁ ▸ i.is_lt
  have hi₂ : i.val < l₂.length := h₂ ▸ i.is_lt
  rw [Pi.add_apply, ofList_apply, ofList_apply, ofList_apply,
    getD_of_lt (by simp; omega), List.getElem_zipWith, getD_of_lt hi₁, getD_of_lt hi₂]

private theorem rowDot_take (n : ℕ) (w v : List ℚ) :
    rowDot (w.take n) v = ofList n w ⬝ᵥ ofList n v := by
  rw [rowDot_eq_sum _ (List.length_take_le _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ofList_apply, List.getD_eq_getElem?_getD, k.is_lt]

private theorem ofList_ofFn {n : ℕ} (v : Fin n → ℚ) : ofList n (List.ofFn v) = v := by
  funext i
  simp [ofList_apply, List.getD_eq_getElem?_getD]

end Rows

namespace Netlist

variable {c : Netlist}

private theorem length_bList : c.bList.length = c.size := by
  simp [bList]

/-- The contradiction check is the matrix condition over `ℚ`. -/
private theorem checkDCContradiction_iff {u₀ w : List ℚ} :
    c.checkDCContradiction u₀ w = true ↔
      ofList c.size w ᵥ* ofLists c.size c.size c.fRows = 0 ∧
        ofList c.size w ⬝ᵥ (ofLists c.size c.inputs c.gRows *ᵥ ofList c.inputs u₀ +
          ofList c.size c.bList) ≠ 0 := by
  rw [checkDCContradiction, Bool.and_eq_true, all_eq_zero_iff (length_rowsMulVec _ _ _ _),
    ofList_rowsMulVec, ofLists_transpose, mulVec_transpose, bne_iff_ne, ne_eq, rowDot_take,
    rowDot_take, ofList_rowsMulVec, dotProduct_add]

private theorem checkTrajectoryContradiction_iff {u₀ w : List ℚ} :
    c.checkTrajectoryContradiction u₀ w = true ↔ c.checkDCContradiction u₀ w = true ∧
      ofList c.size w ᵥ* ofLists c.size c.size c.eRows = 0 := by
  rw [checkTrajectoryContradiction, Bool.and_eq_true, all_eq_zero_iff (length_rowsMulVec _ _ _ _),
    ofList_rowsMulVec, ofLists_transpose, mulVec_transpose]

/-- The ambiguity check is the matrix condition over `ℚ`. -/
private theorem checkDCAmbiguity_iff {u₀ : List ℚ} {p : Probe} {a : DCAmbiguityCert} :
    c.checkDCAmbiguity u₀ p a = true ↔
      ofLists c.size c.size c.fRows *ᵥ ofList c.size a.point +
          ofLists c.size c.inputs c.gRows *ᵥ ofList c.inputs u₀ + ofList c.size c.bList = 0 ∧
        ofLists c.size c.size c.fRows *ᵥ ofList c.size a.direction = 0 ∧
        (ofLists 1 c.size (c.probeRows [p]) *ᵥ ofList c.size a.direction) 0 ≠ 0 := by
  have hz := length_rowsMulVec c.size c.size c.fRows a.point
  have hu := length_rowsMulVec c.size c.inputs c.gRows u₀
  have hzu : (List.zipWith (· + ·) (rowsMulVec c.size c.size c.fRows a.point)
      (rowsMulVec c.size c.inputs c.gRows u₀)).length = c.size := by simp [hz, hu]
  have hp : (rowsMulVec 1 c.size (c.probeRows [p]) a.direction).headD 0 =
      ofList 1 (rowsMulVec 1 c.size (c.probeRows [p]) a.direction) 0 := by
    rw [ofList_apply, List.headD_eq_getD]; rfl
  rw [checkDCAmbiguity, Bool.and_eq_true, Bool.and_eq_true,
    all_eq_zero_iff (n := c.size) (by simp [hzu, length_bList]),
    all_eq_zero_iff (length_rowsMulVec _ _ _ _),
    ofList_zipWith_add hzu length_bList, ofList_zipWith_add hz hu, ofList_rowsMulVec,
    ofList_rowsMulVec, ofList_rowsMulVec, bne_iff_ne, ne_eq, hp, ofList_rowsMulVec, and_assoc]

/-! ### Casting the rational equations to `ℝ` -/

private theorem mna_F : c.mna.F = (ofLists c.size c.size c.fRows).map ((↑) : ℚ → ℝ) := rfl
private theorem mna_E : c.mna.E = (ofLists c.size c.size c.eRows).map ((↑) : ℚ → ℝ) := rfl
private theorem mna_G : c.mna.G = (ofLists c.size c.inputs c.gRows).map ((↑) : ℚ → ℝ) := rfl
private theorem mna_b : c.mna.b = fun r => ((ofList c.size c.bList r : ℚ) : ℝ) := rfl
private theorem realOfList_eq (n : ℕ) (l : List ℚ) :
    realOfList n l = fun i => ((ofList n l i : ℚ) : ℝ) := rfl

private theorem cast_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (v : Fin b → ℚ) :
    A.map ((↑) : ℚ → ℝ) *ᵥ (fun j => (v j : ℝ)) = fun i => ((A *ᵥ v) i : ℝ) := by
  funext i
  simp [mulVec, dotProduct]

private theorem cast_vecMul {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (v : Fin a → ℚ) :
    (fun i => (v i : ℝ)) ᵥ* A.map ((↑) : ℚ → ℝ) = fun j => ((v ᵥ* A) j : ℝ) := by
  funext j
  simp [vecMul, dotProduct]

private theorem cast_dotProduct {n : ℕ} (v w : Fin n → ℚ) :
    (fun i => (v i : ℝ)) ⬝ᵥ (fun i => (w i : ℝ)) = ((v ⬝ᵥ w : ℚ) : ℝ) := by
  simp [dotProduct]

/-- The real DC residual of a rational vector is the cast of the rational residual. -/
private theorem residual_cast (u₀ : List ℚ) (z : Fin c.size → ℚ) :
    c.mna.F *ᵥ (fun j => (z j : ℝ)) + c.mna.G *ᵥ realOfList c.inputs u₀ + c.mna.b =
      fun r => ((ofLists c.size c.size c.fRows *ᵥ z + ofLists c.size c.inputs c.gRows *ᵥ
        ofList c.inputs u₀ + ofList c.size c.bList) r : ℝ) := by
  rw [mna_F, mna_G, mna_b, realOfList_eq, cast_mulVec, cast_mulVec]
  funext r
  simp

/-! ### Operating points -/

/-- A constant trajectory is a solution of the DC equations, on a nonempty time set with unique
derivatives. -/
private theorem residual_eq_zero_of_isTrajectoryOn_const (hc : c.check = true) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hne : s.Nonempty) {u₀ : Fin c.inputs → ℝ}
    {φ₀ : Fin c.nodes → ℝ} {i₀ : Fin c.branches.length → ℝ}
    (h : c.IsTrajectoryOn (fun _ => u₀) (fun _ => φ₀) (fun _ => i₀) s) :
    c.mna.F *ᵥ Fin.append φ₀ i₀ + c.mna.G *ᵥ u₀ + c.mna.b = 0 := by
  obtain ⟨t, ht⟩ := hne
  have h' := (isTrajectoryOn_iff hc hs).1 h t ht
  exact (hs t ht).eq_deriv _ h' (hasDerivWithinAt_const t s _)

/-- A solution of the DC equations is a constant trajectory. -/
private theorem isTrajectoryOn_const_of_residual_eq_zero (hc : c.check = true) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) {u₀ : Fin c.inputs → ℝ} {z : Fin c.size → ℝ}
    (h : c.mna.F *ᵥ z + c.mna.G *ᵥ u₀ + c.mna.b = 0) :
    c.IsTrajectoryOn (fun _ => u₀) (fun _ => fun j => z (Fin.castAdd _ j))
      (fun _ => fun b => z (Fin.natAdd _ b)) s := by
  rw [isTrajectoryOn_iff hc hs]
  intro t _
  simp only [Fin.append_castAdd_natAdd, h]
  exact hasDerivWithinAt_const t s _

/-- A left null vector of `F` annihilates `G u₀ + b` at every solution of the DC equations. -/
private theorem dotProduct_eq_zero {u₀ : Fin c.inputs → ℝ} {z w : Fin c.size → ℝ}
    (hw : w ᵥ* c.mna.F = 0) (h : w ⬝ᵥ (c.mna.F *ᵥ z + c.mna.G *ᵥ u₀ + c.mna.b) = 0) :
    w ⬝ᵥ (c.mna.G *ᵥ u₀ + c.mna.b) = 0 := by
  rwa [add_assoc, dotProduct_add, dotProduct_mulVec, hw, zero_dotProduct, zero_add] at h

/-- An accepted contradiction is violated by every solution of the weighted equation. -/
private theorem false_of_checkDCContradiction {u₀ w : List ℚ}
    (hw : c.checkDCContradiction u₀ w = true) {z : Fin c.size → ℝ}
    (h : realOfList c.size w ⬝ᵥ
      (c.mna.F *ᵥ z + c.mna.G *ᵥ realOfList c.inputs u₀ + c.mna.b) = 0) : False := by
  obtain ⟨hF, hb⟩ := checkDCContradiction_iff.1 hw
  have hF' : realOfList c.size w ᵥ* c.mna.F = 0 := by
    rw [mna_F, realOfList_eq, cast_vecMul, hF]
    funext j
    simp
  have := dotProduct_eq_zero hF' h
  have hcast : c.mna.G *ᵥ realOfList c.inputs u₀ + c.mna.b = fun r =>
      ((ofLists c.size c.inputs c.gRows *ᵥ ofList c.inputs u₀ + ofList c.size c.bList) r : ℝ) := by
    rw [mna_G, mna_b, realOfList_eq, cast_mulVec]
    funext r
    simp
  rw [hcast, realOfList_eq, cast_dotProduct] at this
  exact hb (by exact_mod_cast this)

/-- **No operating point.** If the netlist is well formed and `w` is an accepted contradiction for
the constant input `u₀`, then no constant potentials `φ₀` and currents `i₀` form a circuit
trajectory with input `u₀` on a nonempty time set with unique derivatives (such as `[0, ∞)`). -/
theorem not_isTrajectoryOn_const_of_checkDCContradiction (hc : c.check = true) {u₀ w : List ℚ}
    (hw : c.checkDCContradiction u₀ w = true) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hne : s.Nonempty) (φ₀ : Fin c.nodes → ℝ) (i₀ : Fin c.branches.length → ℝ) :
    ¬ c.IsTrajectoryOn (fun _ => realOfList c.inputs u₀) (fun _ => φ₀) (fun _ => i₀) s := by
  intro h
  refine false_of_checkDCContradiction hw (z := Fin.append φ₀ i₀) ?_
  rw [residual_eq_zero_of_isTrajectoryOn_const hc hs hne h, dotProduct_zero]

/-- **No trajectory with the input `u₀`.** If the netlist is well formed and `w` is an accepted
trajectory-level contradiction for `u₀`, then along every circuit trajectory on a time set with
unique derivatives the input differs from `u₀` at every time. In particular, there is no
trajectory with constant input `u₀` on a nonempty such set, constant or not. -/
theorem IsTrajectoryOn.input_ne_of_checkTrajectoryContradiction (hc : c.check = true)
    {u₀ w : List ℚ} (hw : c.checkTrajectoryContradiction u₀ w = true) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} (h : c.IsTrajectoryOn u φ i s) {t : ℝ} (ht : t ∈ s) :
    u t ≠ realOfList c.inputs u₀ := by
  intro hu
  obtain ⟨hw, hE⟩ := checkTrajectoryContradiction_iff.1 hw
  set wr := realOfList c.size w with hwr
  have hE' : wr ᵥ* c.mna.E = 0 := by
    rw [mna_E, hwr, realOfList_eq, cast_vecMul, hE]
    funext j
    simp
  have hd := (isTrajectoryOn_iff hc hs).1 h t ht
  have hdw : HasDerivWithinAt (fun τ => wr ⬝ᵥ (c.mna.E *ᵥ Fin.append (φ τ) (i τ)))
      (wr ⬝ᵥ (c.mna.F *ᵥ Fin.append (φ t) (i t) + c.mna.G *ᵥ u t + c.mna.b)) s t := by
    simp only [dotProduct]
    exact HasDerivWithinAt.fun_sum fun r _ => (hasDerivWithinAt_pi.1 hd r).const_mul (wr r)
  have hzero : (fun τ => wr ⬝ᵥ (c.mna.E *ᵥ Fin.append (φ τ) (i τ))) = fun _ => 0 := by
    funext τ
    rw [dotProduct_mulVec, hE', zero_dotProduct]
  rw [hzero] at hdw
  refine false_of_checkDCContradiction hw (z := Fin.append (φ t) (i t)) ?_
  rw [← hu]
  exact (hs t ht).eq_deriv _ hdw (hasDerivWithinAt_const t s 0)

/-- **The probe reading is not determined.** If the netlist is well formed and `a` is an accepted
ambiguity certificate for the constant input `u₀` and the probe `p`, then on every time set with
unique derivatives every real number `y` is the reading of `p` at some operating point: constant
potentials `φ₀` and currents `i₀` that form a circuit trajectory with input `u₀`. -/
theorem exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity (hc : c.check = true)
    {u₀ : List ℚ} {p : Probe} {a : DCAmbiguityCert} (ha : c.checkDCAmbiguity u₀ p a = true)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (y : ℝ) :
    ∃ φ₀ i₀, c.IsTrajectoryOn (fun _ => realOfList c.inputs u₀) (fun _ => φ₀) (fun _ => i₀) s ∧
      p.eval φ₀ i₀ = y := by
  obtain ⟨hz, hk, hp⟩ := checkDCAmbiguity_iff.1 ha
  set P := ofLists 1 c.size (c.probeRows [p])
  set zq := ofList c.size a.point
  set kq := ofList c.size a.direction
  set μ : ℝ := (y - ((P *ᵥ zq) 0 : ℝ)) / ((P *ᵥ kq) 0 : ℝ) with hμ
  set z : Fin c.size → ℝ := fun j => (zq j : ℝ) + μ * (kq j : ℝ)
  have hres : c.mna.F *ᵥ z + c.mna.G *ᵥ realOfList c.inputs u₀ + c.mna.b = 0 := by
    have h0 := residual_cast (c := c) u₀ zq
    rw [hz] at h0
    have hFk : c.mna.F *ᵥ (fun j => (kq j : ℝ)) = 0 := by
      rw [mna_F, cast_mulVec, hk]
      funext r
      simp
    have : z = (fun j => (zq j : ℝ)) + μ • (fun j => (kq j : ℝ)) := rfl
    rw [this, mulVec_add, mulVec_smul, hFk, smul_zero, add_zero, h0]
    funext r
    simp
  refine ⟨_, _, isTrajectoryOn_const_of_residual_eq_zero hc hs hres, ?_⟩
  have hprobe := congrFun (probeRows_mulVec (c := c) [p] (fun j => z (Fin.castAdd _ j))
    (fun b => z (Fin.natAdd _ b))) 0
  simp only [Fin.append_castAdd_natAdd] at hprobe
  change (P.map ((↑) : ℚ → ℝ) *ᵥ z) 0 = p.eval _ _ at hprobe
  rw [← hprobe]
  have hz' : z = (fun j => (zq j : ℝ)) + μ • (fun j => (kq j : ℝ)) := rfl
  have hpk : ((P *ᵥ kq) 0 : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [hz', mulVec_add, mulVec_smul, cast_mulVec, cast_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [hμ, div_mul_cancel₀ _ hpk]
  ring

/-! ### Completeness over `ℚ` -/

/-- **Fredholm alternative** over a field: if `A x = y` has no solution, a left null vector of
`A` does not annihilate `y`. -/
private theorem exists_vecMul_eq_zero_of_not_exists {K : Type*} [Field K] {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) K) (y : Fin a → K) (h : ¬ ∃ x, A *ᵥ x = y) :
    ∃ w, w ᵥ* A = 0 ∧ w ⬝ᵥ y ≠ 0 := by
  have hy : y ∉ LinearMap.range A.mulVecLin := by
    rintro ⟨x, rfl⟩
    exact h ⟨x, rfl⟩
  obtain ⟨f, hfy, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hy (inferInstance : Module.Projective K _)
  have hf' : ∀ v, f v = (fun j => f (Pi.single j 1)) ⬝ᵥ v := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, dotProduct, mul_comm]
  refine ⟨fun j => f (Pi.single j 1), ?_, by rwa [← hf']⟩
  funext j
  have hcol : f (A *ᵥ Pi.single j 1) = 0 := by
    rw [← Submodule.mem_bot K, ← hf]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self A.mulVecLin _)
  rw [hf', mulVec_single_one] at hcol
  simpa [vecMul, dotProduct, mul_comm] using hcol

variable (c)

/-- A rational solution of the DC equations exists when a real operating point does. -/
private theorem exists_rat_solution (hc : c.check = true) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hne : s.Nonempty) (u₀ : List ℚ) {φ₀ : Fin c.nodes → ℝ} {i₀ : Fin c.branches.length → ℝ}
    (h : c.IsTrajectoryOn (fun _ => realOfList c.inputs u₀) (fun _ => φ₀) (fun _ => i₀) s) :
    ∃ z, ofLists c.size c.size c.fRows *ᵥ z =
      -(ofLists c.size c.inputs c.gRows *ᵥ ofList c.inputs u₀ + ofList c.size c.bList) := by
  by_contra hno
  obtain ⟨w, hwF, hwb⟩ := exists_vecMul_eq_zero_of_not_exists _ _ hno
  rw [dotProduct_neg, neg_ne_zero] at hwb
  have hw : c.checkDCContradiction u₀ (List.ofFn w) = true :=
    checkDCContradiction_iff.2 (by rw [ofList_ofFn]; exact ⟨hwF, hwb⟩)
  exact not_isTrajectoryOn_const_of_checkDCContradiction hc hw hs hne φ₀ i₀ h

/-- **Completeness of the contradiction check.** For a well-formed netlist, a constant input `u₀`
and a nonempty time set with unique derivatives, an accepted contradiction exists exactly when
there is no operating point. -/
theorem exists_checkDCContradiction_iff (hc : c.check = true) (u₀ : List ℚ) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hne : s.Nonempty) :
    (∃ w, c.checkDCContradiction u₀ w = true) ↔ ∀ φ₀ i₀,
      ¬ c.IsTrajectoryOn (fun _ => realOfList c.inputs u₀) (fun _ => φ₀) (fun _ => i₀) s := by
  refine ⟨fun ⟨w, hw⟩ => not_isTrajectoryOn_const_of_checkDCContradiction hc hw hs hne, ?_⟩
  intro hno
  by_contra hw
  obtain ⟨w, hwF, hwb⟩ := exists_vecMul_eq_zero_of_not_exists (ofLists c.size c.size c.fRows)
    (-(ofLists c.size c.inputs c.gRows *ᵥ ofList c.inputs u₀ + ofList c.size c.bList)) <| by
      rintro ⟨z, hz⟩
      have hres := residual_cast (c := c) u₀ z
      rw [hz, show ∀ x y : Fin c.size → ℚ, -(x + y) + x + y = 0 from fun x y => by abel] at hres
      exact hno _ _ (isTrajectoryOn_const_of_residual_eq_zero hc hs (by rw [hres]; funext r; simp))
  rw [dotProduct_neg, neg_ne_zero] at hwb
  exact hw ⟨List.ofFn w, checkDCContradiction_iff.2 (by rw [ofList_ofFn]; exact ⟨hwF, hwb⟩)⟩

/-- **Completeness of the ambiguity check.** For a well-formed netlist, a constant input `u₀`, a
probe `p` and a nonempty time set with unique derivatives, an accepted ambiguity certificate
exists exactly when there are two operating points with different readings of `p`. -/
theorem exists_checkDCAmbiguity_iff (hc : c.check = true) (u₀ : List ℚ) (p : Probe) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hne : s.Nonempty) :
    (∃ a, c.checkDCAmbiguity u₀ p a = true) ↔ ∃ φ₁ i₁ φ₂ i₂,
      c.IsTrajectoryOn (fun _ => realOfList c.inputs u₀) (fun _ => φ₁) (fun _ => i₁) s ∧
      c.IsTrajectoryOn (fun _ => realOfList c.inputs u₀) (fun _ => φ₂) (fun _ => i₂) s ∧
      p.eval φ₁ i₁ ≠ p.eval φ₂ i₂ := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨φ₁, i₁, h₁, e₁⟩ := exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity hc ha hs 0
    obtain ⟨φ₂, i₂, h₂, e₂⟩ := exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity hc ha hs 1
    exact ⟨φ₁, i₁, φ₂, i₂, h₁, h₂, by rw [e₁, e₂]; exact zero_ne_one⟩
  rintro ⟨φ₁, i₁, φ₂, i₂, h₁, h₂, hne'⟩
  obtain ⟨z, hz⟩ := exists_rat_solution c hc hs hne u₀ h₁
  set P := ofLists 1 c.size (c.probeRows [p])
  set F := ofLists c.size c.size c.fRows
  -- The difference of the two real operating points is a real null vector of `F` that changes
  -- the reading, so the probe row is not a rational combination of the rows of `F`.
  have hrow : ¬ ∃ v, Fᵀ *ᵥ v = P 0 := by
    rintro ⟨v, hv⟩
    have e₁ := residual_eq_zero_of_isTrajectoryOn_const hc hs hne h₁
    have e₂ := residual_eq_zero_of_isTrajectoryOn_const hc hs hne h₂
    set d := Fin.append φ₁ i₁ - Fin.append φ₂ i₂
    have hFd : c.mna.F *ᵥ d = 0 := by
      rw [mulVec_sub]
      have := congrArg₂ (· - ·) e₁ e₂
      simpa using this
    have hp₁ := congrFun (probeRows_mulVec (c := c) [p] φ₁ i₁) 0
    have hp₂ := congrFun (probeRows_mulVec (c := c) [p] φ₂ i₂) 0
    change (P.map ((↑) : ℚ → ℝ) *ᵥ _) 0 = p.eval φ₁ i₁ at hp₁
    change (P.map ((↑) : ℚ → ℝ) *ᵥ _) 0 = p.eval φ₂ i₂ at hp₂
    have hPd : (P.map ((↑) : ℚ → ℝ) *ᵥ d) 0 = 0 := by
      have hrowd : (P.map ((↑) : ℚ → ℝ) *ᵥ d) 0 =
          (fun j => (v j : ℝ)) ⬝ᵥ (c.mna.F *ᵥ d) := by
        rw [dotProduct_mulVec]
        change _ = (fun j => (v j : ℝ)) ᵥ* F.map (↑) ⬝ᵥ d
        rw [cast_vecMul, ← mulVec_transpose, hv]
        rfl
      rw [hrowd, hFd, dotProduct_zero]
    rw [mulVec_sub, Pi.sub_apply, hp₁, hp₂, sub_eq_zero] at hPd
    exact hne' hPd
  obtain ⟨k, hkF, hkP⟩ := exists_vecMul_eq_zero_of_not_exists Fᵀ (P 0) hrow
  refine ⟨⟨List.ofFn z, List.ofFn k⟩, checkDCAmbiguity_iff.2 ?_⟩
  simp only [ofList_ofFn]
  refine ⟨by rw [hz]; abel, by rwa [vecMul_transpose] at hkF, ?_⟩
  rwa [mulVec, dotProduct_comm]

end Netlist

end Cslib.Electrical
