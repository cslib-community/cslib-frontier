/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ClippedFeedbackRegionCertificate
public import CslibFrontier.Languages.Electrical.DCCertificate
public import CslibFrontier.Languages.Electrical.SeveralClampsRefutation
public import CslibFrontier.Languages.Electrical.SignalRange
import CslibFrontier.Foundations.Analysis.Normed.Coercive
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.List.Sections

/-!
# Circuits that recover from a stated set of starts

`CslibFrontier.Languages.Electrical.SeveralClamps` proves recovery from every start, for rails that
are not stated. Many circuits do not have that property: they latch, or run away once they clip.
Here the clamps have stated rails, and the circuit recovers from a **stated set of starts**.

The clamps are `Cslib.Electrical.Rails`: no current between `lo` and `hi`, and beyond them a current
of the sign of the excess, at most `conductance` times the excess. So `conductance` is the
**greatest** conductance, and a law need not be the one of `Rails.current`. The inputs are constant,
and the steady state has every clamp voltage between its rails.

## The starts

A start is given by the capacitor charges and inductor fluxes, and the certificate lists finitely
many corners (potentials and currents, of which only the charges and fluxes matter):

* `ClampRegionCert.recovers_of_check`: from every start in the convex hull of the corners;
* `ClampRegionCert.recovers_of_ranges`: from every start with each charge and flux in a range, if
  all corners of the ranges are listed. **Power-on** is the case of ranges that are zero;
* `ClampRegionCert.recovers_of_rests`: after a **step of the inputs**, from every steady state for
  constant inputs in stated ranges in which no clamp acts.

In each case there is a trajectory from the start, for locally Lipschitz laws, and every trajectory
from it converges to the steady state. Nothing is said about other starts, nor about how long
recovery takes.
-/

public section

open Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib (IsRailLaw)
open Cslib.ForMathlib.ClippedFeedback (field regionStorage)

/-! ### The energy that a clamp takes up -/

namespace Cslib.ForMathlib.IsRailLaw

variable {r lo hi : ℝ} {g : ℝ → ℝ}

/-- The mirrored law. -/
private theorem neg (h : IsRailLaw r lo hi g) : IsRailLaw r (-hi) (-lo) fun v => -g (-v) where
  continuous := by have := h.continuous; fun_prop
  eq_zero v hv := by rw [h.eq_zero _ ⟨by linarith [hv.2], by linarith [hv.1]⟩, neg_zero]
  nonneg v hv := neg_nonneg.2 (h.nonpos _ (by linarith))
  mul_le v hv := by linarith [h.le_mul (-v) (by linarith)]
  nonpos v hv := neg_nonpos.2 (h.nonneg _ (by linarith))
  le_mul v hv := by linarith [h.mul_le (-v) (by linarith)]

private theorem mul_integral_le_of_nonneg (h : IsRailLaw r lo hi g) {v₀ s : ℝ}
    (hv₀ : v₀ ∈ Icc lo hi) (hs : 0 ≤ s) :
    2 * (r * ∫ σ in (0 : ℝ)..s, g (v₀ + σ)) ≤ max 0 (v₀ + s - hi) ^ 2 := by
  have hc := h.continuous
  rcases le_total (v₀ + s) hi with hle | hle
  · rw [h.integral_eq_zero hv₀ ⟨by linarith [hv₀.1], hle⟩]
    simp
  have hi₁ : IntervalIntegrable (fun σ => g (v₀ + σ)) MeasureTheory.volume 0 (hi - v₀) :=
    (hc.comp (by fun_prop)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun σ => g (v₀ + σ)) MeasureTheory.volume (hi - v₀) s :=
    (hc.comp (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    h.integral_eq_zero hv₀ (by rw [add_sub_cancel]; exact ⟨hv₀.1.trans hv₀.2, le_rfl⟩), zero_add,
    ← intervalIntegral.integral_const_mul, max_eq_right (by linarith)]
  have := intervalIntegral.integral_mono_on (a := hi - v₀) (b := s) (by linarith)
    (hi₂.const_mul r) (g := fun σ => σ - (hi - v₀))
    ((by fun_prop : Continuous fun σ : ℝ => σ - (hi - v₀)).intervalIntegrable _ _)
    fun σ hσ => (h.mul_le _ (by linarith [hσ.1])).trans (by linarith)
  rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at this
  nlinarith

/-- **The energy that a clamp takes up** is at most half the square of the excess over `r`. -/
theorem mul_integral_le (h : IsRailLaw r lo hi g) {v₀ : ℝ} (hv₀ : v₀ ∈ Icc lo hi) (s : ℝ) :
    2 * (r * ∫ σ in (0 : ℝ)..s, g (v₀ + σ)) ≤
      max 0 (max (v₀ + s - hi) (lo - (v₀ + s))) ^ 2 := by
  rcases le_total 0 s with hs | hs
  · refine (h.mul_integral_le_of_nonneg hv₀ hs).trans (pow_le_pow_left₀ (le_max_left _ _) ?_ 2)
    exact max_le_max le_rfl (le_max_left _ _)
  · have h₁ := h.neg.mul_integral_le_of_nonneg (v₀ := -v₀) (s := -s)
      ⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩ (by linarith)
    have h₂ : ∫ σ in (0 : ℝ)..-s, -g (-(-v₀ + σ)) = ∫ σ in (0 : ℝ)..s, g (v₀ + σ) := by
      rw [intervalIntegral.integral_neg]
      have := intervalIntegral.integral_comp_neg (a := 0) (b := -s) fun σ => g (v₀ + σ)
      simp only [neg_neg, neg_zero] at this
      simp only [neg_add, neg_neg, ← sub_eq_add_neg] at this ⊢
      rw [this, intervalIntegral.integral_symm, neg_neg]
    rw [h₂] at h₁
    refine h₁.trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl ?_) 2)
    exact le_trans (by linarith) (le_max_right _ _)

end Cslib.ForMathlib.IsRailLaw

namespace Cslib.Electrical

/-! ### The certificate -/

/-- An untrusted certificate that a circuit with several clamps recovers from a set of starts. -/
structure ClampRegionCert extends ClampLoopCert where
  /-- The certificate of the region, for the linear system seen by the clamps. -/
  region : ClipRegionCert
  /-- The steady state: node potentials, then branch currents, with one zero per clamp. -/
  rest : List ℚ
  /-- The corners of the set of starts, as node potentials, then branch currents. Only their
  charges and fluxes matter. -/
  corners : List (List ℚ)

namespace ClampRegionCert

variable (cert : ClampRegionCert) (c : Netlist) (K : List Clamp) (R : Fin K.length → Rails)

/-- The potentials and currents in a list. -/
@[expose] noncomputable def unknowns (s : List ℚ) :
    (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ) :=
  (fun j => (s.getD j 0 : ℚ), fun b => (s.getD (c.nodes + b) 0 : ℚ))

/-- The state of the decoupling, from potentials and currents. -/
@[expose] def state (s : List ℚ) : List ℚ :=
  List.ofFn fun i : Fin cert.dec.k => sparseDotDense (cert.dec.Uᵢ.getD i []) s

/-- The distance of the state at `s` from the steady state. -/
@[expose] def offset (s : List ℚ) : List ℚ :=
  List.zipWith (· - ·) (cert.state s) (cert.state cert.rest)

/-- The voltage of clamp `k` in the steady state. -/
@[expose] def restVoltage (k : Fin K.length) : ℚ :=
  potential (fun j : Fin c.nodes => cert.rest.getD j 0) K[k].pos -
    potential (fun j : Fin c.nodes => cert.rest.getD j 0) K[k].neg

/-- The distance of the steady voltage of clamp `k` from the nearer rail. -/
@[expose] def distance (k : Fin K.length) : ℚ :=
  min (cert.restVoltage c K k - (R k).lo) ((R k).hi - cert.restVoltage c K k)

/-- The voltage of clamp `k` beyond its rails, at the distance `x` from the steady state. -/
@[expose] def excess (x : List ℚ) (k : Fin K.length) : ℚ :=
  let v := cert.restVoltage c K k - rowDot (((cert.model c K).C.getD k []).take cert.dec.k) x
  max 0 (max (v - (R k).hi) ((R k).lo - v))

/-- An upper bound for the storage at the distance `x` from the steady state. -/
@[expose] def level (x : List ℚ) : ℚ :=
  quadForm cert.dec.k cert.region.P x +
    ((List.finRange K.length).map fun k : Fin K.length =>
      cert.region.energy.getD k 0 * (R k).conductance * cert.excess c K R x k ^ 2).sum

/-- The inputs `u` of the circuit and no clamp currents. -/
@[expose] def inputs (u : List ℚ) : List ℚ :=
  List.ofFn fun j : Fin (c.inputs + K.length) => if (j : ℕ) < c.inputs then u.getD j 0 else 0

/-- Whether `s` lists a steady state of the circuit for the constant inputs `u` when no clamp
acts. -/
@[expose] def isRest (u s : List ℚ) : Bool :=
  let c' := c.withClamps K
  s.length == c'.size && isEquilibriumRows c'.size c'.fRows (c'.dcForcing (inputs c K u)) s

/-- **The checker**, for the constant inputs `u` and clamps with the rails `R`. -/
@[expose] def check (u : List ℚ) : Bool :=
  cert.toClampLoopCert.check c K && (List.finRange K.length).all (fun k => (R k).check) &&
    isRest c K u cert.rest &&
    cert.region.check (cert.model c K) (List.ofFn fun k => 1 / (R k).conductance)
      (List.ofFn fun k => cert.distance c K R k) &&
    cert.corners.all fun s =>
      s.length == (c.withClamps K).size && decide (cert.level c K R (cert.offset s) ≤ 1)

/-! ### The numbers of the checker as real numbers -/

variable {cert c K R}

private theorem cast_potential {n : ℕ} (φ : Fin n → ℚ) (p : ℕ) :
    ((potential φ p : ℚ) : ℝ) = potential (fun j => (φ j : ℝ)) p := by
  unfold potential
  split_ifs <;> simp

private theorem cast_restVoltage (k : Fin K.length) : ((cert.restVoltage c K k : ℚ) : ℝ) =
    Netlist.clampVoltage (unknowns c K cert.rest).1 k := by
  rw [restVoltage, Rat.cast_sub, cast_potential, cast_potential]
  rfl

private theorem append_unknowns (s : List ℚ) :
    (Fin.append (unknowns c K s).1 (unknowns c K s).2 : Fin (c.withClamps K).size → ℝ) =
      realOfList (c.withClamps K).size s := by
  refine funext (Fin.addCases (fun j => ?_) fun b => ?_)
  · refine (Fin.append_left (unknowns c K s).1 (unknowns c K s).2 j).trans ?_
    simp [unknowns, realOfList, ofList_apply]
  · refine (Fin.append_right (unknowns c K s).1 (unknowns c K s).2 b).trans ?_
    simp only [unknowns, realOfList, ofList_apply]
    rfl

private theorem realOfList_state {s : List ℚ} (hs : s.length = (c.withClamps K).size) :
    realOfList cert.dec.k (cert.state s) =
      realOfSparse cert.dec.k (c.withClamps K).size cert.dec.Uᵢ *ᵥ
        (Fin.append (unknowns c K s).1 (unknowns c K s).2 : Fin (c.withClamps K).size → ℝ) := by
  rw [append_unknowns]
  funext i
  have : (cert.state s).getD i 0 = sparseDotDense (cert.dec.Uᵢ.getD i []) s := by
    simp [state, List.getD_eq_getElem?_getD]
  rw [realOfList, ofList_apply, this, sparseDotDense_eq hs.le]
  simp [mulVec, dotProduct, realOfSparse, ofSparse_apply, realOfList, ofList_apply]

private theorem realOfList_offset (s : List ℚ) : realOfList cert.dec.k (cert.offset s) =
    realOfList cert.dec.k (cert.state s) - realOfList cert.dec.k (cert.state cert.rest) := by
  funext i
  simp [offset, state, realOfList, ofList_apply, List.getD_eq_getElem?_getD]

/-- The real upper bound of the storage at the distance `x` from the steady state. -/
private noncomputable def bound (cert : ClampRegionCert) (c : Netlist) (K : List Clamp)
    (R : Fin K.length → Rails) (x : Fin cert.dec.k → ℝ) : ℝ :=
  x ⬝ᵥ (ofLists cert.dec.k cert.dec.k cert.region.P).map ((↑) : ℚ → ℝ) *ᵥ x +
    ∑ k : Fin K.length, ((cert.region.energy.getD k 0 * (R k).conductance : ℚ) : ℝ) *
      max 0 (max ((cert.restVoltage c K k : ℚ) - ((cert.model c K).toSystem.C *ᵥ x) k - (R k).hi)
        ((R k).lo - ((cert.restVoltage c K k : ℚ) - ((cert.model c K).toSystem.C *ᵥ x) k))) ^ 2

private theorem cast_level (x : List ℚ) :
    ((cert.level c K R x : ℚ) : ℝ) = bound cert c K R (realOfList cert.dec.k x) := by
  have hC (k : Fin K.length) :
      ((rowDot (((cert.model c K).C.getD k []).take cert.dec.k) x : ℚ) : ℝ) =
        ((cert.model c K).toSystem.C *ᵥ realOfList cert.dec.k x) k := by
    rw [cast_rowDot_take]
    simp [mulVec, dotProduct, RatLTI.toSystem, ofLists_apply, ofList_apply, realOfList]
  rw [level, bound, Rat.cast_add, quadForm_eq, ← List.ofFn_eq_map, List.sum_ofFn, Rat.cast_sum]
  congr 1
  · simp [dotProduct, mulVec, realOfList]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [excess, Rat.cast_mul, Rat.cast_pow, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, hC]

/-- The storage is at most its bound. -/
private theorem regionStorage_le {g : Fin K.length → ℝ → ℝ} (hR : ∀ k, (R k).check = true)
    (hq : ∀ k : Fin K.length, 0 ≤ cert.region.energy.getD k 0)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {e : Fin K.length → ℝ} {x₀ : Fin cert.dec.k → ℝ}
    (he : ∀ k, e k - ((cert.model c K).toSystem.C *ᵥ x₀) k = (cert.restVoltage c K k : ℚ))
    (hv : ∀ k, ((cert.restVoltage c K k : ℚ) : ℝ) ∈ Icc ((R k).lo : ℝ) (R k).hi)
    (x : Fin cert.dec.k → ℝ) :
    regionStorage (cert.model c K).toSystem.C
        ((ofLists cert.dec.k cert.dec.k cert.region.P).map ((↑) : ℚ → ℝ))
        (fun k : Fin K.length => ((cert.region.energy.getD k 0 : ℚ) : ℝ)) g e x₀ x ≤
      bound cert c K R (x - x₀) := by
  rw [regionStorage, bound, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hG : (0 : ℝ) < (R k).conductance := by
    have := hR k
    simp only [Rails.check, Bool.and_eq_true, decide_eq_true_eq] at this
    exact Rat.cast_pos.2 this.2
  have h := (hg k).mul_integral_le (hv k)
    (-((cert.model c K).toSystem.C *ᵥ (x - x₀)) k)
  have hq' : (0 : ℝ) ≤ cert.region.energy.getD k 0 := Rat.cast_nonneg.2 (hq k)
  rw [he k, ← sub_eq_add_neg] at *
  rw [Rat.cast_mul]
  have := mul_le_mul_of_nonneg_left h (mul_nonneg hq' hG.le)
  refine le_trans (le_of_eq ?_) this
  rw [Rat.cast_div, Rat.cast_one]
  field_simp

/-- The bound is convex. -/
private theorem convexOn_bound (hR : ∀ k, (R k).check = true)
    (hq : ∀ k : Fin K.length, 0 ≤ cert.region.energy.getD k 0)
    (hP : ((ofLists cert.dec.k cert.dec.k cert.region.P).map ((↑) : ℚ → ℝ)).PosDef) :
    ConvexOn ℝ univ (bound cert c K R) := by
  refine ConvexOn.add ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩ ?_
  · have h := hP.posSemidef.dotProduct_mulVec_nonneg (x - y)
    obtain rfl : b = 1 - a := by linarith
    simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct] at h
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) h]
  · have hlin (k : Fin K.length) : ConvexOn ℝ univ fun x : Fin cert.dec.k → ℝ =>
        max 0 (max ((cert.restVoltage c K k : ℚ) - ((cert.model c K).toSystem.C *ᵥ x) k -
          (R k).hi) ((R k).lo - ((cert.restVoltage c K k : ℚ) -
            ((cert.model c K).toSystem.C *ᵥ x) k))) := by
      let L := (LinearMap.proj k).comp (cert.model c K).toSystem.C.mulVecLin
      have h₁ := (L.concaveOn (convex_univ (𝕜 := ℝ))).neg
      have h₂ := L.convexOn (convex_univ (𝕜 := ℝ))
      refine (convexOn_const 0 convex_univ).sup (ConvexOn.sup ?_ ?_)
      · refine (h₁.add_const ((cert.restVoltage c K k : ℚ) - (R k).hi : ℝ)).congr fun x _ => ?_
        change -((cert.model c K).toSystem.C *ᵥ x) k + _ = _
        ring
      · refine (h₂.add_const ((R k).lo - (cert.restVoltage c K k : ℚ) : ℝ)).congr fun x _ => ?_
        change ((cert.model c K).toSystem.C *ᵥ x) k + _ = _
        ring
    have hterm (k : Fin K.length) := ((hlin k).pow (fun x _ => le_max_left _ _) 2).smul
      (c := ((cert.region.energy.getD k 0 * (R k).conductance : ℚ) : ℝ)) (by
        have := hR k
        simp only [Rails.check, Bool.and_eq_true, decide_eq_true_eq] at this
        exact Rat.cast_nonneg.2 (mul_nonneg (hq k) this.2.le))
    have := Finset.sum_induction (s := Finset.univ) _ (ConvexOn ℝ univ)
      (fun _ _ => ConvexOn.add) (convexOn_const 0 convex_univ) fun k _ => hterm k
    rw [Finset.sum_fn] at this
    exact this

/-! ### Recovery -/

/-- The inputs of the clamped circuit when no clamp acts. -/
private theorem realOfList_inputs (u : List ℚ) :
    realOfList (c.withClamps K).inputs (inputs c K u) =
      Fin.append (realOfList c.inputs u) (0 : Fin K.length → ℝ) := by
  have key (i : Fin (c.inputs + K.length)) : realOfList (c.withClamps K).inputs (inputs c K u) i =
      ((if (i : ℕ) < c.inputs then u.getD i 0 else 0 : ℚ) : ℝ) :=
    congrArg _ ((ofList_apply _ _ _).trans (by simp [inputs, List.getD_eq_getElem?_getD]))
  refine funext (Fin.addCases (m := c.inputs) (fun j => ?_) fun k => ?_)
  · refine (key _).trans (Eq.trans ?_ (Fin.append_left _ _ j).symm)
    simp [realOfList, ofList_apply]
  · refine (key _).trans (Eq.trans ?_ (Fin.append_right _ _ k).symm)
    simp

/-- The equations of a steady state in which no clamp acts, for the inputs `w`. -/
private def IsRestAt (c : Netlist) (K : List Clamp) (w : Fin c.inputs → ℝ)
    (s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)) : Prop :=
  (c.withClamps K).mna.F *ᵥ (Fin.append s.1 s.2 : Fin (c.withClamps K).size → ℝ) +
    (c.withClamps K).mna.G *ᵥ (Fin.append w (0 : Fin K.length → ℝ) :
      Fin (c.withClamps K).inputs → ℝ) + (c.withClamps K).mna.b = 0

private theorem isRestAt_of_isRest {u s : List ℚ} (h : isRest c K u s = true) :
    IsRestAt c K (realOfList c.inputs u) (unknowns c K s) := by
  simp only [isRest, Bool.and_eq_true] at h
  have := isEquilibrium_of_isEquilibriumRows (m := 0) (E := []) (G := []) h.2
  rw [IsRestAt, append_unknowns, ← realOfList_inputs, add_assoc, Netlist.forcing_cast]
  exact this

/-- A steady state between the rails is a constant trajectory. -/
private theorem IsRestAt.isClippedTrajectoryOn (hc : (c.withClamps K).check = true)
    {g : Fin K.length → ℝ → ℝ} {w : Fin c.inputs → ℝ}
    {s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)}
    (h : IsRestAt c K w s) (hg : ∀ k, g k (Netlist.clampVoltage s.1 k) = 0) :
    c.IsClippedTrajectoryOn K g w (fun _ => s.1) (fun _ => s.2) (Ici 0) := by
  have h₀ : (fun k => g k (Netlist.clampVoltage s.1 k)) = 0 := funext hg
  have := (Netlist.isTrajectoryOn_iff hc (uniqueDiffOn_Ici 0)
    (u := fun _ => Fin.append w (0 : Fin K.length → ℝ)) (φ := fun _ => s.1) (i := fun _ => s.2)).2
      fun t _ => (hasDerivWithinAt_const t _ _).congr_deriv (Eq.symm h)
  rw [← h₀] at this
  exact this

end ClampRegionCert

/-- **The circuit recovers from a start** to the potentials `φ₁` and currents `i₁`, with the clamp
laws `g` and constant inputs `u`. The start is given by the charges and fluxes of `φ₀` and `i₀`. If
the laws are locally Lipschitz, there is a trajectory on `[0, ∞)` from it, and every trajectory from
it converges. -/
@[expose] def Netlist.RecoversFrom (c : Netlist) (K : List Clamp) (g : Fin K.length → ℝ → ℝ)
    (u : Fin c.inputs → ℝ) (φ₁ : Fin c.nodes → ℝ)
    (i₁ : Fin (c.withClamps K).branches.length → ℝ) (φ₀ : Fin c.nodes → ℝ)
    (i₀ : Fin (c.withClamps K).branches.length → ℝ) : Prop :=
  ((∀ k, LocallyLipschitz (g k)) → ∃ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) ∧
      (c.withClamps K).stored (φ 0) (i 0) = (c.withClamps K).stored φ₀ i₀) ∧
    ∀ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) →
      (c.withClamps K).stored (φ 0) (i 0) = (c.withClamps K).stored φ₀ i₀ →
      Tendsto φ atTop (𝓝 φ₁) ∧ Tendsto i atTop (𝓝 i₁)

namespace ClampRegionCert

variable {cert : ClampRegionCert} {c : Netlist} {K : List Clamp} {R : Fin K.length → Rails}
  {u : List ℚ} {g : Fin K.length → ℝ → ℝ}

/-- The parts of the check. -/
private theorem facts (h : cert.check c K R u = true) :
    cert.toClampLoopCert.check c K = true ∧ (∀ k, (R k).check = true) ∧
      isRest c K u cert.rest = true ∧
      cert.region.check (cert.model c K) (List.ofFn fun k => 1 / (R k).conductance)
        (List.ofFn fun k => cert.distance c K R k) = true ∧
      ∀ s ∈ cert.corners, s.length = (c.withClamps K).size ∧
        cert.level c K R (cert.offset s) ≤ 1 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem exists_storage (h : cert.check c K R u = true) :
    ∃ δ, Cslib.ForMathlib.ClippedFeedback.IsRegionStorage (cert.model c K).toSystem.A
      (cert.model c K).toSystem.B (cert.model c K).toSystem.C
      ((ofLists cert.dec.k cert.dec.k cert.region.P).map ((↑) : ℚ → ℝ))
      ((ofLists K.length cert.dec.k cert.region.H).map ((↑) : ℚ → ℝ))
      (fun k => ((1 / (R k).conductance : ℚ) : ℝ)) (fun k => (cert.distance c K R k : ℝ))
      (fun k => ((cert.region.energy.getD k 0 : ℚ) : ℝ))
      (fun k => ((cert.region.sector.getD k 0 : ℚ) : ℝ)) δ := by
  simpa [List.getD_eq_getElem?_getD] using
    cert.region.exists_isRegionStorage_of_check (facts h).2.2.2.1

/-- The steady voltages keep the stated distance from the rails. -/
private theorem rest_mem (h : cert.check c K R u = true) (k : Fin K.length) :
    ((R k).lo : ℝ) + cert.distance c K R k ≤ cert.restVoltage c K k ∧
      (cert.restVoltage c K k : ℝ) + cert.distance c K R k ≤ (R k).hi ∧
      ((cert.restVoltage c K k : ℚ) : ℝ) ∈ Icc ((R k).lo : ℝ) (R k).hi := by
  obtain ⟨δ, hδ⟩ := exists_storage h
  have h₀ := hδ.d_nonneg k
  have h₁ : cert.distance c K R k ≤ cert.restVoltage c K k - (R k).lo := min_le_left _ _
  have h₂ : cert.distance c K R k ≤ (R k).hi - cert.restVoltage c K k := min_le_right _ _
  have h₁' := (Rat.cast_le (K := ℝ)).2 h₁
  have h₂' := (Rat.cast_le (K := ℝ)).2 h₂
  push_cast at h₁' h₂'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The steady state** of the certificate is a constant trajectory for all laws of the clamps,
and no clamp acts in it. -/
theorem isClippedTrajectoryOn_rest (h : cert.check c K R u = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k)) :
    c.IsClippedTrajectoryOn K g (realOfList c.inputs u) (fun _ => (unknowns c K cert.rest).1)
        (fun _ => (unknowns c K cert.rest).2) (Ici 0) ∧
      ∀ k, Netlist.clampVoltage (unknowns c K cert.rest).1 k ∈ Icc ((R k).lo : ℝ) (R k).hi := by
  have hv k := (rest_mem h k).2.2
  simp only [cast_restVoltage] at hv
  have hc := (facts h).1
  simp only [ClampLoopCert.check, Bool.and_eq_true] at hc
  exact ⟨(isRestAt_of_isRest (facts h).2.2.1).isClippedTrajectoryOn hc.1.1.1.2
    fun k => (hg k).eq_zero _ (hv k), hv⟩

/-- The rows that give the state. -/
private noncomputable abbrev stateMatrix (cert : ClampRegionCert) (c : Netlist) (K : List Clamp) :
    Matrix (Fin cert.dec.k) (Fin (c.withClamps K).size) ℝ :=
  realOfSparse cert.dec.k (c.withClamps K).size cert.dec.Uᵢ

/-- Recovery from a start whose state is that of a point in the convex hull of the corners. -/
private theorem recovers_of_state_eq (h : cert.check c K R u = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {φ₀ : Fin c.nodes → ℝ} {i₀ : Fin (c.withClamps K).branches.length → ℝ}
    {s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)}
    (hs : s ∈ convexHull ℝ (unknowns c K '' {s | s ∈ cert.corners}))
    (hφ : stateMatrix cert c K *ᵥ (Fin.append φ₀ i₀ : Fin (c.withClamps K).size → ℝ) =
      stateMatrix cert c K *ᵥ (Fin.append s.1 s.2 : Fin (c.withClamps K).size → ℝ)) :
    c.RecoversFrom K g (realOfList c.inputs u) (unknowns c K cert.rest).1
      (unknowns c K cert.rest).2 φ₀ i₀ := by
  obtain ⟨hloop, hR, hrest, hreg, hcorner⟩ := facts h
  obtain ⟨S⟩ :=
    ClampLoopCert.nonempty_coordinates hloop (fun k => (hg k).continuous) (realOfList c.inputs u)
  obtain ⟨δ, hst⟩ := exists_storage h
  -- the steady state
  set s₁ := unknowns c K cert.rest with hs₁
  have hrest₁ := (isClippedTrajectoryOn_rest h hg).1
  have hx₁ := S.hasDerivWithinAt_state _ _ hrest₁
  have hφ₁ := S.eq_of_isClippedTrajectoryOn _ _ hrest₁ 0 le_rfl
  set x₁ := S.state (s₁.1, s₁.2) with hx₁'
  have hfield : field (cert.model c K).toSystem.A (cert.model c K).toSystem.B
      (cert.model c K).toSystem.C g S.f S.e x₁ = 0 :=
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hx₁ 0 le_rfl)
      (hasDerivWithinAt_const _ _ _)
  have he k : S.e k - ((cert.model c K).toSystem.C *ᵥ x₁) k = (cert.restVoltage c K k : ℚ) := by
    rw [← S.clampVoltage_potentials, ← hφ₁.1, cast_restVoltage]
  have hd k : ((R k).lo : ℝ) + cert.distance c K R k ≤
      S.e k - ((cert.model c K).toSystem.C *ᵥ x₁) k ∧
      S.e k - ((cert.model c K).toSystem.C *ᵥ x₁) k + cert.distance c K R k ≤ (R k).hi := by
    rw [he]
    exact ⟨(rest_mem h k).1, (rest_mem h k).2.1⟩
  -- the start lies in the region
  have hq (k : Fin K.length) : 0 ≤ cert.region.energy.getD k 0 := Rat.cast_nonneg.1 (hst.q_nonneg k)
  have hconv := (convexOn_bound (c := c) (K := K) hR hq hst.posDef).convex_le 1
  have hcs : s ∈ {s | bound cert c K R (S.state s - x₁) ≤ 1} := by
    have hlin : Convex ℝ {s | bound cert c K R (S.state s - x₁) ≤ 1} := by
      have := (hconv.translate_preimage_left (-x₁)).linear_preimage S.state
      convert this using 1
      ext s
      simp [sub_eq_add_neg]
    refine convexHull_min ?_ hlin hs
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hlen, hle⟩ := hcorner v hv
    have hlen₁ : cert.rest.length = (c.withClamps K).size := by
      simp only [isRest, Bool.and_eq_true, beq_iff_eq] at hrest
      exact hrest.1
    have := (Rat.cast_le (K := ℝ)).2 hle
    rw [cast_level, realOfList_offset, realOfList_state hlen, realOfList_state hlen₁] at this
    rw [mem_ofPred_eq, hx₁', S.state_eq_mulVec, ← Prod.mk.eta (p := unknowns c K v),
      S.state_eq_mulVec]
    simpa using this
  have hstart : regionStorage (cert.model c K).toSystem.C
      ((ofLists cert.dec.k cert.dec.k cert.region.P).map ((↑) : ℚ → ℝ))
      (fun k : Fin K.length => ((cert.region.energy.getD k 0 : ℚ) : ℝ)) g S.e x₁
        (S.state (φ₀, i₀)) ≤ 1 := by
    refine (regionStorage_le hR hq hg he (fun k => (rest_mem h k).2.2) _).trans ?_
    rw [show S.state (φ₀, i₀) = S.state s by
      rw [← Prod.mk.eta (p := s), S.state_eq_mulVec, S.state_eq_mulVec]; exact hφ]
    exact hcs
  refine ⟨fun hl => ?_, fun φ i hφi h₀ => ?_⟩
  · obtain ⟨x, hx₀, hx⟩ := hst.exists_solution hg hl hd hfield hstart
    exact ⟨_, _, S.isClippedTrajectoryOn x hx, by rw [hx₀, S.stored_state]⟩
  · have hr := S.eq_of_isClippedTrajectoryOn φ i hφi
    have hlim := hst.tendsto hg hd hfield (S.hasDerivWithinAt_state φ i hφi)
      (by rw [S.state_eq_ofStored, h₀, ← S.state_eq_ofStored]; exact hstart)
    rw [hφ₁.1, hφ₁.2]
    exact ⟨((S.continuous_potentials.tendsto x₁).comp hlim).congr'
      ((eventually_ge_atTop 0).mono fun t ht => (hr t ht).1.symm),
      ((S.continuous_currents.tendsto x₁).comp hlim).congr'
        ((eventually_ge_atTop 0).mono fun t ht => (hr t ht).2.symm)⟩

/-- Charges and fluxes are linear in the potentials and currents. -/
private theorem isLinearMap_stored (c : Netlist) :
    IsLinearMap ℝ fun s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ) => c.stored s.1 s.2 := by
  have hpot (φ φ' : Fin c.nodes → ℝ) (p : ℕ) :
      potential (φ + φ') p = potential φ p + potential φ' p := by
    simp [potential_eq_sum, Finset.sum_add_distrib, ite_add_zero]
  have hpot' (a : ℝ) (φ : Fin c.nodes → ℝ) (p : ℕ) :
      potential (a • φ) p = a * potential φ p := by
    simp [potential_eq_sum, Finset.mul_sum]
  refine ⟨fun s t => funext fun b => ?_, fun a s => funext fun b => ?_⟩ <;>
    simp only [Netlist.stored, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    cases (c.branches.get b).elem <;> simp only [hpot, hpot'] <;> ring

/-- **Recovery from the convex hull of the corners.** Let the certificate be accepted for the
constant inputs `u`. For all clamp laws with the stated rails and at most the stated conductances,
the circuit recovers from every start whose charges and fluxes lie in the convex hull of those of
the corners. -/
theorem recovers_of_check (h : cert.check c K R u = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {φ₀ : Fin c.nodes → ℝ} {i₀ : Fin (c.withClamps K).branches.length → ℝ}
    (hs : (c.withClamps K).stored φ₀ i₀ ∈ convexHull ℝ ((fun s => (c.withClamps K).stored
      (unknowns c K s).1 (unknowns c K s).2) '' {s | s ∈ cert.corners})) :
    c.RecoversFrom K g (realOfList c.inputs u) (unknowns c K cert.rest).1
      (unknowns c K cert.rest).2 φ₀ i₀ := by
  let L := (isLinearMap_stored (c.withClamps K)).mk' _
  rw [show (fun s => (c.withClamps K).stored (unknowns c K s).1 (unknowns c K s).2) ''
      {s | s ∈ cert.corners} = L '' (unknowns c K '' {s | s ∈ cert.corners}) from
    (image_image L (unknowns c K) _).symm, ← L.image_convexHull] at hs
  obtain ⟨s, hs, hst⟩ := hs
  obtain ⟨S⟩ := ClampLoopCert.nonempty_coordinates (facts h).1 (fun k => (hg k).continuous)
    (realOfList c.inputs u)
  refine recovers_of_state_eq h hg hs ?_
  exact (S.state_eq_mulVec φ₀ i₀).symm.trans ((S.state_eq_ofStored φ₀ i₀).trans
    ((congrArg S.ofStored hst.symm).trans
      ((S.state_eq_ofStored s.1 s.2).symm.trans (S.state_eq_mulVec s.1 s.2))))

/-! ### Ranges -/

/-- The corners of a list of ranges. A range of one value does not double their number. -/
@[expose] def rangeCorners (U : List SignalRange) : List (List ℚ) :=
  (U.map fun r => if r.lo = r.hi then [r.lo] else [r.lo, r.hi]).sections

/-- A point with each entry in its range lies in the convex hull of the corners. -/
private theorem mem_convexHull_rangeCorners {n : ℕ} {U : List SignalRange} (hU : U.length = n)
    {y : Fin n → ℝ} (hy : ∀ j : Fin n, y j ∈ (U.getD j default).toSet) :
    y ∈ convexHull ℝ (realOfList n '' {v | v ∈ rangeCorners U}) := by
  have h₁ : y ∈ convexHull ℝ (univ.pi fun j : Fin n =>
      ({((U.getD j default).lo : ℝ), ((U.getD j default).hi : ℝ)} : Set ℝ)) := by
    refine mem_convexHull_pi fun j _ => ?_
    have := hy j
    rw [convexHull_pair, segment_eq_Icc (this.1.trans this.2)]
    exact this
  refine convexHull_mono (fun x hx => ?_) h₁
  choose q hq using fun j : Fin n => show ∃ q : ℚ, q ∈ (if (U.getD j default).lo =
      (U.getD j default).hi then [(U.getD j default).lo]
        else [(U.getD j default).lo, (U.getD j default).hi]) ∧ (q : ℝ) = x j by
    rcases hx j (mem_univ j) with h | h
    · exact ⟨_, by split_ifs <;> simp, h.symm⟩
    · refine ⟨(U.getD j default).hi, ?_, h.symm⟩
      split_ifs with h'
      · exact List.mem_singleton.2 h'.symm
      · simp
  refine ⟨List.ofFn q, ?_, funext fun j => ?_⟩
  · subst hU
    refine List.mem_sections.2 (List.forall₂_iff_get.2 ⟨by simp, fun j h₁ h₂ => ?_⟩)
    have := (hq ⟨j, by simpa using h₁⟩).1
    simpa [List.getD_eq_getElem?_getD, show j < U.length by simpa using h₁] using this
  · simpa [realOfList, ofList_apply, List.getD_eq_getElem?_getD] using (hq j).2

/-- The charges and fluxes of the potentials and currents in a list. -/
@[expose] def charges (c : Netlist) (s : List ℚ) : List ℚ :=
  List.ofFn fun b : Fin c.branches.length => match (c.branches.get b).elem with
    | .capacitor C => C * (potential (fun j : Fin c.nodes => s.getD j 0) (c.branches.get b).pos -
        potential (fun j : Fin c.nodes => s.getD j 0) (c.branches.get b).neg)
    | .inductor L => L * s.getD (c.nodes + b) 0
    | _ => 0

/-- Whether the corners have all charges and fluxes that are corners of the ranges `Q`, one for
each branch of the clamped circuit. -/
@[expose] def checkRanges (cert : ClampRegionCert) (c : Netlist) (K : List Clamp)
    (Q : List SignalRange) : Bool :=
  let have_ := cert.corners.map (charges (c.withClamps K))
  Q.length == (c.withClamps K).branches.length && (rangeCorners Q).all fun q => have_.contains q

private theorem realOfList_charges (s : List ℚ) :
    realOfList (c.withClamps K).branches.length (charges (c.withClamps K) s) =
      (c.withClamps K).stored (unknowns c K s).1 (unknowns c K s).2 := by
  funext b
  have : (charges (c.withClamps K) s).getD b 0 = (charges (c.withClamps K) s)[(b : ℕ)]'(by
      simp [charges]) := by simp [charges, List.getD_eq_getElem?_getD]
  rw [realOfList, ofList_apply, this]
  simp only [charges, List.getElem_ofFn, Netlist.stored]
  cases ((c.withClamps K).branches.get b).elem <;>
    simp only [Rat.cast_mul, Rat.cast_sub, cast_potential, Rat.cast_zero] <;> rfl

/-- **Recovery from ranges.** If the corners are those of the ranges `Q` as well, the circuit
recovers from every start with the charge or flux of each branch in its range. **Power-on** is the
case in which all ranges are zero. -/
theorem recovers_of_ranges (h : cert.check c K R u = true) {Q : List SignalRange}
    (hQ : cert.checkRanges c K Q = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {φ₀ : Fin c.nodes → ℝ} {i₀ : Fin (c.withClamps K).branches.length → ℝ}
    (hs : ∀ b : Fin (c.withClamps K).branches.length,
      (c.withClamps K).stored φ₀ i₀ b ∈ (Q.getD b default).toSet) :
    c.RecoversFrom K g (realOfList c.inputs u) (unknowns c K cert.rest).1
      (unknowns c K cert.rest).2 φ₀ i₀ := by
  simp only [checkRanges, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    List.mem_map] at hQ
  refine recovers_of_check h hg (convexHull_mono ?_ (mem_convexHull_rangeCorners hQ.1 hs))
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hQ.2 q hq
  exact ⟨s, hs, (realOfList_charges s).symm⟩

/-! ### Steps of the inputs -/

/-- Whether the corners are steady states between the rails for the corners `W` of the input
ranges `U`, in the same order. -/
@[expose] def checkRests (cert : ClampRegionCert) (c : Netlist) (K : List Clamp)
    (R : Fin K.length → Rails) (U : List SignalRange) : Bool :=
  let W := rangeCorners U
  U.length == c.inputs && W.length == cert.corners.length &&
    (W.zip cert.corners).all fun p => isRest c K p.1 p.2 && (List.finRange K.length).all fun k =>
      let v := { cert with rest := p.2 }.restVoltage c K k
      decide ((R k).lo ≤ v) && decide (v ≤ (R k).hi)

/-- For the state matrix of a region, `A z = 0` only at `z = 0`. -/
private theorem eq_of_mulVec_eq (h : cert.check c K R u = true) {x y : Fin cert.dec.k → ℝ}
    (hxy : (cert.model c K).toSystem.A *ᵥ x = (cert.model c K).toSystem.A *ᵥ y) : x = y := by
  obtain ⟨δ, hδ⟩ := exists_storage h
  have := hδ.rate_le (x - y) 0
  rw [mulVec_sub, hxy] at this
  simp only [sub_self, mulVec_zero, add_zero, dotProduct_zero, mul_zero, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero] at this
  have h₀ : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [hδ.δ_pos]
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - y)]))

/-- Two steady states between the rails for the same inputs have the same state. -/
private theorem state_eq_of_rests (h : cert.check c K R u = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {w : Fin c.inputs → ℝ}
    {s t : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)}
    (hs : c.IsClippedTrajectoryOn K g w (fun _ => s.1) (fun _ => s.2) (Ici 0))
    (hs' : ∀ k, Netlist.clampVoltage s.1 k ∈ Icc ((R k).lo : ℝ) (R k).hi)
    (ht : c.IsClippedTrajectoryOn K g w (fun _ => t.1) (fun _ => t.2) (Ici 0))
    (ht' : ∀ k, Netlist.clampVoltage t.1 k ∈ Icc ((R k).lo : ℝ) (R k).hi) :
    stateMatrix cert c K *ᵥ (Fin.append s.1 s.2 : Fin (c.withClamps K).size → ℝ) =
      stateMatrix cert c K *ᵥ (Fin.append t.1 t.2 : Fin (c.withClamps K).size → ℝ) := by
  obtain ⟨S⟩ := ClampLoopCert.nonempty_coordinates (facts h).1 (fun k => (hg k).continuous) w
  have key (s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ))
      (hs : c.IsClippedTrajectoryOn K g w (fun _ => s.1) (fun _ => s.2) (Ici 0))
      (hs' : ∀ k, Netlist.clampVoltage s.1 k ∈ Icc ((R k).lo : ℝ) (R k).hi) :
      (cert.model c K).toSystem.A *ᵥ S.state (s.1, s.2) = -S.f := by
    have h₁ := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
      (S.hasDerivWithinAt_state _ _ hs 0 le_rfl) (hasDerivWithinAt_const _ _ _)
    have h₂ : (fun k => g k (S.e k - ((cert.model c K).toSystem.C *ᵥ S.state (s.1, s.2)) k)) = 0 :=
      funext fun k => by
        rw [← S.clampVoltage_potentials, ← (S.eq_of_isClippedTrajectoryOn _ _ hs 0 le_rfl).1]
        exact (hg k).eq_zero _ (hs' k)
    rw [field, h₂, mulVec_zero, add_zero] at h₁
    exact eq_neg_of_add_eq_zero_left h₁
  exact (S.state_eq_mulVec s.1 s.2).symm.trans ((eq_of_mulVec_eq h ((key s hs hs').trans
    (key t ht ht').symm)).trans (S.state_eq_mulVec t.1 t.2))

/-- Solutions of affine equations combine. -/
private theorem affine_combination {p q r : ℕ} {F : Matrix (Fin p) (Fin q) ℝ}
    {G : Matrix (Fin p) (Fin r) ℝ} {b₀ : Fin p → ℝ} {x x' : Fin q → ℝ} {y y' : Fin r → ℝ}
    (h : F *ᵥ x + G *ᵥ y + b₀ = 0) (h' : F *ᵥ x' + G *ᵥ y' + b₀ = 0) {a b : ℝ} (hab : a + b = 1) :
    F *ᵥ (a • x + b • x') + G *ᵥ (a • y + b • y') + b₀ = 0 := by
  funext j
  have h₁ := congrFun h j
  have h₂ := congrFun h' j
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h₁ h₂ ⊢
  linear_combination a * h₁ + b * h₂ - b₀ j * hab

/-- The steady states between the rails, with their inputs, form a convex set. -/
private theorem convex_rests (R : Fin K.length → Rails) :
    Convex ℝ {p : (Fin c.inputs → ℝ) ×
        ((Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)) |
      IsRestAt c K p.1 p.2 ∧
        ∀ k, Netlist.clampVoltage p.2.1 k ∈ Icc ((R k).lo : ℝ) (R k).hi} := by
  have hpot (φ φ' : Fin c.nodes → ℝ) (a b : ℝ) (p : ℕ) :
      potential (a • φ + b • φ') p = a * potential φ p + b * potential φ' p := by
    simp [potential_eq_sum, Finset.sum_add_distrib, Finset.mul_sum, ite_add_zero]
  rintro ⟨w, s⟩ ⟨hw, hs⟩ ⟨w', s'⟩ ⟨hw', hs'⟩ a b ha hb hab
  refine ⟨?_, fun k => ?_⟩
  · have happ {p q : ℕ} (x x' : Fin p → ℝ) (y y' : Fin q → ℝ) :
        Fin.append (a • x + b • x') (a • y + b • y') =
          a • Fin.append x y + b • Fin.append x' y' :=
      funext (Fin.addCases (fun j => by simp) fun j => by simp)
    have h₁ := happ s.1 s'.1 s.2 s'.2
    have h₂ := happ w w' (0 : Fin K.length → ℝ) 0
    simp only [smul_zero, add_zero] at h₂
    exact (congrArg₂ (fun x y => (c.withClamps K).mna.F *ᵥ x + (c.withClamps K).mna.G *ᵥ y +
      (c.withClamps K).mna.b) h₁ h₂).trans (affine_combination hw hw' hab)
  · have h₁ : Netlist.clampVoltage (a • s.1 + b • s'.1) k =
        a • Netlist.clampVoltage s.1 k + b • Netlist.clampVoltage s'.1 k := by
      simp only [Netlist.clampVoltage, hpot, smul_eq_mul]
      ring
    exact h₁ ▸ convex_Icc _ _ (hs k) (hs' k) ha hb hab

/-- **Recovery after a step of the inputs.** Let the corners be steady states for the corners of
the input ranges `U`. For all inputs `w` in these ranges there is a steady state in which no clamp
acts; and from every such state the circuit recovers when the inputs step to `u`. -/
theorem recovers_of_rests (h : cert.check c K R u = true) {U : List SignalRange}
    (hU : cert.checkRests c K R U = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {w : Fin c.inputs → ℝ} (hw : c.InputsWithin U w) :
    (∃ φ₀ i₀, c.IsClippedTrajectoryOn K g w (fun _ => φ₀) (fun _ => i₀) (Ici 0) ∧
      ∀ k, Netlist.clampVoltage φ₀ k ∈ Icc ((R k).lo : ℝ) (R k).hi) ∧
    ∀ φ₀ i₀, c.IsClippedTrajectoryOn K g w (fun _ => φ₀) (fun _ => i₀) (Ici 0) →
      (∀ k, Netlist.clampVoltage φ₀ k ∈ Icc ((R k).lo : ℝ) (R k).hi) →
      c.RecoversFrom K g (realOfList c.inputs u) (unknowns c K cert.rest).1
        (unknowns c K cert.rest).2 φ₀ i₀ := by
  simp only [checkRests, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq] at hU
  obtain ⟨⟨hlen, hlen'⟩, hrest⟩ := hU
  set T := (fun p : List ℚ × List ℚ => (realOfList c.inputs p.1, unknowns c K p.2)) ''
    {p | p ∈ (rangeCorners U).zip cert.corners}
  -- a steady state for `w` in the convex hull of the corners
  have hmem : w ∈ convexHull ℝ (LinearMap.fst ℝ _ _ '' T) := by
    refine convexHull_mono ?_ (mem_convexHull_rangeCorners hlen hw)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj' : j < ((rangeCorners U).zip cert.corners).length := by simp; omega
    exact ⟨_, ⟨_, List.getElem_mem hj', rfl⟩, by simp⟩
  rw [← LinearMap.image_convexHull] at hmem
  obtain ⟨⟨_, s⟩, hs, rfl⟩ := hmem
  obtain ⟨hs₁, hs₂⟩ := convexHull_min (t := _) (by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨isRestAt_of_isRest (hrest p hp).1, fun k => ?_⟩
    have := (hrest p hp).2 k
    rw [← cast_restVoltage (cert := { cert with rest := p.2 })]
    exact ⟨Rat.cast_le.2 this.1, Rat.cast_le.2 this.2⟩) (convex_rests (c := c) R) hs
  have hsc : s ∈ convexHull ℝ (unknowns c K '' {s | s ∈ cert.corners}) := by
    have := mem_image_of_mem (LinearMap.snd ℝ _ _) hs
    rw [LinearMap.image_convexHull] at this
    refine convexHull_mono ?_ this
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.2, (List.of_mem_zip hp).2, rfl⟩
  have hc := (facts h).1
  simp only [ClampLoopCert.check, Bool.and_eq_true] at hc
  have hst := hs₁.isClippedTrajectoryOn hc.1.1.1.2 fun k => (hg k).eq_zero _ (hs₂ k)
  exact ⟨⟨s.1, s.2, hst, hs₂⟩, fun φ₀ i₀ h₀ h₀' => recovers_of_state_eq h hg hsc
    (state_eq_of_rests h hg (s := (φ₀, i₀)) h₀ h₀' hst hs₂)⟩

end ClampRegionCert

end Cslib.Electrical
