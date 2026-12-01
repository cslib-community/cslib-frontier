/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.TangentCone

/-!
# Classes of Hadamard spaces and their tangent cones

A *Hadamard class* (`Cslib.CAT0.HadamardClass`) is a class of complete CAT(0) spaces closed under
positive rescaling, closed convex subsets and pointed ultralimits along the hyperfilter of `ℕ`: the
closure properties of the classes of Hadamard spaces in [OpenAI2026HamiltonianPermanent,
Sections 6 and 7] (the product theorem supplies classes without ports with these properties and
finite `ℓ²` products).

**Tangent cones in the class** [OpenAI2026HamiltonianPermanent, Section 7.4]
(`Cslib.CAT0.HadamardClass.exists_tangentCone`): every point `o` of a member has a tangent cone
in the class, a Euclidean cone with a logarithm map that sends distances to `o` to norms, does not
increase distances, and sends points with barycenter `o` to centered points. The paper's proof
realizes the cone in the ultralimit of the rescalings by integers `k → ∞`
(`Cslib.CAT0.Tangent.Space`); its image is closed and convex
(`Cslib.CAT0.Tangent.mid_mem_space`), and the first variation of the mean squared distance at the
barycenter gives centering (`Cslib.CAT0.Tangent.centered_logS`).

## Main definitions

* `Cslib.CAT0.HadamardClass`: a class with the closure properties.

## Main results

* `Cslib.CAT0.HadamardClass.exists_tangentCone`: Section 7.4.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 6, 7 and
  7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter

namespace Cslib

namespace CAT0

/-- A class of complete CAT(0) spaces closed under positive rescaling, closed convex subsets (closed
subsets containing a midpoint of any two of their points) and pointed ultralimits along the
hyperfilter of `ℕ`. -/
structure HadamardClass where
  /-- Membership in the class. -/
  Mem : (Y : Type) → [MetricSpace Y] → Prop
  cat0 : ∀ (Y : Type) [MetricSpace Y], Mem Y → CompleteCAT0Space Y
  rescale : ∀ (Y : Type) [MetricSpace Y] (c : ℝ) [Fact (0 < c)], Mem Y → Mem (Rescaled c Y)
  convex : ∀ (Y : Type) [MetricSpace Y] (S : Set Y), Mem Y → IsClosed S →
    (∀ x ∈ S, ∀ z ∈ S, ∃ m ∈ S, IsPointAt x z (1 / 2) m) → Mem S
  ultralimit : ∀ (X : ℕ → Type) [∀ k, MetricSpace (X k)] (o : ∀ k, X k), (∀ k, Mem (X k)) →
    Mem (Ultralimit (hyperfilter ℕ) o)

namespace HadamardClass

variable (M : HadamardClass)

/-- The blow-up of a member at a point is a member. -/
theorem mem_blow {Y : Type} [MetricSpace Y] (hY : M.Mem Y) (o : Y) :
    haveI := M.cat0 Y hY
    M.Mem (Tangent.Blow o) :=
  haveI := M.cat0 Y hY
  M.ultralimit (Tangent.Scaled Y) _ fun k => M.rescale Y ((k : ℝ) + 1) hY

/-- The tangent cone of a member at a point is a member. -/
theorem mem_space {Y : Type} [MetricSpace Y] (hY : M.Mem Y) (o : Y) :
    haveI := M.cat0 Y hY
    M.Mem (Tangent.Space o) := by
  have := M.cat0 Y hY
  have := Tangent.completeCAT0Space_blow o
  exact M.convex _ _ (M.mem_blow hY o) isClosed_closure fun x hx z hz =>
    ⟨mid x z, Tangent.mid_mem_space o hx hz, isPointAt_mid x z⟩

/-- **Tangent cones in the class** [OpenAI2026HamiltonianPermanent, Section 7.4]: every point `o`
of a member has a tangent cone in the class, a Euclidean cone with a logarithm map that sends the
distance to `o` to the norm, does not increase distances, and sends points with barycenter `o` to
centered points. -/
theorem exists_tangentCone {Y : Type} [MetricSpace Y] (hY : M.Mem Y) (o : Y) :
    ∃ (C : Type) (_ : MetricSpace C) (K : EuclideanCone C) (log : Y → C), M.Mem C ∧
      (∀ y, dist K.tip (log y) = dist o y) ∧ (∀ y y', dist (log y) (log y') ≤ dist y y') ∧
      ∀ {n : ℕ} (v : Fin n → Y), IsBarycenter (fun _ => (1 : ℝ)) v o →
        K.Centered (log ∘ v) := by
  have := M.cat0 Y hY
  exact ⟨Tangent.Space o, inferInstance, Tangent.euclideanCone o, Tangent.logS o,
    M.mem_space hY o, Tangent.dist_tipS_logS o, Tangent.dist_logS_le o,
    fun v hb => Tangent.centered_logS o v hb⟩

end HadamardClass

end CAT0

end Cslib
