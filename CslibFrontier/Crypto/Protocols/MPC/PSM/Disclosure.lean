/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure
public import CslibFrontier.Crypto.Protocols.MPC.PSM.Concrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.EventCalculus
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-!
# Exact statistical privacy for private simultaneous messages

The addition and equality protocols from `PSM` admit probes. Their existing perfect
simulators give the upper bounds. The probes give matching lower bounds for every
replacement law, even jointly across an adaptive pair of calls.

We use the existing schemes named `fknAddPSM` and `fknEqPSM` in the PSM model of
[FeigeKilianNaor1994]. The probe and composition arguments are independent derivations.
See the manual's statistical simulation workflow for the comparison with prior work.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

universe u v

/-- Apply the exact criterion directly to the library's existing statistical privacy
predicate. No simulation witnesses or message distributions have to be translated. -/
theorem PSMScheme.IsPerfectlyPrivate.withRandDist_iff {ι : Type v} {X M : ι → Type u}
    {R : Type (max u v)} {Y : Type*} {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    (h : S.IsPerfectlyPrivate f) (p : (Disclosure.round f S.msg).Probe S.randDist)
    {μ : PMF R} {ε : ℝ≥0} :
    (S.withRandDist μ).IsStatisticallyPrivate f ε ↔ CloseTo μ S.randDist ε :=
  p.private_iff ((S.isPerfectlyPrivate_iff_isStatisticallyPrivate_zero f).mp h)

/-- A private zero-sum decomposition recovers the additive mask. For a fixed reply,
the first coordinate translated by the challenge is uniform. -/
noncomputable def fknAddProbe (G : Type*) [AddCommGroup G] [Fintype G] :
    (Disclosure.round (fun x : Fin 2 → G => x 0 + x 1) (fknAddPSM G).msg).Probe
      (PMF.uniformOfFintype G) where
  Seed := G
  draw := PMF.uniformOfFintype G
  ask a := ![-a, a]
  read a v := a + v 0
  hidden a b _ := by
    change -a + a = -b + b
    simp
  recover a r := by
    change a + (-a + r) = r
    simp
  blind v := uniformOfFintype_map_equiv (Equiv.addRight (v 0))

section Equality

variable {F : Type*} [Field F] [DecidableEq F]

/-- Extend the inverse to zero-sum replies. They cannot occur on a real unequal pair,
but a simulator is free to return one. -/
private def asUnit (t : F) : Fˣ := if h : t = 0 then 1 else Units.mk0 t h

private def decodeEq (v : Fin 2 → F) (a : Fˣ × F) : Fˣ × F :=
  let c := asUnit (v 0 + v 1) / a.1
  (c, v 0 - (c : F) * a.2)

private theorem decodeEq_injective (v : Fin 2 → F) : Function.Injective (decodeEq v) := by
  rintro ⟨d, x⟩ ⟨d', x'⟩ h
  simp only [decodeEq, Prod.mk.injEq] at h
  have hd : d = d' := by simpa [div_eq_mul_inv] using h.1
  subst d'
  exact Prod.ext rfl (mul_left_cancel₀ (Units.ne_zero _) (sub_right_inj.mp h.2))

/-- Pick a uniform nonzero difference and an independent uniform first input. The public
answer is always false. The sum of the two replies determines the multiplier once the
difference is known, and the first reply then determines the additive mask. -/
noncomputable def fknEqProbe (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Disclosure.round (fun x : Fin 2 → F => decide (x 0 = x 1)) (fknEqPSM F).msg).Probe
      (PMF.uniformOfFintype (Fˣ × F)) where
  Seed := Fˣ × F
  draw := PMF.uniformOfFintype _
  ask a := ![a.2, a.2 - (a.1 : F)]
  read a v := decodeEq v a
  hidden a b _ := by
    change decide (a.2 = a.2 - (a.1 : F)) = decide (b.2 = b.2 - (b.1 : F))
    simp [eq_sub_iff_add_eq, a.1.ne_zero, b.1.ne_zero]
  recover := by
    rintro ⟨d, x⟩ ⟨c, r⟩
    have h : (c : F) * x + r + (-((c : F) * (x - (d : F))) - r) = ↑(c * d) := by
      rw [Units.val_mul]
      ring
    have hu : asUnit (↑(c * d) : F) = c * d := by
      apply Units.ext
      simp only [asUnit, dite_eq_right (c * d).ne_zero, Units.val_mk0]
    change decodeEq ![(c : F) * x + r, -((c : F) * (x - (d : F))) - r] (d, x) = (c, r)
    simp only [decodeEq, Matrix.cons_val_zero, Matrix.cons_val_one, h, hu, mul_div_cancel_right]
    simp
  blind v := uniformOfFintype_map_equiv
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (decodeEq_injective v)))

end Equality

section Composition

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F] {ε : ℝ≥0}

/-- An equality test followed by an addition whose inputs can be chosen from the entire
equality transcript. Only the Boolean result and then the sum go to the simulator. -/
@[expose] noncomputable def fknEqThenAdd (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    Disclosure ((Fin 2 → F) × ((Fin 2 → F) → Fin 2 → F)) ((Fˣ × F) × F)
      ((Fin 2 → F) × (Fin 2 → F)) (Bool × F) :=
  (Disclosure.round (fun x : Fin 2 → F => decide (x 0 = x 1)) (fknEqPSM F).msg).seq
    (Disclosure.round (fun y : Fin 2 → F => y 0 + y 1) (fknAddPSM F).msg)

/-- An exact criterion on the *joint* source. A strategy may be chosen separately for
each source, but must be online and work for all contingent plans. -/
theorem fknEqThenAdd_private_iff {π : PMF ((Fˣ × F) × F)} :
    (fknEqThenAdd F).Private π ε ↔ CloseTo π (PMF.uniformOfFintype _) ε := by
  have he : (Disclosure.round (fun x : Fin 2 → F => decide (x 0 = x 1))
      (fknEqPSM F).msg).Private (PMF.uniformOfFintype _) 0 :=
    ((fknEqPSM F).isPerfectlyPrivate_iff_isStatisticallyPrivate_zero _).mp (fknEqPSM_private F)
  have ha : (Disclosure.round (fun x : Fin 2 → F => x 0 + x 1)
      (fknAddPSM F).msg).Private (PMF.uniformOfFintype _) 0 :=
    ((fknAddPSM F).isPerfectlyPrivate_iff_isStatisticallyPrivate_zero _).mp (fknAddPSM_private F)
  rw [← uniformOfFintype_prod]
  apply ((fknEqProbe F).seq (fknAddProbe F)).private_iff
  simpa using he.seq ha

/-- Refresh the mask from the equality call with an independent offset `z`. -/
@[expose] noncomputable def refreshMask (z : F) : PMF ((Fˣ × F) × F) :=
  (PMF.uniformOfFintype (Fˣ × F)).map fun cr => (cr, cr.2 + z)

/-- Each call individually uses its prescribed uniform law, even with no refresh. -/
theorem refreshMask_marginals (z : F) :
    (refreshMask z).map Prod.fst = PMF.uniformOfFintype _ ∧
      (refreshMask z).map Prod.snd = PMF.uniformOfFintype _ := by
  constructor
  · rw [refreshMask, PMF.map_comp]
    exact PMF.map_id _
  · rw [refreshMask, PMF.map_comp]
    exact (PMF.map_comp Prod.snd (PMF.uniformOfFintype (Fˣ × F)) (Equiv.addRight z)).symm.trans
      (by rw [uniformOfFintype_prod_map_snd, uniformOfFintype_map_equiv])

private theorem refreshMask_uniform :
    (PMF.uniformOfFintype F).bind refreshMask = PMF.uniformOfFintype ((Fˣ × F) × F) := by
  unfold refreshMask PMF.map
  rw [PMF.bind_comm, ← uniformOfFintype_prod (Fˣ × F) F]
  congr 1 with cr : 1
  have h := uniformOfFintype_map_equiv (Equiv.addLeft cr.2)
  exact (PMF.map_comp (Equiv.addLeft cr.2) (PMF.uniformOfFintype F) (Prod.mk cr)).symm.trans
    (by rw [h])

/-- The optimal error of the adaptive pair is exactly the bias of the independent
refresh. Subtracting the old mask recovers the offset. -/
theorem fknEqThenAdd_refresh_iff (noise : PMF F) :
    (fknEqThenAdd F).Private (noise.bind refreshMask) ε ↔
      CloseTo noise (PMF.uniformOfFintype F) ε := by
  rw [fknEqThenAdd_private_iff, ← refreshMask_uniform]
  refine ⟨fun h => ?_, fun h => h.bind_left refreshMask⟩
  have hsub (z : F) : (refreshMask z).map (fun p => p.2 - p.1.2) = PMF.pure z := by
    simp only [refreshMask, PMF.map_comp, Function.comp_def, add_sub_cancel_left]
    exact PMF.map_const _ _
  simpa only [PMF.map_bind, hsub, PMF.bind_pure] using h.map (fun p => p.2 - p.1.2)

/-- The entire adaptive experiment with a refresh reduces, in both directions and
with no change of error, to a single existing PSM game using just the refresh law. -/
theorem fknEqThenAdd_iff_add (noise : PMF F) :
    (fknEqThenAdd F).Private (noise.bind refreshMask) ε ↔
      ((fknAddPSM F).withRandDist noise).IsStatisticallyPrivate (fun x => x 0 + x 1) ε :=
  (fknEqThenAdd_refresh_iff noise).trans
    ((fknAddPSM_private F).withRandDist_iff (fknAddProbe F)).symm

/-- With a reused mask both marginals are uniform, but the least possible simulation
error is `1 - 1 / |F|`, including when the simulator knows that the mask was reused. -/
theorem fknEqThenAdd_reuse_iff :
    (fknEqThenAdd F).Private (refreshMask 0) ε ↔ 1 - (Fintype.card F : ℝ≥0)⁻¹ ≤ ε := by
  rw [← PMF.pure_bind (0 : F) refreshMask, fknEqThenAdd_refresh_iff,
    show CloseTo (PMF.pure (0 : F)) (PMF.uniformOfFintype F) ε ↔
      CloseTo (PMF.uniformOfFintype F) (PMF.pure 0) ε from ⟨CloseTo.symm, CloseTo.symm⟩,
    closeTo_pure_iff, toOuterMeasure_compl, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, ← ENNReal.coe_le_coe (r := (1 : ℝ≥0) - _), ENNReal.coe_sub,
    ENNReal.coe_one, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ENNReal.coe_natCast]

-- A nonconstant continuation. At these coins the replies are (3, 4), then (2, 0) mod 5.
section Example

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private example :
    let v := (fknEqThenAdd (ZMod 5)).view
      (![1, 4], fun w => ![w 1, w 0]) ((1, 2), 3)
    v.1 0 = 3 ∧ v.1 1 = 4 ∧ v.2 0 = 2 ∧ v.2 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private example :
    ¬ (fknEqThenAdd (ZMod 5)).Private (refreshMask 0) 0 := by
  rw [fknEqThenAdd_reuse_iff, ZMod.card]
  rw [tsub_le_iff_right, zero_add, ← NNReal.coe_le_coe]
  norm_num

end Example

end Composition

end Cslib.Crypto.Protocols.MPC
