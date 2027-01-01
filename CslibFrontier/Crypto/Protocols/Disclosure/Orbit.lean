/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.Zero
import Mathlib.Algebra.Group.Units.Equiv

/-!
# When does random relabeling have the full error of its source?

A client chooses a configuration. The protocol shuffles it by a random group element
and releases only its orbit to the simulator. The action may have several orbits.
For example, repeated labels may make many shuffles indistinguishable.

One configuration on which the group acts freely suffices for an exact privacy criterion
for **all** sources. Conversely, on a nonempty space with no such configuration, the
deterministic identity shuffle admits a better bound. This is an independent application
of the probe criterion. The general characterization does not assume a private test.
The threshold for words uses the classical base size of a symmetric group in its natural action.
-/

public section

namespace Cslib.Crypto.Disclosure

open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

universe u

/-- Shuffle a configuration and disclose its orbit. -/
@[expose] def shuffle (G X : Type u) [Group G] [MulAction G X] :
    Disclosure X G X (Quotient (MulAction.orbitRel G X)) :=
  round (Quotient.mk _) fun x g => g • x

variable {G X : Type u} [Group G] [MulAction G X] [Fintype G]

/-- Every input in the same orbit induces the same reference transcript law. -/
theorem shuffle_private : (shuffle G X).Private (PMF.uniformOfFintype G) 0 := by
  let view (x : X) := (PMF.uniformOfFintype G).map fun g => g • x
  have he : ∀ a b, MulAction.orbitRel G X a b → view a = view b := by
    rintro _ b ⟨g, rfl⟩
    have hu := uniformOfFintype_map_equiv (Equiv.mulRight g)
    unfold view
    conv_rhs => rw [← hu, PMF.map_comp]
    simp [Function.comp_def, mul_smul]
  exact ⟨Quotient.lift view he, fun x => CloseTo.refl (view x)⟩

/-- It suffices that *one* configuration distinguish all group elements. The private
challenge randomly moves that configuration. For any fixed reply, even outside the
chosen orbit, division by a uniform challenge is uniform. -/
noncomputable def shuffleProbe {x : X} (hx : Function.Injective (fun g : G => g • x)) :
    (shuffle G X).Probe (PMF.uniformOfFintype G) where
  Seed := G
  draw := PMF.uniformOfFintype G
  ask a := a • x
  read a v := Function.invFun (fun g : G => g • x) v / a
  hidden a b _ := Quotient.sound ⟨a * b⁻¹, by simp [mul_smul]⟩
  recover a r := by
    change Function.invFun (fun g : G => g • x) (r • a • x) / a = r
    rw [← mul_smul, Function.leftInverse_invFun hx (r * a), mul_div_cancel_right]
  blind v := uniformOfFintype_map_equiv (Equiv.divLeft _)

private theorem two_preimages (hn : ¬ ∃ x : X, Function.Injective (fun g : G => g • x))
    (x : X) :
    2 * (Fintype.card G : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype G).map fun g => g • x) x := by
  classical
  have hc : ¬ Function.Injective (fun g : G => g • x) := fun h => hn ⟨x, h⟩
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hc
  have h : (a⁻¹ * b) • x = x := by rw [mul_smul, ← show a • x = b • x from hab, inv_smul_smul]
  have : Nontrivial {g : G // g • x = x} :=
    ⟨⟨⟨1, one_smul _ _⟩, ⟨a⁻¹ * b, h⟩, fun he => hne
      (inv_mul_eq_one.mp (congrArg Subtype.val he).symm)⟩⟩
  rw [uniformOfFintype_map_apply, div_eq_mul_inv, Nat.card_eq_fintype_card]
  gcongr
  exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial {g : G // g • x = x}›

/-- Without a free orbit, the uniform simulator visits each input at least twice.
On a nonempty space this beats the source error for the identity shuffle. -/
theorem shuffle_identity_of_no_free_orbit
    (hn : ¬ ∃ x : X, Function.Injective (fun g : G => g • x)) :
    (shuffle G X).Private (PMF.pure 1) (1 - 2 * (Fintype.card G : ℝ≥0)⁻¹) := by
  obtain ⟨s, hs⟩ := shuffle_private (G := G) (X := X)
  refine ⟨s, fun x => CloseTo.symm ?_⟩
  rw [← eq_of_closeTo_zero (hs x)]
  change CloseTo ((PMF.uniformOfFintype G).map fun g => g • x) ((PMF.pure (1 : G)).map
    fun g => g • x) _
  rw [PMF.pure_map, one_smul, closeTo_pure_iff, toOuterMeasure_compl,
    PMF.toOuterMeasure_apply_singleton]
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_mul, ENNReal.coe_ofNat,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  exact tsub_le_tsub_left (two_preimages hn x) _

/-- A structural characterization. The same tolerance works on transcripts and coins
for every source exactly when at least one orbit is free. -/
theorem shuffle_exact_iff [Nonempty X] :
    (∀ (μ : PMF G) (ε : ℝ≥0), (shuffle G X).Private μ ε ↔
      CloseTo μ (PMF.uniformOfFintype G) ε) ↔
      ∃ x : X, Function.Injective (fun g : G => g • x) := by
  refine ⟨fun h => ?_, fun ⟨_, hx⟩ _ _ => (shuffleProbe hx).private_iff shuffle_private⟩
  by_contra hn
  obtain ⟨x⟩ := ‹Nonempty X›
  have hle := (h _ _ |>.mp (shuffle_identity_of_no_free_orbit hn)).symm
  rw [closeTo_pure_iff, toOuterMeasure_compl, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_mul,
    ENNReal.coe_ofNat, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ENNReal.coe_natCast] at hle
  have htwo := (two_preimages hn x).trans (PMF.coe_le_one _ x)
  apply (not_lt_of_ge hle)
  apply (ENNReal.cancel_of_ne (by finiteness)).tsub_lt_tsub_left_of_le htwo
  rw [two_mul]
  exact ENNReal.lt_add_right (ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))
    (ENNReal.inv_ne_zero.mpr (by finiteness))

/-- A single permutation relabels a length-`k` word on `n + 1` symbols. Its statistical
simulation error equals the source error for every distribution precisely at lengths
`k ≥ n`. One missing symbol is forced by bijectivity. Two missing symbols can be swapped. -/
theorem relabel_exact_iff (n k : ℕ) :
    (∀ (μ : PMF (Equiv.Perm (Fin (n + 1)))) (ε : ℝ≥0),
      (shuffle _ (Fin k → Fin (n + 1))).Private μ ε ↔
        CloseTo μ (PMF.uniformOfFintype _) ε) ↔ n ≤ k := by
  rw [shuffle_exact_iff]
  constructor
  · rintro ⟨x, hx⟩
    by_contra! h
    let s := Finset.univ.image x
    have hc : s.card ≤ k := Finset.card_image_le.trans (by simp)
    have hm : 1 < sᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      lia
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hm
    simp only [s, Finset.mem_compl, Finset.mem_image, Finset.mem_univ,
      true_and, not_exists] at hi hj
    have he : Equiv.swap i j = (1 : Equiv.Perm (Fin (n + 1))) :=
      hx (funext fun a => Equiv.swap_apply_of_ne_of_ne (hi a) (hj a))
    exact hij (by simpa using congrArg (fun e => e i) he.symm)
  · intro hn
    let x (i : Fin k) : Fin (n + 1) :=
      if h : i.val < n then ⟨i.val, Nat.lt_succ_of_lt h⟩ else Fin.last n
    refine ⟨x, fun f g h => ?_⟩
    have hfg (i : Fin (n + 1)) (hi : i.val < n) : f i = g i := by
      let j : Fin k := ⟨i.val, hi.trans_le hn⟩
      have hj : x j = i := by simp [x, j, hi]
      rw [← hj]
      exact congrFun h j
    apply Equiv.ext
    intro i
    obtain ⟨j, hj⟩ := g.surjective (f i)
    by_cases hi : i.val < n
    · exact hfg i hi
    by_cases hjn : j.val < n
    · have he := f.injective (hj.symm.trans (hfg j hjn).symm)
      exact he ▸ hj.symm
    have he : j = i := Fin.ext (by lia)
    exact he ▸ hj.symm

-- With three symbols a single slot cannot distinguish the two unseen permutations,
-- whereas two differently labeled slots determine the whole permutation.
private example :
    let exactAt := fun k : ℕ => ∀ (μ : PMF (Equiv.Perm (Fin 3))) (ε : ℝ≥0),
      (shuffle _ (Fin k → Fin 3)).Private μ ε ↔ CloseTo μ (PMF.uniformOfFintype _) ε
    ¬ exactAt 1 ∧ exactAt 2 :=
  ⟨mt (relabel_exact_iff 2 1).mp (by decide), (relabel_exact_iff 2 2).mpr le_rfl⟩

end Cslib.Crypto.Disclosure
