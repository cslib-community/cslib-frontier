/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2
public import CslibFrontier.Foundations.GroupTheory.SL2FpPrincipalSeries
public import Mathlib.RepresentationTheory.Irreducible
import CslibFrontier.Foundations.GroupTheory.SL2FpWeilRep
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination

/-!
# Exact Faithful Irrep Floor `D_faith(SL₂(𝔽_p))` for Odd Primes

Dichotomy: `p ≡ 3 (mod 4) ↦ (p + 1) / 2` (`7 → 4`); `p ≡ 1 (mod 4) ↦ (p - 1) / 2` (`5 → 2`).
-/

public section

namespace Cslib.GroupTheory

/-- Minimal dimension `D_faith(SL₂(𝔽_p))` of a faithful irreducible complex representation. -/
@[expose] noncomputable def sl2MinFaithfulIrrepDim (p : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ ρ : Representation ℂ (SL2ZMod p) (Fin d → ℂ),
    Function.Injective ρ ∧ ρ.IsIrreducible}

private lemma neg_id_ne_one {p : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (SL2ZMod p) V} (hneg : ∀ v, ρ (-1) v = -v)
    {U : Subrepresentation ρ} (hne : U.toSubmodule ≠ ⊥) : U.toRepresentation (-1) ≠ 1 := fun h => by
  obtain ⟨⟨f, hf⟩, hf0⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hne)
  have h1 : -f = f := by
    simpa [Subrepresentation.toRepresentation, hneg, one_apply_eq_self] using
      congrArg (fun φ : U.toSubmodule →ₗ[ℂ] U.toSubmodule => (φ ⟨f, hf⟩).val) h
  exact hf0 (Subtype.ext ((smul_eq_zero.mp (show (2 : ℂ) • f = 0 by
    rw [two_smul, ← neg_add_cancel f, h1])).resolve_left two_ne_zero))

private lemma isIrreducible_of_subrep_finrank_ge {p d : ℕ} (hd : 0 < d)
    {ρ : Representation ℂ (SL2ZMod p) (Fin d → ℂ)}
    (hge : ∀ U : Subrepresentation ρ, U.toSubmodule ≠ ⊥ → d ≤ Module.finrank ℂ U.toSubmodule) :
    ρ.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun h => by
    have h0 : (⊥ : Submodule ℂ (Fin d → ℂ)) = ⊤ := congrArg (·.toSubmodule) h
    have h1 : Module.finrank ℂ (⊥ : Submodule ℂ (Fin d → ℂ)) =
        Module.finrank ℂ (⊤ : Submodule ℂ (Fin d → ℂ)) := by rw [h0]
    rw [finrank_bot, finrank_top, Module.finrank_fin_fun] at h1; omega⟩⟩
  refine ⟨fun U => (em (U.toSubmodule = ⊥)).imp Subrepresentation.ext fun hne => ?_⟩
  apply Subrepresentation.ext; apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by rw [Module.finrank_fin_fun]; exact hge U hne)

/-- **Lower bound (`p ≡ 3 mod 4`):** Any finite-dimensional complex representation `ρ` of
`SL₂(𝔽_p)` with `ρ (-1) ≠ 1` has dimension at least `(p + 1) / 2`. -/
theorem finrank_ge_half_add_one_of_neg_one_ne {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (SL2ZMod p) V) (hneg : ρ (-1) ≠ 1) :
    (p + 1) / 2 ≤ Module.finrank ℂ V := by
  let W : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker (ρ (-1) + LinearMap.id)
      apply_mem_toSubmodule g v hv := by
        have hc : ρ (-1) (ρ g v) = ρ g (ρ (-1) v) := congrArg (· v)
          (by rw [← map_mul, ← map_mul]; congr 1; simp : ρ (-1) * ρ g = ρ g * ρ (-1))
        simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hv ⊢
        rw [hc, ← map_add, hv, map_zero] }
  have hWneg : W.toRepresentation (-1) = (-1 : ℂ) • LinearMap.id := by
    ext ⟨v, hv⟩; simpa [Subrepresentation.toRepresentation] using eq_neg_of_add_eq_zero_left hv
  have hWne : W.toSubmodule ≠ ⊥ := fun hbot => hneg <| by
    ext v
    have hsq : ρ (-1) (ρ (-1) v) = v := congrArg (fun f : V →ₗ[ℂ] V => f v)
      (by rw [← map_mul]; simp : ρ (-1) * ρ (-1) = 1)
    have hm : ρ (-1) v - v ∈ W.toSubmodule := by simp [W, hsq]
    rw [hbot, Submodule.mem_bot] at hm; exact sub_eq_zero.mp hm
  have hWeven : Even (Module.finrank ℂ W.toSubmodule) := by
    obtain ⟨A, B, hAB⟩ := sl2_exists_commutator_eq_neg_one p
    have hU : ∀ g, (W.toRepresentation g).det * (W.toRepresentation g⁻¹).det = 1 := fun g => by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    have hdet : (W.toRepresentation (-1)).det = 1 := by
      rw [← hAB, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      linear_combination (W.toRepresentation B).det * (W.toRepresentation B⁻¹).det * hU A + hU B
    rw [hWneg, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hdet
  have hWnt : W.toRepresentation (-1) ≠ 1 := fun h => by
    obtain ⟨w, hw⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hWne)
    have h1 : -w = w := by simpa [one_apply_eq_self] using congrArg (· w) (hWneg.symm.trans h)
    exact hw ((smul_eq_zero.mp (show (2 : ℂ) • w = 0 by
      rw [two_smul, ← neg_add_cancel w, h1])).resolve_left two_ne_zero)
  have hfrob : (p - 1) / 2 ≤ Module.finrank ℂ W.toSubmodule := by
    simpa [ZMod.card] using (isQuasirandomGroup_iff_forall_nontrivial_rep.mp
      (isQuasirandomGroup_sl2_odd (ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega))) ℂ
      W.toSubmodule W.toRepresentation ⟨-1, hWnt⟩
  have hle := Submodule.finrank_le W.toSubmodule; rcases hWeven with ⟨k, hk⟩; omega

/-- **Exact faithful irrep floor (`p ≡ 3 mod 4`):** `D_faith(SL₂(𝔽_p)) = (p + 1) / 2`. -/
theorem sl2MinFaithfulIrrepDim_eq_half_add_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    sl2MinFaithfulIrrepDim p = (p + 1) / 2 := by
  obtain ⟨V, _, _, _, ρV, Wp, Wm, hVfin, hVneg, hWp_ne, hWm_ne, hdisj, hWp_inj⟩ :=
    exists_quadPrincipal_eigenspace_split p hp4
  have hWp_ge := finrank_ge_half_add_one_of_neg_one_ne hp4 Wp.toRepresentation
    (neg_id_ne_one hVneg hWp_ne)
  have hWm_ge := finrank_ge_half_add_one_of_neg_one_ne hp4 Wm.toRepresentation
    (neg_id_ne_one hVneg hWm_ne)
  have hWp_dim : Module.finrank ℂ Wp.toSubmodule = (p + 1) / 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Wp.toSubmodule Wm.toSubmodule
    rw [hdisj, finrank_bot, add_zero] at hsum
    have := Submodule.finrank_le (Wp.toSubmodule ⊔ Wm.toSubmodule); omega
  have : Module.Free ℂ Wp.toSubmodule := Module.Free.of_divisionRing ℂ Wp.toSubmodule
  let eW := (Module.finBasisOfFinrankEq ℂ Wp.toSubmodule hWp_dim).equivFun
  let ρ := transportRep Wp.toRepresentation eW
  have hρ_inj : Function.Injective ρ := transportRep_injective eW hWp_inj
  have hρ_neg : ∀ v, ρ (-1) v = -v := fun v => by
    change eW (Wp.toRepresentation (-1) (eW.symm v)) = -v
    rw [show Wp.toRepresentation (-1) (eW.symm v) = -(eW.symm v) from Subtype.ext (hVneg _),
      map_neg, LinearEquiv.apply_symm_apply]
  have hρ_irr := isIrreducible_of_subrep_finrank_ge (by omega) fun U hne =>
    finrank_ge_half_add_one_of_neg_one_ne hp4 U.toRepresentation (neg_id_ne_one hρ_neg hne)
  refine le_antisymm (Nat.sInf_le ⟨ρ, hρ_inj, hρ_irr⟩) (le_csInf ⟨_, ρ, hρ_inj, hρ_irr⟩ ?_)
  rintro d ⟨σ, hσ, _⟩
  simpa [Module.finrank_fin_fun] using finrank_ge_half_add_one_of_neg_one_ne hp4 σ
    (by simpa [map_one] using hσ.ne (sl2_neg_one_ne_one (by omega)))

/-- Concrete certification at `p = 7`: `D_faith(SL₂(𝔽₇)) = 4`. -/
theorem sl2MinFaithfulIrrepDim_seven : sl2MinFaithfulIrrepDim 7 = 4 :=
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩; sl2MinFaithfulIrrepDim_eq_half_add_one 7 (by decide)

/-- **Exact faithful irrep floor (`p ≡ 1 mod 4`):** `D_faith(SL₂(𝔽_p)) = (p - 1) / 2`. -/
theorem sl2MinFaithfulIrrepDim_eq_half_sub_one (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    sl2MinFaithfulIrrepDim p = (p - 1) / 2 := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hqr := isQuasirandomGroup_iff_forall_nontrivial_rep.mp
    (isQuasirandomGroup_sl2_odd (ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega))
  obtain ⟨ρ, hρ_inj, hρ_neg⟩ := exists_weilOdd_faithful_rep p hp4
  have hρ_irr := isIrreducible_of_subrep_finrank_ge (d := (p - 1) / 2) (by omega) fun U hne => by
    simpa [ZMod.card] using hqr ℂ U.toSubmodule U.toRepresentation ⟨-1, neg_id_ne_one hρ_neg hne⟩
  refine le_antisymm (Nat.sInf_le ⟨ρ, hρ_inj, hρ_irr⟩) (le_csInf ⟨_, ρ, hρ_inj, hρ_irr⟩ ?_)
  rintro d ⟨σ, hσ, _⟩
  have hnt : σ (-1) ≠ 1 := by simpa [map_one] using hσ.ne (sl2_neg_one_ne_one (by omega))
  simpa [ZMod.card, Module.finrank_fin_fun] using hqr ℂ (Fin d → ℂ) σ ⟨-1, hnt⟩

/-- Concrete certification at `p = 5`: `D_faith(SL₂(𝔽₅)) = 2` (not `3`). -/
theorem sl2MinFaithfulIrrepDim_five : sl2MinFaithfulIrrepDim 5 = 2 :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩; sl2MinFaithfulIrrepDim_eq_half_sub_one 5 (by decide)

end Cslib.GroupTheory
