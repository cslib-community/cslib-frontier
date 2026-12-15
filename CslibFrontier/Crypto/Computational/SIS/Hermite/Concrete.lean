/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.SIS.Hermite
public import CslibFrontier.Crypto.Game.Concrete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Hermite Module-SIS and Degenerate-Parameter Refutations

Provides finite-control admissibility (`WithinHermiteModuleSISControl`), asymptotic recovery of
`HermiteModuleSIS` from finite-control bounds (`hermiteModuleSIS_of_controlWithin`), and the
deterministic `q · e₀` solver (`hermiteBasisSolver`) refuting `HermiteModuleSIS M` when
`0 < M.d κ + M.k κ`, `0 < M.n κ`, and `M.q κ ≤ M.β κ` hold infinitely often
(`not_hermiteModuleSIS_of_q_le_beta`).

## Main definitions

* `Cslib.Crypto.WithinHermiteModuleSISControl`: finite-control admissibility predicate for
  `ModuleSISParams.HermiteSolver` over `M.encInput`.
* `Cslib.Crypto.hermiteBasisSolver`: uniform strict-PPT `q · e₀` solver for Hermite Module-SIS.

## Main results

* `Cslib.Crypto.hermiteModuleSIS_of_controlWithin`: recovers asymptotic `HermiteModuleSIS M` from
  negligible `WithinHermiteModuleSISControl` success bounds.
* `Cslib.Crypto.isPPT_hermiteBasisSolver`: uniform strict-PPT efficiency witness for
  `hermiteBasisSolver M`.
* `Cslib.Crypto.not_hermiteModuleSIS_of_q_le_beta`: asymptotic refutation of `HermiteModuleSIS M`
  when `0 < M.d κ + M.k κ ∧ 0 < M.n κ ∧ M.q κ ≤ M.β κ` holds infinitely often.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- Finite-control admissibility predicate for `ModuleSISParams.HermiteSolver` over
`M.encInput`. -/
abbrev WithinHermiteModuleSISControl (M : ModuleSISParams) (_κ : ℕ) (B : ControlProfile)
    (S : M.HermiteSolver) : Prop :=
  WithinControlProfile M.encInput encBits _κ B fun x =>
    ModuleSIS.encodeVec <$> S x.secParam x.matrix

/-- Recover asymptotic `HermiteModuleSIS M` from concrete `WithinHermiteModuleSISControl`
bounds that are negligible along every polynomially bounded step profile. -/
theorem hermiteModuleSIS_of_controlWithin (M : ModuleSISParams) {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun (S : M.HermiteSolver) κ => ProbComp.eval (ModuleSIS.hermiteExperiment (M.β κ) (S κ)))
      (WithinHermiteModuleSISControl M) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    HermiteModuleSIS M := by
  intro S hS; obtain ⟨B, hpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn hS
  exact negligible_of_le (hneg B hpoly) fun κ => hconc κ B S (hB κ)

/-- Deterministic uniform strict-PPT Hermite Module-SIS solver returning `q · e₀` (all entries
zero except constant coefficient `q` at coordinate `(0, 0)`). -/
@[expose] def hermiteBasisSolver (M : ModuleSISParams) : M.HermiteSolver :=
  fun κ _ => pure fun j t => if j.val = 0 ∧ t.val = 0 then (M.q κ : ℤ) else 0

/-- `hermiteBasisSolver M` is uniform strict PPT whenever `M.d, M.k, M.n` (unary) and `M.q`
(binary) are poly-time. -/
theorem isPPT_hermiteBasisSolver (M : ModuleSISParams)
    (hd : ComputableInPolyTime M.d encUnary encUnary)
    (hk : ComputableInPolyTime M.k encUnary encUnary)
    (hn : ComputableInPolyTime M.n encUnary encUnary)
    (hq : ComputableInPolyTime M.q encUnary encNat) :
    ModuleSISParams.HermiteSolver.IsPPT (hermiteBasisSolver M) := by
  have hsec : ComputableInPolyTime (fun x : M.Input => x.secParam) M.encInput encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp'
      (ComputableInPolyTime.of_eq (f := ModuleSISParams.Input.words) fun _ => rfl)
  have hlist : ComputableInPolyTime
      (fun x : M.Input =>
        (List.range ((M.d x.secParam + M.k x.secParam) * M.n x.secParam)).map fun c =>
          if c = 0 then (M.q x.secParam : ℤ) else 0)
      M.encInput (encList encIntBin) := by
    have _ := ((hd.comp' hsec).unary_add' (hk.comp' hsec)).unary_mul' (hn.comp' hsec)
    have _ := hq.comp' hsec
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : M.Input => ModuleSIS.encodeVec
        (fun (j : Fin (M.d x.secParam + M.k x.secParam)) (t : Fin (M.n x.secParam)) =>
          if j.val = 0 ∧ t.val = 0 then (M.q x.secParam : ℤ) else 0))
      M.encInput encBits := by
    refine hlist.of_enc_eq fun x => ?_
    change encList encIntBin _ = encList encIntBin _
    congr 1
    apply List.ext_getElem (by simp) fun c hc _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, flattenPolyVec,
      Function.comp_apply, Function.uncurry, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    congr 1
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hne : ¬ (c / M.n x.secParam = 0 ∧ c % M.n x.secParam = 0) := fun ⟨h1, h2⟩ =>
        hc0 (by rw [← Nat.div_add_mod c (M.n x.secParam), h1, h2]; ring)
      simp only [hc0, hne]
  simpa [ModuleSISParams.HermiteSolver.IsPPT, hermiteBasisSolver] using hcomp.isPPTOn

/-- Asymptotic Hermite Module-SIS refutation: whenever `0 < M.d κ + M.k κ`, `0 < M.n κ`, and
`M.q κ ≤ M.β κ` hold infinitely often with poly-time parameters, `HermiteModuleSIS M` fails. -/
theorem not_hermiteModuleSIS_of_q_le_beta (M : ModuleSISParams)
    (hd : ComputableInPolyTime M.d encUnary encUnary)
    (hk : ComputableInPolyTime M.k encUnary encUnary)
    (hn : ComputableInPolyTime M.n encUnary encUnary)
    (hq : ComputableInPolyTime M.q encUnary encNat)
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < M.d κ + M.k κ ∧ 0 < M.n κ ∧ M.q κ ≤ M.β κ) :
    ¬ HermiteModuleSIS M := by
  intro hSIS
  have hev : ∀ᶠ κ in Filter.atTop,
      ModuleSIS.hermiteAdvantage (M.β κ) (hermiteBasisSolver M κ) < 1 := by
    simpa using (hSIS (hermiteBasisSolver M) (isPPT_hermiteBasisSolver M hd hk hn hq) 0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨κ, ⟨hdk, hnκ, hqb⟩, hlt⟩ := (hfreq.and_eventually hev).exists
  have h1 : ModuleSIS.hermiteAdvantage (M.β κ) (hermiteBasisSolver M κ) = 1 := by
    rw [ModuleSIS.hermiteAdvantage, ModuleSIS.hermiteExperiment]
    simp only [hermiteBasisSolver, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine Game.succProbability_bind_eq_of_support _ fun A _ =>
      Game.succProbability_eq_one_iff.mpr ?_
    have hsol : ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) (M.β κ)
        (fun j t => if j.val = 0 ∧ t.val = 0 then (M.q κ : ℤ) else 0) := by
      refine ⟨?_, ?_, ?_⟩
      · intro hz
        have h0 := congrFun (congrFun hz ⟨0, hdk⟩) ⟨0, hnκ⟩
        exact NeZero.ne (M.q κ) (by simpa using Int.natCast_eq_zero.mp h0)
      · intro j t; dsimp only; split_ifs
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact Int.ofNat_le.mpr hqb
        · simp
      · funext i
        simp only [moduleSISMap, Pi.zero_apply]
        exact Finset.sum_eq_zero fun j _ => by
          have hz : (fun s : Fin (M.n κ) => ((if j.val = 0 ∧ s.val = 0 then (M.q κ : ℤ) else 0 :
              ℤ) : ZMod (M.q κ))) = 0 := by funext s; simp
          rw [hz, negacyclicMul_zero]
    exact congrArg PMF.pure (decide_eq_true_iff.mpr hsol)
  rw [h1] at hlt
  exact lt_irrefl 1 hlt

end Cslib.Crypto
