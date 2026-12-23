/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.LocalGoldreichLevinAndNWCSD

/-!
# Soundness witnesses for constant-depth Nisan–Wigderson and Goldreich–Levin reconstruction

Checks both two-sided advantage regimes of `exists_constDepth_nw_gl_reconstructor`:
* a negative-bias distinguisher (`D = Circuit.id` at `M = 1`, signed bias `-1 / 2`) yielding a
  depth-`≤ 7` reconstructor attaining the promised `(1 / 2) ^ 3 / 10` agreement bound;
* a large-advantage distinguisher (`D(y) = !(y 0) && !(y 1)` at `M = 2`, positive bias
  `3 / 4 > 1 / 2`) yielding a depth-`(D.depth + 7)` reconstructor attaining its agreement bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Threshold.LocalGoldreichLevinAndNWCSD

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open Cslib.Crypto.PRG.NisanWigderson Finset

private theorem signedBias_constFalse {ℓ M a : ℕ} (des : Design ℓ (1 + 1) a M)
    (T : BitString M → Bool) :
    ((generator des (fun z : BitString (1 + 1) =>
        (fun _ _ => false : BitString 1 → BitString 1) (fun i => z (Fin.castAdd 1 i)) ⬝ᵥ
          (fun j => z (Fin.natAdd 1 j)))).realExperiment (fun y => PMF.pure (T y)) true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment (fun y => PMF.pure (T y)) true).toReal =
    (if T (fun _ => false) then (1 : ℝ) else 0) -
      ((univ.filter fun y : BitString M => T y = true).card : ℝ) / (2 : ℝ) ^ M := by
  have hg : (fun z : BitString (1 + 1) =>
      (fun _ _ => false : BitString 1 → BitString 1) (fun i => z (Fin.castAdd 1 i)) ⬝ᵥ
        (fun j => z (Fin.natAdd 1 j))) = fun _ => false :=
    funext fun z => by
      rw [dotProduct, Fin.sum_univ_one]
      cases z (Fin.natAdd 1 0) <;> rfl
  have hreal : (generator des (fun _ => false)).realExperiment (fun y => PMF.pure (T y)) =
      PMF.pure (T (fun _ => false)) := by
    simp only [Cslib.Crypto.PRG.Generator.realExperiment, Cslib.Crypto.PRG.Generator.outputDist,
      PMF.bind_map]
    change (Cslib.Probability.PMF.uniformOfFintype (BitString ℓ)).bind
        (fun _ => PMF.pure (T (fun _ => false))) = PMF.pure (T (fun _ => false))
    exact PMF.bind_const _ _
  have hideal : (Cslib.Crypto.PRG.Generator.idealExperiment (fun y => PMF.pure (T y)) true).toReal =
      ((univ.filter fun y : BitString M => T y = true).card : ℝ) / (2 : ℝ) ^ M := by
    change (((Cslib.Probability.PMF.uniformOfFintype (BitString M)).bind
        (PMF.pure ∘ T)) true).toReal = _
    rw [PMF.bind_pure_comp, Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply_true,
      Finset.dens_eq_card_div_card]
    simp
  rw [hg, hreal, hideal]
  cases T (fun _ => false) <;> simp

/-- Negative-bias witness: `D = Circuit.id` against the constant-false generator at `M = 1` has
signed bias `-1 / 2 < 0` yet two-sided advantage `1 / 2`, yielding a depth-`≤ 7` reconstructor
meeting the `(1 / 2) ^ 3 / 10` agreement lower bound. -/
example :
    let des : Design 2 (1 + 1) 0 1 := ⟨fun _ => univ, fun _ => by decide,
      fun {i j} h => (h (Subsingleton.elim i j)).elim⟩
    let f : BitString 1 → BitString 1 := fun _ _ => false
    let g : BitString (1 + 1) → Bool := fun z =>
      f (fun i => z (Fin.castAdd 1 i)) ⬝ᵥ (fun j => z (Fin.natAdd 1 j))
    let D : Circuit extSignature 1 1 := Circuit.id extSignature 1
    let test : BitString 1 → PMF Bool :=
      fun y => PMF.pure (D.eval (extInterpretation Cslib.majority) y 0)
    ((generator des g).realExperiment test true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment test true).toReal = -1 / 2 ∧
    ∃ Rec : Circuit extSignature 1 1, Rec.depth ≤ 7 ∧
      (1 / 2 : ℝ) ^ 3 / (10 * (1 : ℝ) * (1 : ℝ) ^ 3) ≤
        ((univ.filter fun x => Rec.eval (extInterpretation Cslib.majority) x = f x).card : ℝ) /
          (2 : ℝ) ^ 1 := by
  intro des f g D test
  have hdiff : ((generator des g).realExperiment test true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment test true).toReal = -1 / 2 := by
    have hcard : (univ.filter fun y : BitString 1 => y 0 = true).card = 1 := by decide
    rw [signedBias_constFalse des (fun y => D.eval (extInterpretation Cslib.majority) y 0)]
    change (if false then (1 : ℝ) else 0) -
        ((univ.filter fun y : BitString 1 => y 0 = true).card : ℝ) / (2 : ℝ) ^ 1 = -1 / 2
    rw [hcard]
    norm_num
  obtain ⟨Rec, hRd, -, hRag⟩ := exists_constDepth_nw_gl_reconstructor
    (I := extInterpretation Cslib.majority) (Signature.Hom.id extSignature) le_rfl le_rfl des f D
    (ε := 1 / 2) (by norm_num) (by
      rw [Cslib.Crypto.PRG.Generator.advantage, hdiff]
      norm_num)
  exact ⟨hdiff, Rec, by simpa [D] using hRd, by simpa using hRag⟩

/-- Large-advantage (`ε = 3 / 4 > 1 / 2`) witness: `D(y) = !(y 0) && !(y 1)` at `M = 2` achieves
positive bias `3 / 4` and yields a depth-`(D.depth + 7)` reconstructor meeting the agreement
lower bound. -/
example :
    let f : BitString 1 → BitString 1 := fun _ _ => false
    let D : Circuit extSignature 2 1 :=
      (Circuit.oneGate (σ := extSignature) (.ac (.and 2)) id).comp
        (Circuit.pi fun j : Fin 2 =>
          Circuit.oneGate (σ := extSignature) (.ac .not) fun _ => j)
    ∃ Rec : Circuit extSignature 1 1, Rec.depth ≤ D.depth + 7 ∧
      (3 / 4 : ℝ) ^ 3 / (10 * (1 : ℝ) * (2 : ℝ) ^ 3) ≤
        ((univ.filter fun x => Rec.eval (extInterpretation Cslib.majority) x = f x).card : ℝ) /
          (2 : ℝ) ^ 1 := by
  intro f D
  let des : Design 4 (1 + 1) 0 2 :=
    ⟨![{0, 1}, {2, 3}], fun i => by fin_cases i <;> decide,
     fun {i j} h => by fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide⟩
  have hD_ev (y : BitString 2) :
      D.eval (extInterpretation Cslib.majority) y 0 = (!y 0 && !y 1) := by
    simp only [D, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      extInterpretation_ac, interpretation_and, interpretation_not, id_eq, Fin.forall_fin_two]
    cases y 0 <;> cases y 1 <;> rfl
  have hdiff : ((generator des (fun z : BitString (1 + 1) =>
      f (fun i => z (Fin.castAdd 1 i)) ⬝ᵥ (fun j => z (Fin.natAdd 1 j)))).realExperiment
        (fun y => PMF.pure (D.eval (extInterpretation Cslib.majority) y 0)) true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment
        (fun y => PMF.pure (D.eval (extInterpretation Cslib.majority) y 0)) true).toReal =
      3 / 4 := by
    have hcard : (univ.filter fun y : BitString 2 => (!y 0 && !y 1) = true).card = 1 := by decide
    rw [signedBias_constFalse des (fun y => D.eval (extInterpretation Cslib.majority) y 0)]
    simp only [hD_ev, hcard]
    norm_num
  obtain ⟨Rec, hRd, -, hRag⟩ := exists_constDepth_nw_gl_reconstructor
    (I := extInterpretation Cslib.majority) (Signature.Hom.id extSignature) le_rfl (by omega)
    des f D (ε := 3 / 4) (by norm_num) (by
      rw [Cslib.Crypto.PRG.Generator.advantage, hdiff]
      norm_num)
  exact ⟨Rec, hRd, by simpa using hRag⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Threshold.LocalGoldreichLevinAndNWCSD
