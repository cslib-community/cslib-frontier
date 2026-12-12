/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.LowerBound
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for the Non-Adaptive Preprocessing PIR Lower Bound

Concrete non-vacuity, database-dependent privacy, endpoint-tightness, empty-database (`Q = Empty`),
and negative-privacy witnesses for `CslibFrontier.Crypto.Protocols.PIR.Preprocessing.LowerBound`,
using ordinary module imports (no `import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.PIR.Preprocessing

/-- Two-bit parity-hint scheme (`n = 2`, `S = 1`, `T = 1`): stores `x 0 ^^ x 1`, queries a uniform
position `j`, and recovers `x i` directly (`j = i`) or by XOR with the hint. -/
private noncomputable def parityScheme :
    Scheme (Fin 2) Bool (Bool × Fin 2 × Fin 2) (Fin 2) Bool where
  preprocess x := pure (x 0 ^^ x 1)
  query h i := (fun j => ((h, i, j), j)) <$> ProbComp.uniform (Fin 2)
  answer x j := x j
  reconstruct
    | (h, i, j), a => if j = i then a else a ^^ h
  refresh h _ _ _ := pure h

private def parityProbing : NonAdaptiveProbing parityScheme 1 where
  probes j := {j}
  card_probes_le _ := by simp
  answer_depends_on_probes x x' q h := h q (Finset.mem_singleton_self q)

private theorem parityScheme_private : IsSingleQueryPrivate parityScheme := by
  intro x i j
  simp only [parityScheme, Fin.isValue, pure_bind, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def, PMF.bind_pure]

private theorem parityScheme_isCorrect : parityScheme.IsCorrect := by
  refine Scheme.isCorrect_of_forall_preprocess fun x is h₀ hh₀ => ?_
  have hh : h₀ = (x 0 ^^ x 1) := by simpa [parityScheme] using hh₀
  subst hh
  induction is with
  | nil => exact Scheme.isCorrectFrom_nil _ _ _
  | cons i is ih =>
    refine Scheme.isCorrectFrom_cons fun h' β hmem => ?_
    simp only [Scheme.step, parityScheme, Fin.isValue, bind_pure_comp, map_pure, Functor.map_map,
      ProbComp.eval_map, ProbComp.eval_uniform, PMF.support_map, Set.mem_image, PMF.mem_support_iff,
      uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ne_eq, ENNReal.inv_eq_zero,
      ENNReal.ofNat_ne_top, not_false_eq_true, Prod.mk.injEq, true_and, exists_and_left,
      Fin.exists_fin_two, Bool.bne_self_left] at hmem
    obtain ⟨rfl, hβ⟩ := hmem
    refine ⟨?_, ih⟩
    fin_cases i <;> rcases hβ with rfl | rfl <;> simp [Bool.xor_left_comm]

/-- Non-vacuity: `parityScheme` satisfies all hypotheses of `preprocessingPIR_lowerBound_perfect`
via `singleQueryErrorProb_eq_zero_of_isCorrect` (`2 ≤ 1 * (1 + 1) + 1 = 3`). -/
example :
    Fintype.card (Fin 2) ≤ Nat.clog 2 (Fintype.card Bool) * (1 + 1) + 1 :=
  preprocessingPIR_lowerBound_perfect parityScheme parityProbing parityScheme_private
    (singleQueryErrorProb_eq_zero_of_isCorrect parityScheme_isCorrect)

/-- Non-trivial impossibility witness: no zero-single-query-error, index-hiding single-query private
scheme on `n = 4` bits can have a 1-bit hint (`H = Bool`, `S = 1`) and `T = 1` non-adaptive
probe. -/
example {R Q A : Type}
    (scheme : Scheme (Fin 4) Bool R Q A) (probing : NonAdaptiveProbing scheme 1)
    (hpriv : IsSingleQueryPrivate scheme) (herr : ∀ i, singleQueryErrorProb scheme i = 0) :
    False := by
  have h := preprocessingPIR_lowerBound_perfect scheme probing hpriv herr
  have h1 : Fintype.card (Fin 4) = 4 := by decide
  have h2 : Nat.clog 2 (Fintype.card Bool) = 1 := by decide
  omega

/-- Index-hiding privacy covers database-dependent query distributions and single-query schemes
without multi-query correctness: storing `x 0`, echoing it as the query, and stubbing `refresh`. -/
example :
    ∑ i : Fin 2, (1 - Real.binEntropy
      (singleQueryErrorProb
        ({ preprocess := fun x => pure (x 0)
           query := fun h _ => pure (h, h)
           answer := fun _ _ => false
           reconstruct := fun h _ => h
           refresh := fun _ _ _ _ => pure false } :
          Scheme (Fin 2) Bool Bool Bool Bool) i) / Real.log 2) ≤
      Real.logb 2 (Fintype.card Bool) * (((0 : ℕ) : ℝ) + 1) + (0 : ℕ) :=
  let sch : Scheme (Fin 2) Bool Bool Bool Bool :=
    { preprocess := fun x => pure (x 0)
      query := fun h _ => pure (h, h)
      answer := fun _ _ => false
      reconstruct := fun h _ => h
      refresh := fun _ _ _ _ => pure false }
  preprocessingPIR_lowerBound_avg sch (T := 0)
    ⟨fun _ => ∅, fun _ => by simp, fun _ _ _ _ => rfl⟩
    (fun _ _ _ => rfl)

/-- Endpoint tightness: concrete `fullDownload` (`S = 0, T = n`) and `fullHint` (`S = n, T = 0`)
schemes both attain `n = S * (T + 1) + T` with equality. -/
example (n : ℕ) :
    let fullDownload : Scheme (Fin n) Unit (Fin n) Unit (Fin n → Bool) :=
      { preprocess := fun _ => pure ()
        query := fun _ i => pure (i, ())
        answer := fun x _ => x
        reconstruct := fun i x => x i
        refresh := fun _ _ _ _ => pure () }
    let fullHint : Scheme (Fin n) (Fin n → Bool) Bool Unit Unit :=
      { preprocess := fun x => pure x
        query := fun x i => pure (x i, ())
        answer := fun _ _ => ()
        reconstruct := fun b _ => b
        refresh := fun h _ _ _ => pure h }
    IsSingleQueryPrivate fullDownload ∧
      Fintype.card (Fin n) = Nat.clog 2 (Fintype.card Unit) * (n + 1) + n ∧
      IsSingleQueryPrivate fullHint ∧
      Fintype.card (Fin n) = Nat.clog 2 (Fintype.card (Fin n → Bool)) * (0 + 1) + 0 := by
  intro fullDownload fullHint
  refine ⟨fun _ _ _ => rfl, ?_, fun _ _ _ => rfl, ?_⟩
  · have hle := preprocessingPIR_lowerBound_perfect fullDownload (T := n)
      ⟨fun _ => Finset.univ, fun _ => by simp, fun _ _ _ h => funext fun i => h i (by simp)⟩
      (fun _ _ _ => rfl)
      (singleQueryErrorProb_eq_zero_of_isCorrect
        (Scheme.isCorrect_of_forall_preprocess fun x is _ _ => by
          induction is with
          | nil => exact Scheme.isCorrectFrom_nil _ _ _
          | cons i is ih =>
            refine Scheme.isCorrectFrom_cons fun _ _ hmem => ?_
            simp only [Scheme.step, fullDownload, pure_bind, ProbComp.eval_pure, PMF.support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            exact ⟨hmem.2, ih⟩))
    simp_all
  · have hle := preprocessingPIR_lowerBound_perfect fullHint (T := 0)
      ⟨fun _ => ∅, fun _ => by simp, fun _ _ _ _ => rfl⟩
      (fun _ _ _ => rfl)
      (singleQueryErrorProb_eq_zero_of_isCorrect
        (Scheme.isCorrect_of_forall_preprocess fun x is h₀ hh₀ => by
          have hh : h₀ = x := by simpa [fullHint] using hh₀
          subst hh
          induction is with
          | nil => exact Scheme.isCorrectFrom_nil _ _ _
          | cons i is ih =>
            refine Scheme.isCorrectFrom_cons fun _ _ hmem => ?_
            simp only [Scheme.step, fullHint, pure_bind, ProbComp.eval_pure, PMF.support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            exact ⟨hmem.2, hmem.1 ▸ ih⟩))
    simp_all

/-- Negative privacy boundary: dropping `IsSingleQueryPrivate` breaks the bound — sending the
queried index `i` in the clear gives `n = 2 > 0 * (1 + 1) + 1` with `H = Unit` and `T = 1`. -/
example :
    ∃ (scheme : Scheme (Fin 2) Unit Unit (Fin 2) Bool) (_ : NonAdaptiveProbing scheme 1),
      (∀ i, singleQueryErrorProb scheme i = 0) ∧
        ¬ (Fintype.card (Fin 2) ≤ Nat.clog 2 (Fintype.card Unit) * (1 + 1) + 1) :=
  let sch : Scheme (Fin 2) Unit Unit (Fin 2) Bool :=
    { preprocess := fun _ => pure ()
      query := fun _ i => pure ((), i)
      answer := fun x i => x i
      reconstruct := fun _ a => a
      refresh := fun _ _ _ _ => pure () }
  let pr : NonAdaptiveProbing sch 1 :=
    { probes := fun i => {i}
      card_probes_le := fun _ => by simp
      answer_depends_on_probes := fun _ _ q h => h q (Finset.mem_singleton_self q) }
  ⟨sch, pr,
    singleQueryErrorProb_eq_zero_of_isCorrect
      (Scheme.isCorrect_of_forall_preprocess fun x is _ _ => by
        induction is with
        | nil => exact Scheme.isCorrectFrom_nil _ _ _
        | cons i is ih =>
          refine Scheme.isCorrectFrom_cons fun _ _ hmem => ?_
          simp only [Scheme.step, sch, pure_bind, ProbComp.eval_pure, PMF.support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          exact ⟨hmem.2, ih⟩),
    by decide⟩

/-- Empty-database and empty-query boundary (`ι = Empty, Q = Empty`): works without any simulator
`sim : ProbComp Empty` and without `0 ≤ δ` (even at `δ = -1`). -/
example :
    (Fintype.card Empty : ℝ) * (1 - Real.binEntropy (-1 : ℝ) / Real.log 2) ≤
      Real.logb 2 (Fintype.card Unit) * (((0 : ℕ) : ℝ) + 1) + (0 : ℕ) :=
  let sch : Scheme Empty Unit Unit Empty Bool :=
    { preprocess := fun _ => pure ()
      query := fun _ i => i.elim
      answer := fun _ q => q.elim
      reconstruct := fun _ _ => false
      refresh := fun _ _ _ _ => pure () }
  preprocessingPIR_lowerBound sch (T := 0)
    ⟨fun q => q.elim, fun q => q.elim, fun _ _ q => q.elim⟩
    (fun _ i => i.elim) (δ := -1) (by norm_num) (fun i => i.elim)
