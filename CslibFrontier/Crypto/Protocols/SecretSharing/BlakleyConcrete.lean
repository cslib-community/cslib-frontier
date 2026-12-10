/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Blakley
public import CslibFrontier.Languages.Probabilistic.Vector
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Concrete Bounds, Key Costs, and Separations for Blakley Secret Sharing

Provides resource-indexed (`Game.SuccWithin`, `Game.IndistinguishableWithin`) correctness,
key-sampling cost budgets, uniform-view privacy, and sharp threshold/rank separations over
`CslibFrontier.Crypto.Protocols.SecretSharing.Blakley`, reusing `accessSchemeViewGame`,
`accessSchemeView_indistinguishableWithin`, `accessSchemeReconstructDistinguisher`, and
`advantage_accessSchemeViewGame_authorized` from
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete` (`#4088`, `#5684`).

* **Key-sampling cost and support laws (`blakleyKeySampler`, `blakleyFinKeySampler`,
  `isCostBounded_replicateFin`, `isCostBounded_blakleyKeySampler`,
  `isQueryBounded_blakleyKeySampler`, `eval_blakleyKeySampler`):** explicit `ProbComp` vector
  samplers requiring exactly `t` coordinate draws (`IsQueryBounded ... t`), exact support size
  `(Fintype.card F) ^ t`, and exact uniform key distribution `PMF.uniformOfFintype (Fin t → F)`.
* **Concrete `0`-error reconstruction (`blakleyReconstructErrorGame`,
  `succWithin_blakleyReconstruct`, `blakleySolveOn`, `blakleySolveOn_eq_of_isUnit`,
  `blakleySolveOn_eq_of_linearIndependent`, `blakleySolveOnErrorGame`,
  `succWithin_blakleySolveOn_of_linearIndependent`):** `0`-failure reconstruction for
  `t + 1 ≤ S.card` under `BlakleyParams` and for any single `(t + 1)`-coalition whose normal
  vectors are linearly independent (`IsUnit det`), contrasted with `= 1` failure via
  `blakleyConstOneSecretAdv` when `det = 0` (`not_succWithin_blakleySolveOn_of_det_eq_zero`).
* **Concrete threshold privacy (`blakleyUniformView_indistinguishableWithin`,
  `blakleyAccessScheme_indistinguishableWithin`, `blakleyMSPView_indistinguishableWithin`,
  `blakleyUniformGuessGame`, `succWithin_blakleyUniformGuess`):** `0`-advantage concrete view
  indistinguishability for any `T.card ≤ t` over arbitrary `{Resource : Type*} {Within}` (delegating
  to `accessSchemeView_indistinguishableWithin`), together with exact `|F|⁻¹` uniform-secret
  guessing security.
* **Computable separations (`blakleyLinearCombine`, `blakleyLinearDistinguisher`,
  `blakleyLinearPredictAdversary`, `advantage_blakleyUniformView_authorized`,
  `not_blakleyUniformView_indistinguishableWithin_of_authorized`,
  `not_blakleyShareView_of_span_e0`, `not_blakleyShareView_of_tail_eq_zero`,
  `succProbability_blakleyLinearPredict`, `not_succWithin_blakleyUniformGuess_of_span_e0`,
  `blakleyLeakVsUniformGame`, `advantage_blakleyLeakVsUniform_of_span_e0`):** `= 1` authorized
  breaks (including the `t = 0` singleton regime), `= 1` deterministic leakage when `e₀` lies in a
  coalition's normal span (violating `tail_linearIndependent`), and exact `1 - |F|⁻¹`
  fixed-vs-uniform leakage separating valid `BlakleyParams` (`0`) from degenerate-tail normals.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped Matrix ENNReal NNReal

section KeySamplerAndBounds

/-- Generic `ProbComp` sampler drawing `t` independent uniform coordinates in `F`. -/
@[expose] noncomputable def blakleyKeySampler (F : Type) [Fintype F] [Nonempty F] (t : ℕ) :
    ProbComp (Fin t → F) :=
  OracleComp.replicateFin t (ProbComp.uniform F)

/-- Computable `ProbComp` sampler drawing `t` independent indices in `Fin (m + 1)`. -/
@[expose] def blakleyFinKeySampler (m t : ℕ) : ProbComp (Fin t → Fin (m + 1)) :=
  OracleComp.replicateFin t (ProbComp.unifFin m)

/-- Generic `OracleComp.IsCostBounded` bound for `OracleComp.replicateFin t program`: if `program`
has cost at most `k`, then `t` independent repetitions have cost at most `t * k`. -/
theorem isCostBounded_replicateFin {ι : Type*} {spec : OracleSpec ι} {α : Type}
    (cost : ι → ℕ) (program : OracleComp spec α) (k t : ℕ)
    (h : OracleComp.IsCostBounded cost program k) :
    OracleComp.IsCostBounded cost (OracleComp.replicateFin t program) (t * k) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul, OracleComp.replicateFin_zero]
    exact OracleComp.IsCostBounded.pure Fin.elim0 0
  | succ t ih =>
    rw [OracleComp.replicateFin_succ t program, (by ring : (t + 1) * k = k + t * k)]
    refine h.bind fun _ => ?_
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ih

/-- Drawing `t` uniform elements of `F` costs `t * cost (Fintype.card F - 1)`. -/
theorem isCostBounded_blakleyKeySampler (F : Type) [Fintype F] [Nonempty F]
    (cost : ℕ → ℕ) (t : ℕ) :
    OracleComp.IsCostBounded cost (blakleyKeySampler F t) (t * cost (Fintype.card F - 1)) := by
  refine isCostBounded_replicateFin cost (ProbComp.uniform F) (cost (Fintype.card F - 1)) t ?_
  rw [ProbComp.uniform, PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query (Fintype.card F - 1)

/-- Drawing `t` uniform elements of `F` makes exactly `t` primitive uniform queries. -/
theorem isQueryBounded_blakleyKeySampler (F : Type) [Fintype F] [Nonempty F] (t : ℕ) :
    (blakleyKeySampler F t).IsQueryBounded t := by
  simpa [OracleComp.IsQueryBounded] using isCostBounded_blakleyKeySampler F (fun _ => 1) t

/-- Drawing `t` uniform coordinates in `Fin (m + 1)` via `blakleyFinKeySampler` has cost at most
`t * cost m` (and query count `t`). -/
theorem isCostBounded_blakleyFinKeySampler (m : ℕ) (cost : ℕ → ℕ) (t : ℕ) :
    OracleComp.IsCostBounded cost (blakleyFinKeySampler m t) (t * cost m) :=
  isCostBounded_replicateFin cost (ProbComp.unifFin m) (cost m) t
    (OracleComp.IsCostBounded.query m)

/-- Evaluating `blakleyKeySampler F t` yields the uniform distribution on `Fin t → F`. -/
theorem eval_blakleyKeySampler (F : Type) [Fintype F] [Nonempty F] (t : ℕ) :
    ProbComp.eval (blakleyKeySampler F t) = PMF.uniformOfFintype (Fin t → F) := by
  simpa [blakleyKeySampler, OracleComp.replicateFin_eq_pi] using
    (ProbComp.eval_pi_uniform (m := t) (α := fun _ => F))

/-- Evaluating `blakleyFinKeySampler m t` yields the uniform distribution on `Fin t → Fin (m + 1)`.
-/
theorem eval_blakleyFinKeySampler (m t : ℕ) :
    ProbComp.eval (blakleyFinKeySampler m t) = PMF.uniformOfFintype (Fin t → Fin (m + 1)) := by
  rw [blakleyFinKeySampler, OracleComp.replicateFin_eq_pi]
  calc
    ProbComp.eval (OracleComp.pi fun _ : Fin t => ProbComp.unifFin m)
      = ProbComp.eval (OracleComp.pi fun _ : Fin t => ProbComp.uniform (Fin (m + 1))) :=
        (ProbComp.eval_pi_congr (fun i => by simp [ProbComp.eval_unifFin])).symm
    _ = PMF.uniformOfFintype (Fin t → Fin (m + 1)) :=
        ProbComp.eval_pi_uniform (m := t) (α := fun _ => Fin (m + 1))

/-- Exact point mass `(|F| ^ t)⁻¹` of every randomness vector under `blakleyKeySampler F t`. -/
theorem eval_blakleyKeySampler_apply (F : Type) [Fintype F] [Nonempty F] (t : ℕ)
    (r : Fin t → F) :
    ProbComp.eval (blakleyKeySampler F t) r = ((Fintype.card F : ℝ≥0∞) ^ t)⁻¹ := by
  rw [eval_blakleyKeySampler, PMF.uniformOfFintype_apply, Fintype.card_pi_const]
  simp

end KeySamplerAndBounds

section ConcreteReconstruction

/-- Concrete reconstruction failure game for `BlakleyParams`: an adversary outputs `(s, r)` and
wins (`true`) when `blakleyReconstruct` on `S κ` fails to recover `s`. -/
@[expose] noncomputable def blakleyReconstructErrorGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (S : ∀ κ, Finset (Fin (n κ)))
    (adversary : ∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) (κ : ℕ) : Game := do
  let sr ← ProbComp.eval (adversary κ)
  PMF.pure (decide (blakleyReconstruct (params κ) (S κ)
    (fun i => blakleyShare (params κ) sr.2 sr.1 i.val) ≠ sr.1))

/-- Exact `0`-error reconstruction under `BlakleyParams` whenever `t κ + 1 ≤ (S κ).card`, over
arbitrary `{Resource} {Within}`. -/
theorem succWithin_blakleyReconstruct {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, t κ + 1 ≤ (S κ).card)
    (Within : ℕ → Resource → (∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) → Prop) :
    Game.SuccWithin (blakleyReconstructErrorGame params S) Within (fun _ _ => 0) := by
  intro κ _ adversary _
  have hfalse : blakleyReconstructErrorGame params S adversary κ = PMF.pure false := by
    dsimp only [blakleyReconstructErrorGame]
    rw [PMF.monad_bind_eq_bind]
    have hbody :
        (fun sr : F κ × (Fin (t κ) → F κ) =>
          PMF.pure (decide (blakleyReconstruct (params κ) (S κ)
            (fun i => blakleyShare (params κ) sr.2 sr.1 i.val) ≠ sr.1))) =
          fun _ => PMF.pure false := by
      funext sr
      simp [blakleyReconstruct_share_eq (params κ) (hS κ) sr.2 sr.1]
    rw [hbody, PMF.bind_const]
  rw [hfalse]
  simp [Game.succProbability]

/-- Direct matrix-inversion solver for coordinate `0` on a single `(t + 1)`-coalition `S` of
unbundled normal vectors `normal : Fin n → Fin (t + 1) → F`. -/
@[expose] noncomputable def blakleySolveOn {F : Type*} [Field F] {t n : ℕ}
    (normal : Fin n → Fin (t + 1) → F) (S : Finset (Fin n)) (hS : S.card = t + 1)
    (shares : ↥S → F) : F :=
  ((blakleySubmatrix normal S hS)⁻¹ *ᵥ fun j => shares (S.orderIsoOfFin hS j)) 0

/-- If `IsUnit (blakleySubmatrix normal S hS).det`, `blakleySolveOn` recovers `s` exactly from
hyperplane shares `dotProduct (normal i) (Fin.cons s r)`. -/
theorem blakleySolveOn_eq_of_isUnit {F : Type*} [Field F] {t n : ℕ}
    {normal : Fin n → Fin (t + 1) → F} {S : Finset (Fin n)} {hS : S.card = t + 1}
    (hunit : IsUnit (blakleySubmatrix normal S hS).det) (r : Fin t → F) (s : F) :
    blakleySolveOn normal S hS (fun i => dotProduct (normal i.val) (Fin.cons s r)) = s := by
  let M := blakleySubmatrix normal S hS
  have hvec : (fun j => dotProduct (normal (S.orderIsoOfFin hS j).val) (Fin.cons s r)) =
      M *ᵥ Fin.cons s r :=
    rfl
  change (M⁻¹ *ᵥ fun j => dotProduct (normal (S.orderIsoOfFin hS j).val) (Fin.cons s r)) 0 = s
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
  rfl

/-- If the `t + 1` normals of `S` are linearly independent in `Fin (t + 1) → F`, `blakleySolveOn`
recovers `s` exactly for every `(r, s)`. -/
theorem blakleySolveOn_eq_of_linearIndependent {F : Type*} [Field F] {t n : ℕ}
    {normal : Fin n → Fin (t + 1) → F} {S : Finset (Fin n)} {hS : S.card = t + 1}
    (hlin : LinearIndependent F (fun i : ↥S => normal i.val)) (r : Fin t → F) (s : F) :
    blakleySolveOn normal S hS (fun i => dotProduct (normal i.val) (Fin.cons s r)) = s := by
  let e : Fin (t + 1) ≃ ↥S := (S.orderIsoOfFin hS).toEquiv
  have hrow : LinearIndependent F (blakleySubmatrix normal S hS).row := hlin.comp e e.injective
  have hunit : IsUnit (blakleySubmatrix normal S hS).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrow)
  exact blakleySolveOn_eq_of_isUnit hunit r s

/-- Concrete reconstruction failure game for `blakleySolveOn` on an unbundled family `normal`. -/
@[expose] noncomputable def blakleySolveOnErrorGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, (S κ).card = t κ + 1)
    (adversary : ∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) (κ : ℕ) : Game := do
  let sr ← ProbComp.eval (adversary κ)
  PMF.pure (decide (blakleySolveOn (normal κ) (S κ) (hS κ)
    (fun i => dotProduct (normal κ i.val) (Fin.cons sr.1 sr.2)) ≠ sr.1))

/-- Exact `0`-error reconstruction for `blakleySolveOn` whenever `S κ` has `t κ + 1` linearly
independent normals, over arbitrary `{Resource} {Within}`. -/
theorem succWithin_blakleySolveOn_of_linearIndependent {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, (S κ).card = t κ + 1)
    (hlin : ∀ κ, LinearIndependent (F κ) (fun i : ↥(S κ) => normal κ i.val))
    (Within : ℕ → Resource → (∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) → Prop) :
    Game.SuccWithin (blakleySolveOnErrorGame normal S hS) Within (fun _ _ => 0) := by
  intro κ _ adversary _
  have hfalse : blakleySolveOnErrorGame normal S hS adversary κ = PMF.pure false := by
    dsimp only [blakleySolveOnErrorGame]
    rw [PMF.monad_bind_eq_bind]
    have hbody :
        (fun sr : F κ × (Fin (t κ) → F κ) =>
          PMF.pure (decide (blakleySolveOn (normal κ) (S κ) (hS κ)
            (fun i => dotProduct (normal κ i.val) (Fin.cons sr.1 sr.2)) ≠ sr.1))) =
          fun _ => PMF.pure false := by
      funext sr
      simp [blakleySolveOn_eq_of_linearIndependent (hlin κ) sr.2 sr.1]
    rw [hbody, PMF.bind_const]
  rw [hfalse]
  simp [Game.succProbability]

/-- Computable `0`-coin constant plaintext-and-randomness adversary outputting `(1, 0)`. -/
@[expose] def blakleyConstOneSecretAdv (F : ℕ → Type) [∀ κ, One (F κ)] [∀ κ, Zero (F κ)]
    (t : ℕ → ℕ) : ∀ κ, ProbComp (F κ × (Fin (t κ) → F κ)) :=
  fun _ => pure (1, fun _ => 0)

/-- `blakleyConstOneSecretAdv` has zero oracle/uniform-query cost under every cost function. -/
theorem isCostBounded_blakleyConstOneSecretAdv (F : ℕ → Type) [∀ κ, One (F κ)]
    [∀ κ, Zero (F κ)] (t : ℕ → ℕ) (cost : ℕ → ℕ) (κ k : ℕ) :
    OracleComp.IsCostBounded cost (blakleyConstOneSecretAdv F t κ) k :=
  OracleComp.IsCostBounded.pure _ k

/-- When `blakleySubmatrix (normal κ₀) (S κ₀) (hS κ₀)` is singular (`det = 0`), `blakleySolveOn`
evaluates to `0` on all shares, so `blakleyConstOneSecretAdv` breaks `Game.SuccWithin` with exact
failure probability `= 1`. -/
theorem not_succWithin_blakleySolveOn_of_det_eq_zero {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, (S κ).card = t κ + 1)
    (Within : ℕ → Resource → (∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r₀ : Resource)
    (hdet : (blakleySubmatrix (normal κ₀) (S κ₀) (hS κ₀)).det = 0)
    (hw : Within κ₀ r₀ (blakleyConstOneSecretAdv F t)) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (blakleySolveOnErrorGame normal S hS) Within ε := by
  refine Game.SuccWithin.not_of_lt κ₀ r₀ (blakleyConstOneSecretAdv F t) hw ?_
  have hinv : (blakleySubmatrix (normal κ₀) (S κ₀) (hS κ₀))⁻¹ = 0 := by
    rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
  have htrue : blakleySolveOnErrorGame normal S hS (blakleyConstOneSecretAdv F t) κ₀ =
      PMF.pure true := by
    dsimp only [blakleySolveOnErrorGame, blakleyConstOneSecretAdv]
    rw [PMF.monad_bind_eq_bind, ProbComp.eval_pure, PMF.pure_bind]
    simp [blakleySolveOn, hinv, zero_ne_one]
  rw [htrue]
  simpa [Game.succProbability] using hε

end ConcreteReconstruction

section ConcreteViewPrivacy

/-- **Concrete `0`-advantage view privacy for uniform Blakley secret sharing.** Any coalition
`T κ` with `(T κ).card ≤ t κ` achieves zero concrete `Game.IndistinguishableWithin` advantage in
`accessSchemeViewGame` over `blakleyUniformAccessScheme`, uniformly across `{Resource} {Within}`.
-/
theorem blakleyUniformView_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type*} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] {t n : ℕ → ℕ}
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (T : ∀ κ, Finset (Fin (n κ))) (hT : ∀ κ, (T κ).card ≤ t κ)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, ((i : T κ) → F κ) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun κ => blakleyUniformAccessScheme (params κ))
        (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T s₀ s₁ false)
      (accessSchemeViewGame (fun κ => blakleyUniformAccessScheme (params κ))
        (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T s₀ s₁ true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun κ => blakleyUniformAccessScheme (params κ))
    (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T
    (fun _ => Set.mem_singleton _)
    (fun κ => by
      simp only [blakleyUniformAccessScheme, blakleyAccessScheme, AccessScheme.monoSources_access,
        AccessStructure.threshold_authorized_iff]
      exact Nat.not_le.mpr (Nat.lt_succ_of_le (hT κ)))
    s₀ s₁ Within

/-- Concrete `0`-advantage view privacy for `blakleyAccessScheme` under arbitrary
translation-invariant key sources `Q κ ∈ SourceClass.translationInvariant (Fin (t κ) → F κ)`. -/
theorem blakleyAccessScheme_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type*} [∀ κ, Field (F κ)] {t n : ℕ → ℕ}
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (hQ : ∀ κ, Q κ ∈ SourceClass.translationInvariant (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (hT : ∀ κ, (T κ).card ≤ t κ)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, ((i : T κ) → F κ) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun κ => blakleyAccessScheme (params κ)) Q T s₀ s₁ false)
      (accessSchemeViewGame (fun κ => blakleyAccessScheme (params κ)) Q T s₀ s₁ true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun κ => blakleyAccessScheme (params κ)) Q T hQ
    (fun κ => by
      simp only [blakleyAccessScheme, AccessStructure.threshold_authorized_iff]
      exact Nat.not_le.mpr (Nat.lt_succ_of_le (hT κ)))
    s₀ s₁ Within

/-- Concrete `0`-advantage view privacy for the MSP embedding `linearUniformAccessScheme
(blakleyMSP (params κ))` on any coalition with `(T κ).card ≤ t κ`. -/
theorem blakleyMSPView_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type*} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] {t n : ℕ → ℕ}
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (T : ∀ κ, Finset (Fin (n κ))) (hT : ∀ κ, (T κ).card ≤ t κ)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : T κ) → LinearShare (blakleyMSP (params κ)) i.val) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun κ => linearUniformAccessScheme (blakleyMSP (params κ)))
        (fun κ => PMF.uniformOfFintype (LinearKey (blakleyMSP (params κ)))) T s₀ s₁ false)
      (accessSchemeViewGame (fun κ => linearUniformAccessScheme (blakleyMSP (params κ)))
        (fun κ => PMF.uniformOfFintype (LinearKey (blakleyMSP (params κ)))) T s₀ s₁ true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun κ => linearUniformAccessScheme (blakleyMSP (params κ)))
    (fun κ => PMF.uniformOfFintype _) T
    (fun _ => Set.mem_singleton _)
    (fun κ => by
      rw [linearUniformAccessScheme_access, blakleyMSP_accessStructure,
        AccessStructure.threshold_authorized_iff]
      exact Nat.not_le.mpr (Nat.lt_succ_of_le (hT κ)))
    s₀ s₁ Within

/-- Under `blakleyUniformAccessScheme`, every `T.card ≤ t` view game collapses to binding
`D κ` directly against `PMF.uniformOfFintype (↥(T κ) → F κ)`, independent of `s₀, s₁, b`. -/
theorem blakleyUniformView_eq_uniform_bind
    {F : ℕ → Type*} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] {t n : ℕ → ℕ}
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (T : ∀ κ, Finset (Fin (n κ))) (hT : ∀ κ, (T κ).card ≤ t κ)
    (s₀ s₁ : ∀ κ, F κ) (b : Bool)
    (D : ∀ κ, ((i : T κ) → F κ) → Game) (κ : ℕ) :
    accessSchemeViewGame (fun k => blakleyUniformAccessScheme (params k))
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T s₀ s₁ b D κ =
      (PMF.uniformOfFintype (↥(T κ) → F κ)).bind (D κ) := by
  dsimp only [accessSchemeViewGame, blakleyUniformAccessScheme, blakleyAccessScheme,
    AccessScheme.monoSources, AccessScheme.viewDist]
  rw [blakley_viewDist_eq_uniform (params κ) (T κ) (hT κ)]

/-- Uniform-secret guessing game for unbundled normal vectors `normal` and randomness source `Q`:
samples a uniform secret `s ← uniformOfFintype F` and key `r ← Q κ`, gives the adversary
coalition `T κ`'s view, and succeeds (`true`) when the guess equals `s`. -/
@[expose] noncomputable def blakleyUniformGuessGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ)))
    (adversary : ∀ κ, (↥(T κ) → F κ) → ProbComp (F κ)) (κ : ℕ) : Game := do
  let s ← PMF.uniformOfFintype (F κ)
  let r ← Q κ
  let v : ↥(T κ) → F κ := fun i => dotProduct (normal κ i.val) (Fin.cons s r)
  let g ← ProbComp.eval (adversary κ v)
  PMF.pure (decide (g = s))

/-- **Exact `|F|⁻¹` uniform-secret guessing security** for any unauthorized coalition
`(T κ).card ≤ t κ` under `BlakleyParams`, over arbitrary `{Resource} {Within}`. -/
theorem succWithin_blakleyUniformGuess {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (T : ∀ κ, Finset (Fin (n κ))) (hT : ∀ κ, (T κ).card ≤ t κ)
    (Within : ℕ → Resource → (∀ κ, (↥(T κ) → F κ) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin
      (blakleyUniformGuessGame (fun κ => (params κ).normal)
        (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T)
      Within (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) := by
  intro κ _ adversary _
  let μ := PMF.uniformOfFintype (↥(T κ) → F κ)
  have hview : ∀ s : F κ,
      ((PMF.uniformOfFintype (Fin (t κ) → F κ)).bind fun r =>
        (ProbComp.eval (adversary κ fun i =>
          dotProduct ((params κ).normal i.val) (Fin.cons s r))).bind fun g =>
            PMF.pure (decide (g = s))) =
        μ.bind fun v => (ProbComp.eval (adversary κ v)).bind fun g => PMF.pure (decide (g = s)) :=
    fun s => by
      have hu := blakley_viewDist_eq_uniform (params κ) (T κ) (hT κ) s
      dsimp only [AccessStructure.viewDistOf, blakleyShare] at hu
      dsimp only [μ]
      rw [← hu, PMF.bind_map]
      rfl
  have hgame :
      blakleyUniformGuessGame (fun k => (params k).normal)
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T adversary κ =
        μ.bind fun v => (ProbComp.eval (adversary κ v)).bind fun g =>
          (PMF.uniformOfFintype (F κ)).bind fun s => PMF.pure (decide (g = s)) := by
    dsimp only [blakleyUniformGuessGame]
    simp_rw [PMF.monad_bind_eq_bind, hview]
    rw [PMF.bind_comm]
    refine congrArg μ.bind (funext fun v => ?_)
    rw [PMF.bind_comm]
  have hinner : ∀ g : F κ,
      ((PMF.uniformOfFintype (F κ)).bind fun s => PMF.pure (decide (g = s))) true =
        (Fintype.card (F κ) : ℝ≥0∞)⁻¹ := fun g => by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single g]
    · simp [PMF.uniformOfFintype_apply]
    · intro s _ hs
      simp [PMF.pure_apply, hs.symm]
    · simp
  have htrue :
      (blakleyUniformGuessGame (fun k => (params k).normal)
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T adversary κ) true =
        (Fintype.card (F κ) : ℝ≥0∞)⁻¹ := by
    rw [hgame, PMF.bind_apply]
    have hrow : ∀ v : ↥(T κ) → F κ,
        ((ProbComp.eval (adversary κ v)).bind fun g =>
          (PMF.uniformOfFintype (F κ)).bind fun s => PMF.pure (decide (g = s))) true =
          (Fintype.card (F κ) : ℝ≥0∞)⁻¹ := fun v => by
      rw [PMF.bind_apply]
      simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hrow, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, htrue]
  simp

end ConcreteViewPrivacy

section ConcreteSeparations

/-- **Authorized-coalition `= 1` view break** for `blakleyUniformAccessScheme`, delegating directly
to `AccessStructure.Concrete.advantage_accessSchemeViewGame_authorized` whenever
`t κ + 1 ≤ (S κ).card` and `s₀ κ ≠ s₁ κ`. -/
theorem advantage_blakleyUniformView_authorized
    {F : ℕ → Type*} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (S : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ) (κ : ℕ)
    (D : ∀ k, ((i : S k) → F k) → Game)
    (hD : ∀ v, D κ v = ProbComp.eval (accessSchemeReconstructDistinguisher
      ((blakleyUniformAccessScheme (params κ)).reconstruct (S κ)) (s₁ κ) v))
    (hm : s₀ κ ≠ s₁ κ) (hS : t κ + 1 ≤ (S κ).card) :
    Game.advantage
      (accessSchemeViewGame (fun k => blakleyUniformAccessScheme (params k))
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) S s₀ s₁ false D κ)
      (accessSchemeViewGame (fun k => blakleyUniformAccessScheme (params k))
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) S s₀ s₁ true D κ) = 1 :=
  advantage_accessSchemeViewGame_authorized
    (fun k => blakleyUniformAccessScheme (params k))
    (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) S s₀ s₁ κ D hD hm
    (by
      simp only [blakleyUniformAccessScheme, blakleyAccessScheme, AccessScheme.monoSources_access,
        AccessStructure.threshold_authorized_iff]
      exact hS)

/-- Authorized coalitions refute `Game.IndistinguishableWithin ... ε` for every `< 1` budget under
pointwise `Within` admission (including `t κ₀ = 0` with `1 ≤ (S κ₀).card`). -/
theorem not_blakleyUniformView_indistinguishableWithin_of_authorized {Resource : Type*}
    {F : ℕ → Type*} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (S : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, ((i : S κ) → F κ) → Game) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r₀ : Resource)
    (D : ∀ k, ((i : S k) → F k) → Game)
    (hD : ∀ v, D κ₀ v = ProbComp.eval (accessSchemeReconstructDistinguisher
      ((blakleyUniformAccessScheme (params κ₀)).reconstruct (S κ₀)) (s₁ κ₀) v))
    (hadm : Within κ₀ r₀ D) (hm : s₀ κ₀ ≠ s₁ κ₀) (hS : t κ₀ + 1 ≤ (S κ₀).card)
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun k => blakleyUniformAccessScheme (params k))
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) S s₀ s₁ false)
      (accessSchemeViewGame (fun k => blakleyUniformAccessScheme (params k))
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) S s₀ s₁ true)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ D hadm <| by
    rw [advantage_blakleyUniformView_authorized params S s₀ s₁ κ₀ D hD hm hS]
    exact hε

/-- Computable linear combiner computing `∑ i, w i * v i` on coalition share vectors. -/
@[expose] def blakleyLinearCombine {F : Type*} [Semiring F] {I : Type*} [Fintype I]
    (w v : I → F) : F :=
  ∑ i, w i * v i

/-- If `∑ i : ↥T, w i • normal i.val = Pi.single 0 1`, `blakleyLinearCombine w` recovers `s`
exactly for every randomness vector `r`. -/
theorem blakleyLinearCombine_share_eq {F : Type*} [CommRing F] {t n : ℕ}
    {normal : Fin n → Fin (t + 1) → F} {T : Finset (Fin n)} {w : ↥T → F}
    (hspan : ∑ i : ↥T, w i • normal i.val = Pi.single (0 : Fin (t + 1)) (1 : F))
    (r : Fin t → F) (s : F) :
    blakleyLinearCombine w (fun i => dotProduct (normal i.val) (Fin.cons s r)) = s := by
  unfold blakleyLinearCombine
  have h0 : ∑ i : ↥T, w i * normal i.val 0 = 1 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hspan 0
  have hsucc : ∀ j : Fin t, ∑ i : ↥T, w i * normal i.val j.succ = 0 := fun j => by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.succ_ne_zero j] using
      congrFun hspan j.succ
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have hterm0 : ∑ i : ↥T, w i * (normal i.val 0 * s) = s := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, h0, one_mul]
  have htermRest : ∑ i : ↥T, ∑ j : Fin t, w i * (normal i.val j.succ * r j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, hsucc j, zero_mul]
  rw [hterm0, htermRest, add_zero]

/-- Computable `0`-coin distinguisher running `blakleyLinearCombine (w κ)` and testing equality
against `m₁ κ`. -/
@[expose] def blakleyLinearDistinguisher {F : ℕ → Type} [∀ κ, Semiring (F κ)]
    [∀ κ, DecidableEq (F κ)] {n : ℕ → ℕ}
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ) (m₁ : ∀ κ, F κ)
    (κ : ℕ) (v : ↥(T κ) → F κ) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher (blakleyLinearCombine (w κ)) (m₁ κ) v

/-- Computable `0`-coin single-party weight selector `c⁻¹` on `i₀` (for `Fin.tail (normal i₀) = 0`)
and `0` elsewhere. -/
@[expose] def blakleySingleTailZeroWeights {F : Type*} [Field F] {n : ℕ} [DecidableEq (Fin n)]
    {T : Finset (Fin n)} (i₀ : ↥T) (c : F) (i : ↥T) : F :=
  if i = i₀ then c⁻¹ else 0

/-- If `Fin.tail (normal i₀.val) = 0` and `normal i₀.val 0 ≠ 0`, `blakleySingleTailZeroWeights`
spans `Pi.single 0 1`. -/
theorem sum_blakleySingleTailZeroWeights_eq {F : Type*} [Field F] {t n : ℕ}
    {normal : Fin n → Fin (t + 1) → F} {T : Finset (Fin n)} (i₀ : ↥T)
    (htail : Fin.tail (normal i₀.val) = 0) (hne : normal i₀.val 0 ≠ 0) :
    ∑ i : ↥T, blakleySingleTailZeroWeights i₀ (normal i₀.val 0) i • normal i.val =
      Pi.single (0 : Fin (t + 1)) (1 : F) := by
  classical
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i₀]
  · induction k using Fin.cases with
    | zero =>
      simp [blakleySingleTailZeroWeights, inv_mul_cancel₀ hne]
    | succ j =>
      have hj := congrFun htail j
      simp only [Fin.tail, Pi.zero_apply] at hj
      simp [blakleySingleTailZeroWeights, hj, Fin.succ_ne_zero j]
  · intro i _ hi
    simp [blakleySingleTailZeroWeights, hi]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

/-- Computable `0`-coin linear secret-prediction adversary returning `blakleyLinearCombine (w κ) v`.
-/
@[expose] def blakleyLinearPredictAdversary {F : ℕ → Type} [∀ κ, Semiring (F κ)] {n : ℕ → ℕ}
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ)
    (κ : ℕ) (v : ↥(T κ) → F κ) : ProbComp (F κ) :=
  pure (blakleyLinearCombine (w κ) v)

/-- Both `blakleyLinearDistinguisher` and `blakleyLinearPredictAdversary` make `0` primitive
randomness calls under every cost function. -/
theorem isCostBounded_blakleyLinearAttacks {F : ℕ → Type} [∀ κ, Semiring (F κ)]
    [∀ κ, DecidableEq (F κ)] {n : ℕ → ℕ}
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ) (m₁ : ∀ κ, F κ)
    (cost : ℕ → ℕ) (κ k : ℕ) (v : ↥(T κ) → F κ) :
    OracleComp.IsCostBounded cost (blakleyLinearDistinguisher T w m₁ κ v) k ∧
      OracleComp.IsCostBounded cost (blakleyLinearPredictAdversary T w κ v) k :=
  ⟨OracleComp.IsCostBounded.pure _ k, OracleComp.IsCostBounded.pure _ k⟩

/-- Unbundled view distinguishing game over raw normal vectors `normal` and key source `Q`,
matching `accessSchemeViewGame (blakleyUniformAccessScheme params) ...` when `params` is valid. -/
@[expose] noncomputable def blakleyShareViewGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ) (b : Bool)
    (D : ∀ κ, (↥(T κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((Q κ).map fun r (i : T κ) =>
    dotProduct (normal κ i.val) (Fin.cons (if b then s₁ κ else s₀ κ) r)).bind
      fun v => ProbComp.eval (D κ v)

/-- On valid `BlakleyParams`, `blakleyShareViewGame` agrees definitionally with
`accessSchemeViewGame` over `blakleyUniformAccessScheme`. -/
theorem blakleyShareViewGame_eq_accessSchemeViewGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] {t n : ℕ → ℕ}
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (T : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ) (b : Bool)
    (D : ∀ κ, (↥(T κ) → F κ) → ProbComp Bool) (κ : ℕ) :
    blakleyShareViewGame (fun k => (params k).normal)
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T s₀ s₁ b D κ =
      accessSchemeViewGame (fun k => blakleyUniformAccessScheme (params k))
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T s₀ s₁ b
        (fun k v => ProbComp.eval (D k v)) κ :=
  rfl

/-- Whenever `e₀` lies in the span of `T κ`'s normals (`∑ i, w κ i • normal κ i = Pi.single 0 1`),
`blakleyLinearDistinguisher` achieves exact distinguishing advantage `= 1` between `s₀ κ ≠ s₁ κ`
for every key source `Q κ` (including degenerate `T.card ≤ t` violating `tail_linearIndependent`
and the `t = 0` singleton regime). -/
theorem advantage_blakleyShareView_of_span_e0
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ)
    (s₀ s₁ : ∀ κ, F κ) (κ : ℕ)
    (hspan : ∑ i : ↥(T κ), w κ i • normal κ i.val = Pi.single (0 : Fin (t κ + 1)) (1 : F κ))
    (hm : s₀ κ ≠ s₁ κ) :
    Game.advantage
      (blakleyShareViewGame normal Q T s₀ s₁ false (blakleyLinearDistinguisher T w s₁) κ)
      (blakleyShareViewGame normal Q T s₀ s₁ true (blakleyLinearDistinguisher T w s₁) κ) = 1 := by
  have heval (b : Bool) :
      blakleyShareViewGame normal Q T s₀ s₁ b (blakleyLinearDistinguisher T w s₁) κ =
        PMF.pure (decide ((if b then s₁ κ else s₀ κ) = s₁ κ)) := by
    simp only [blakleyShareViewGame, blakleyLinearDistinguisher,
      accessSchemeReconstructDistinguisher, PMF.bind_map]
    simp [Function.comp_def, blakleyLinearCombine_share_eq hspan, PMF.bind_const]
  rw [heval false, heval true]
  simp [hm, Game.advantage, Game.succProbability]

/-- Pointwise `Game.IndistinguishableWithin` refutation from
`advantage_blakleyShareView_of_span_e0`: any `e₀`-spanning coalition breaks privacy below `1`. -/
theorem not_blakleyShareView_of_span_e0 {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(T κ) → F κ) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r₀ : Resource)
    (hadm : Within κ₀ r₀ (blakleyLinearDistinguisher T w s₁))
    (hspan : ∑ i : ↥(T κ₀), w κ₀ i • normal κ₀ i.val = Pi.single (0 : Fin (t κ₀ + 1)) (1 : F κ₀))
    (hm : s₀ κ₀ ≠ s₁ κ₀) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (blakleyShareViewGame normal Q T s₀ s₁ false)
      (blakleyShareViewGame normal Q T s₀ s₁ true) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ (blakleyLinearDistinguisher T w s₁) hadm <| by
    rw [advantage_blakleyShareView_of_span_e0 normal Q T w s₀ s₁ κ₀ hspan hm]
    exact hε

/-- Single-party `Fin.tail (normal i₀) = 0` (`e₀`-proportional) leakage refutation, instantiating
`not_blakleyShareView_of_span_e0` with computable `blakleySingleTailZeroWeights`. -/
theorem not_blakleyShareView_of_tail_eq_zero {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, ↥(T κ)) (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(T κ) → F κ) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r₀ : Resource)
    (hadm : Within κ₀ r₀ (blakleyLinearDistinguisher T
      (fun κ => blakleySingleTailZeroWeights (i₀ κ) (normal κ (i₀ κ).val 0)) s₁))
    (htail : Fin.tail (normal κ₀ (i₀ κ₀).val) = 0)
    (hne : normal κ₀ (i₀ κ₀).val 0 ≠ 0) (hm : s₀ κ₀ ≠ s₁ κ₀) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (blakleyShareViewGame normal Q T s₀ s₁ false)
      (blakleyShareViewGame normal Q T s₀ s₁ true) Within ε :=
  not_blakleyShareView_of_span_e0 normal Q T
    (fun κ => blakleySingleTailZeroWeights (i₀ κ) (normal κ (i₀ κ).val 0))
    s₀ s₁ Within κ₀ r₀ hadm (sum_blakleySingleTailZeroWeights_eq (i₀ κ₀) htail hne) hm hε

/-- Whenever `e₀` lies in `T κ`'s normal span, computable `blakleyLinearPredictAdversary` wins
`blakleyUniformGuessGame` with exact probability `= 1` (contrasting with `≤ |F|⁻¹` under valid
`BlakleyParams`). -/
theorem succProbability_blakleyLinearPredict
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ) (κ : ℕ)
    (hspan : ∑ i : ↥(T κ), w κ i • normal κ i.val = Pi.single (0 : Fin (t κ + 1)) (1 : F κ)) :
    Game.succProbability
      (blakleyUniformGuessGame normal Q T (blakleyLinearPredictAdversary T w) κ) = 1 := by
  have htrue :
      blakleyUniformGuessGame normal Q T (blakleyLinearPredictAdversary T w) κ = PMF.pure true := by
    dsimp only [blakleyUniformGuessGame, blakleyLinearPredictAdversary]
    simp_rw [PMF.monad_bind_eq_bind, ProbComp.eval_pure, PMF.pure_bind,
      blakleyLinearCombine_share_eq hspan, decide_true, PMF.bind_const]
  rw [htrue]
  simp [Game.succProbability]

/-- Pointwise `Game.SuccWithin` refutation of `blakleyUniformGuessGame` for any `< 1` bound when
`e₀` lies in `T κ₀`'s normal span (violating `tail_linearIndependent`). -/
theorem not_succWithin_blakleyUniformGuess_of_span_e0 {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(T κ) → F κ) → ProbComp (F κ)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r₀ : Resource)
    (hadm : Within κ₀ r₀ (blakleyLinearPredictAdversary T w))
    (hspan : ∑ i : ↥(T κ₀), w κ₀ i • normal κ₀ i.val = Pi.single (0 : Fin (t κ₀ + 1)) (1 : F κ₀))
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (blakleyUniformGuessGame normal Q T) Within ε :=
  Game.SuccWithin.not_of_lt κ₀ r₀ (blakleyLinearPredictAdversary T w) hadm <| by
    rw [succProbability_blakleyLinearPredict normal Q T w κ₀ hspan]
    exact hε

/-- Fixed-secret (`b = false`, secret `s₀ κ`) vs uniform-secret (`b = true`, `s ← uniformOfFintype`)
view distinguishing game over `normal` and key source `Q`. -/
@[expose] noncomputable def blakleyLeakVsUniformGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    {t n : ℕ → ℕ} (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (s₀ : ∀ κ, F κ) (b : Bool)
    (D : ∀ κ, (↥(T κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game := do
  let s ← if b then PMF.uniformOfFintype (F κ) else PMF.pure (s₀ κ)
  let r ← Q κ
  ProbComp.eval (D κ fun i => dotProduct (normal κ i.val) (Fin.cons s r))

/-- Under valid `BlakleyParams`, every unauthorized coalition (`(T κ).card ≤ t κ`) has `0`
concrete advantage in `blakleyLeakVsUniformGame` over arbitrary `{Resource} {Within}`. -/
theorem indistinguishableWithin_blakleyLeakVsUniform_of_valid {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (T : ∀ κ, Finset (Fin (n κ))) (hT : ∀ κ, (T κ).card ≤ t κ) (s₀ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(T κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (blakleyLeakVsUniformGame (fun κ => (params κ).normal)
        (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T s₀ false)
      (blakleyLeakVsUniformGame (fun κ => (params κ).normal)
        (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T s₀ true)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  have hlaw : ∀ s : F κ,
      ((PMF.uniformOfFintype (Fin (t κ) → F κ)).bind fun r =>
        ProbComp.eval (D κ fun i => dotProduct ((params κ).normal i.val) (Fin.cons s r))) =
        (PMF.uniformOfFintype (↥(T κ) → F κ)).bind fun v => ProbComp.eval (D κ v) := fun s => by
    have hu := blakley_viewDist_eq_uniform (params κ) (T κ) (hT κ) s
    dsimp only [AccessStructure.viewDistOf, blakleyShare] at hu
    rw [← hu, PMF.bind_map]
    rfl
  have h0 :
      blakleyLeakVsUniformGame (fun k => (params k).normal)
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T s₀ false D κ =
        (PMF.uniformOfFintype (↥(T κ) → F κ)).bind fun v => ProbComp.eval (D κ v) := by
    dsimp only [blakleyLeakVsUniformGame]
    simp_rw [PMF.monad_bind_eq_bind]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
    exact hlaw (s₀ κ)
  have h1 :
      blakleyLeakVsUniformGame (fun k => (params k).normal)
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T s₀ true D κ =
        (PMF.uniformOfFintype (↥(T κ) → F κ)).bind fun v => ProbComp.eval (D κ v) := by
    dsimp only [blakleyLeakVsUniformGame]
    simp_rw [PMF.monad_bind_eq_bind]
    simp only [↓reduceIte, hlaw, PMF.bind_const]
  rw [h0, h1, Game.advantage_self]

/-- When `e₀` lies in `T κ`'s normal span (e.g. degenerate `Fin.tail (normal i₀) = 0` or `t κ = 0`),
computable `blakleyLinearDistinguisher` achieves exact advantage `1 - |F κ|⁻¹`
(`(Fintype.card (F κ) - 1 : ℝ≥0) / Fintype.card (F κ)`) in `blakleyLeakVsUniformGame`. -/
theorem advantage_blakleyLeakVsUniform_of_span_e0
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ) (s₀ : ∀ κ, F κ) (κ : ℕ)
    (hspan : ∑ i : ↥(T κ), w κ i • normal κ i.val = Pi.single (0 : Fin (t κ + 1)) (1 : F κ)) :
    Game.advantage
      (blakleyLeakVsUniformGame normal Q T s₀ false (blakleyLinearDistinguisher T w s₀) κ)
      (blakleyLeakVsUniformGame normal Q T s₀ true (blakleyLinearDistinguisher T w s₀) κ) =
      (Fintype.card (F κ) - 1 : ℝ≥0) / Fintype.card (F κ) := by
  have hbody (s : F κ) :
      ((Q κ).bind fun r => ProbComp.eval (blakleyLinearDistinguisher T w s₀ κ
        fun i => dotProduct (normal κ i.val) (Fin.cons s r))) =
        PMF.pure (decide (s = s₀ κ)) := by
    simp_rw [blakleyLinearDistinguisher, accessSchemeReconstructDistinguisher, ProbComp.eval_pure,
      blakleyLinearCombine_share_eq hspan, PMF.bind_const]
  have hfalse :
      blakleyLeakVsUniformGame normal Q T s₀ false (blakleyLinearDistinguisher T w s₀) κ =
        PMF.pure true := by
    dsimp only [blakleyLeakVsUniformGame]
    simp_rw [PMF.monad_bind_eq_bind]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, hbody, decide_true]
  have htrue :
      (blakleyLeakVsUniformGame normal Q T s₀ true
        (blakleyLinearDistinguisher T w s₀) κ) true = (Fintype.card (F κ) : ℝ≥0∞)⁻¹ := by
    dsimp only [blakleyLeakVsUniformGame]
    simp_rw [PMF.monad_bind_eq_bind]
    simp only [↓reduceIte, hbody]
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (s₀ κ)]
    · simp [PMF.uniformOfFintype_apply]
    · intro s _ hs
      simp [PMF.pure_apply, hs]
    · simp
  have hsucc0 :
      Game.succProbability
        (blakleyLeakVsUniformGame normal Q T s₀ false (blakleyLinearDistinguisher T w s₀) κ) =
        1 := by
    rw [hfalse]
    simp [Game.succProbability]
  have hsucc1 :
      Game.succProbability
        (blakleyLeakVsUniformGame normal Q T s₀ true (blakleyLinearDistinguisher T w s₀) κ) =
        (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, htrue]
    simp
  have hcard : (1 : ℝ≥0) ≤ Fintype.card (F κ) := by
    exact_mod_cast Fintype.card_pos (α := F κ)
  have hne : (Fintype.card (F κ) : ℝ≥0) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F κ)
  rw [Game.advantage, hsucc0, hsucc1, ← NNReal.coe_inj]
  push_cast [hcard]
  have hle : ((Fintype.card (F κ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := F κ))
  rw [NNReal.dist_eq]
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  field_simp [hne]

/-- Pointwise `Game.IndistinguishableWithin` refutation of `blakleyLeakVsUniformGame` below
`1 - |F κ₀|⁻¹` when `e₀` lies in `T κ₀`'s normal span. -/
theorem not_indistinguishableWithin_blakleyLeakVsUniform_of_span_e0 {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ) (s₀ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(T κ) → F κ) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r₀ : Resource)
    (hadm : Within κ₀ r₀ (blakleyLinearDistinguisher T w s₀))
    (hspan : ∑ i : ↥(T κ₀), w κ₀ i • normal κ₀ i.val = Pi.single (0 : Fin (t κ₀ + 1)) (1 : F κ₀))
    (hε : ε κ₀ r₀ < (Fintype.card (F κ₀) - 1 : ℝ≥0) / Fintype.card (F κ₀)) :
    ¬ Game.IndistinguishableWithin
      (blakleyLeakVsUniformGame normal Q T s₀ false)
      (blakleyLeakVsUniformGame normal Q T s₀ true) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ (blakleyLinearDistinguisher T w s₀) hadm <| by
    rw [advantage_blakleyLeakVsUniform_of_span_e0 normal Q T w s₀ κ₀ hspan]
    exact hε

end ConcreteSeparations

end Cslib.Crypto.Protocols.SecretSharing
