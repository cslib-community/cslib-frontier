/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete hiding and binding of Pedersen verifiable secret sharing

Pedersen's scheme ([Pedersen1991]) commits to the sharing polynomial under two bases `g` and
`h = β • g`. This module states its two security properties as concrete bounds, with the second
base drawn by the experiment.

**Hiding.** `coalitionViewDist_eq` gives equal views for any two secrets when `β ≠ 0`. For uniform
`β` the only exception is `β = 0`, so a coalition of at most `threshold` parties that sees both
bases, all commitments and its shares has advantage at most `1 / |F|`
(`hidingGame_indistinguishableWithin`), for every class of distinguishers. The bound is attained:
when `h = 0` the first commitment is `secret • g`, and `zeroBaseTest` has advantage exactly
`1 / |F|` (`advantage_hidingGame_zeroBaseTest`), even for the empty coalition.

**Binding.** A dealer equivocates when it outputs one commitment vector and two openings by
authorized coalitions, both verifying, that reconstruct to different secrets. Over `ZMod q` with
`g ≠ 0`, `extractDLog` turns every equivocation into the discrete logarithm of `h`, so the dealer
succeeds at most as often as the solver that applies `Equivocation.dlog` to the dealer's output
wins the discrete-logarithm experiment `dlExperiment` (`succProbability_bindingExperiment_le`).
Conversely the dealer that applies `equivocation` to a solver's answer equivocates whenever the
answer is right and `β ≠ 0` (`dlAdvantage_le_bindingExperiment_add`), so the two experiments are
equivalent up to `1 / q`.

Both are inequalities between experiments, valid for every dealer and every solver, and this
module applies no hardness assumption. Dealers and solvers are functions into `ProbComp` with no
cost attached. Where some such solver always succeeds, as the identity does in the additive group
of `ZMod q`, the converse bound gives a dealer that equivocates with probability at least
`1 - 1 / q`, so binding is a property of restricted classes of dealers only. A `Game.SuccWithin`
bound for binding (`#4088`) would have to admit a dealer by a property of the solver built from
it, which is a reduction-admissibility premise; computational `Game.SuccWithin` and asymptotic
binding (`#5684`) are left out of scope here.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.hidingGame`: a distinguisher run on the
  bases and a coalition's view, for a uniform second base.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Opening`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Equivocation`: a coalition with its claimed
  shares, and a commitment vector with two openings.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.bindingExperiment`: the experiment in which
  a dealer tries to equivocate.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Equivocation.dlog`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.equivocation`: the maps on outputs that
  give the reductions in the two directions.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.hidingGame_indistinguishableWithin`:
  hiding with error `1 / |F|`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.advantage_hidingGame_zeroBaseTest`: a
  distinguisher with advantage exactly `1 / |F|`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.succProbability_bindingExperiment_le`:
  equivocation is at most as likely as solving the discrete logarithm.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.dlAdvantage_le_bindingExperiment_add`:
  the converse, with additive loss `1 / q`.

## References

* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991]. The scheme and both properties are Pedersen's. The experiments with a
  sampled second base, the error `1 / |F|` and its tightness are this module's formulation.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped NNReal ENNReal

/-! ### Hiding -/

section Hiding

variable {Resource : Type*} {F G Party : ℕ → Type*} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
  [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (F κ) (G κ)] [∀ κ, Fintype (Party κ)]

/-- The Pedersen hiding experiment for the coalition `I κ` and the secret `secret κ`: draw a
uniform `β`, deal with the bases `g κ` and `β • g κ`, and let the distinguisher `D κ` judge the
second base together with all commitments and the coalition's shares. -/
@[expose] noncomputable def hidingGame (params : ∀ κ, Params (F κ) (Party κ)) (g : ∀ κ, G κ)
    (I : ∀ κ, Finset (Party κ)) (secret : ∀ κ, F κ)
    (D : ∀ κ, G κ → Dealing (F κ) (G κ) (I κ) (params κ).threshold → ProbComp Bool) (κ : ℕ) :
    Game :=
  (PMF.uniformOfFintype (F κ)).bind fun β =>
    (coalitionViewDist (params κ) (g κ) (β • g κ) (I κ) (secret κ)).bind fun view =>
      (D κ (β • g κ) view).eval

/-- **Statistical hiding of Pedersen VSS, concretely.** For a uniform second base, the views of a
coalition of at most `threshold` parties for any two secrets are indistinguishable with error
`1 / |F|`, for every class of distinguishers: the views agree unless `β = 0`. -/
theorem hidingGame_indistinguishableWithin (params : ∀ κ, Params (F κ) (Party κ)) (g : ∀ κ, G κ)
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold) (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, G κ → Dealing (F κ) (G κ) (I κ) (params κ).threshold → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (hidingGame params g I s₀) (hidingGame params g I s₁) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) := fun κ _ D _ => by
  classical
  let err : F κ → Game := fun β => PMF.pure (decide (0 = β))
  refine (Game.advantage_bind_le_succProbability_bind _ _ _ err fun β => ?_).trans_eq ?_
  · by_cases hβ : β = 0
    · simp only [err, hβ, decide_true, PMF.pure_apply, ↓reduceIte]
      exact ⟨le_add_of_le_right (PMF.coe_le_one _ _), le_add_of_le_right (PMF.coe_le_one _ _)⟩
    · rw [coalitionViewDist_eq (params κ) ⟨β, hβ, rfl⟩ (I κ) (hI κ) (s₀ κ) (s₁ κ)]
      exact ⟨le_self_add, le_self_add⟩
  · rw [Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true]
    simp

/-- The distinguisher that accepts when the second base is `0` and the first commitment is
`target κ • g κ`. -/
@[expose] def zeroBaseTest [∀ κ, DecidableEq (G κ)] {params : ∀ κ, Params (F κ) (Party κ)}
    {I : ∀ κ, Finset (Party κ)} (g : ∀ κ, G κ) (target : ∀ κ, F κ) (κ : ℕ) (h : G κ)
    (view : Dealing (F κ) (G κ) (I κ) (params κ).threshold) : ProbComp Bool :=
  pure (decide (h = 0 ∧ view.commitments 0 = target κ • g κ))

/-- **The hiding error is attained.** When `g κ ≠ 0`, `zeroBaseTest` for `s₀` distinguishes
dealings of `s₀` from dealings of any other secret with advantage exactly `1 / |F|`, for every
coalition: it accepts exactly when `β = 0` and the secret is `s₀`. -/
theorem advantage_hidingGame_zeroBaseTest [∀ κ, DecidableEq (G κ)]
    (params : ∀ κ, Params (F κ) (Party κ)) (g : ∀ κ, G κ) (I : ∀ κ, Finset (Party κ))
    (s₀ s₁ : ∀ κ, F κ) (κ : ℕ) (hg : g κ ≠ 0) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage (hidingGame params g I s₀ (zeroBaseTest g s₀) κ)
      (hidingGame params g I s₁ (zeroBaseTest g s₀) κ) = (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  classical
  have key : ∀ s : ∀ κ, F κ, hidingGame params g I s (zeroBaseTest g s₀) κ =
      (PMF.uniformOfFintype (F κ)).bind fun β => PMF.pure (decide (0 = β ∧ s κ = s₀ κ)) :=
    fun s => by
      unfold hidingGame
      congr 1
      funext β
      simp only [zeroBaseTest, coalitionViewDist, dealDist, PMF.map_comp, PMF.bind_map,
        Function.comp_def, Dealing.restrict, commit_zero, ProbComp.eval_pure]
      by_cases hβ : β = 0
      · simp [hβ, (smul_left_injective (F κ) hg).eq_iff]
      · simp [Ne.symm hβ, smul_ne_zero hβ hg]
  rw [key s₀, key s₁]
  simp only [hne, and_false, decide_false, PMF.bind_const, Game.advantage_pure_false, and_true,
    Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true]
  simp

end Hiding

/-! ### Openings and equivocations -/

/-- An opening of a commitment vector: a coalition together with the share values and blinding
shares it presents. Only the entries of parties in the coalition are used. -/
structure Opening (F Party : Type*) where
  /-- The coalition that opens. -/
  parties : Finset Party
  /-- The share of the secret polynomial presented by each party. -/
  value : Party → F
  /-- The share of the blinding polynomial presented by each party. -/
  blinding : Party → F

/-- A dealer's attempt to equivocate: one commitment vector and two openings of it. -/
structure Equivocation (F G Party : Type*) (t : ℕ) where
  /-- The published commitment vector. -/
  commitments : Fin (t + 1) → G
  /-- The first opening. -/
  first : Opening F Party
  /-- The second opening. -/
  second : Opening F Party

section Field

variable {F G Party : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- The secret that the opening reconstructs. -/
@[expose] noncomputable def Opening.secret (params : Params F Party) (o : Opening F Party) : F :=
  reconstruct params o.parties fun j => o.value j

/-- The blinding value that the opening reconstructs. -/
@[expose] noncomputable def Opening.blindingSecret (params : Params F Party)
    (o : Opening F Party) : F :=
  reconstruct params o.parties fun j => o.blinding j

/-- The opening is by an authorized coalition, and every share in it verifies against `C`. -/
@[expose] def Opening.Verifies (params : Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) (o : Opening F Party) : Prop :=
  authorized params o.parties ∧
    ∀ j ∈ o.parties, verifyShare params g h C j (o.value j) (o.blinding j)

instance [DecidableEq G] (params : Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) (o : Opening F Party) :
    Decidable (o.Verifies params g h C) :=
  inferInstanceAs (Decidable (params.threshold + 1 ≤ o.parties.card ∧ _))

/-- The equivocation succeeds: both openings verify against the commitment vector, and they
reconstruct different secrets. -/
@[expose] def Equivocation.Valid (params : Params F Party) (g h : G)
    (e : Equivocation F G Party params.threshold) : Prop :=
  e.first.Verifies params g h e.commitments ∧ e.second.Verifies params g h e.commitments ∧
    e.first.secret params ≠ e.second.secret params

noncomputable instance [DecidableEq F] [DecidableEq G] (params : Params F Party) (g h : G)
    (e : Equivocation F G Party params.threshold) : Decidable (e.Valid params g h) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The discrete logarithm that `extractDLog` reads off the two openings. -/
@[expose] noncomputable def Equivocation.dlog (params : Params F Party)
    (e : Equivocation F G Party params.threshold) : F :=
  extractDLog (e.first.secret params) (e.first.blindingSecret params) (e.second.secret params)
    (e.second.blindingSecret params)

/-- A successful equivocation yields the discrete logarithm of `h` to the base `g ≠ 0`. -/
theorem Equivocation.dlog_smul_eq (params : Params F Party) {g h : G} (hg : g ≠ 0)
    {e : Equivocation F G Party params.threshold} (he : e.Valid params g h) :
    e.dlog params • g = h :=
  (extractDLog_smul_eq_of_reconstruct_ne params hg e.commitments he.1.1 he.2.1.1 _ _ _ _
    (fun j => he.1.2 j j.property) (fun j => he.2.1.2 j j.property) he.2.2).2

/-- The equivocation built from a claimed discrete logarithm `b` of the second base: commit to the
zero vector, open it once with all shares `0`, and once with every share value `1` and every
blinding share `-b⁻¹`. Both openings are by all parties. -/
@[expose] def equivocation (params : Params F Party) (b : F) :
    Equivocation F G Party params.threshold where
  commitments := 0
  first := { parties := Finset.univ, value := 0, blinding := 0 }
  second := { parties := Finset.univ, value := fun _ => 1, blinding := fun _ => -b⁻¹ }

/-- With the true discrete logarithm `b ≠ 0` of the second base, `equivocation` succeeds: the two
openings reconstruct `0` and `1`. -/
theorem equivocation_valid (params : Params F Party) (g : G) {b : F} (hb : b ≠ 0) :
    (equivocation params b : Equivocation F G Party params.threshold).Valid params g (b • g) := by
  have hone : reconstruct params Finset.univ (fun _ => (1 : F)) = 1 := by
    simpa using reconstruct_share_eq_secret params 0 (1 : F) (authorized_univ params)
  refine ⟨⟨authorized_univ params, fun j _ => ?_⟩, ⟨authorized_univ params, fun j _ => ?_⟩, ?_⟩
  · simp [verifyShare, equivocation, Feldman.evalCommit]
  · simp [verifyShare, equivocation, Feldman.evalCommit, smul_smul, inv_mul_cancel₀ hb]
  · exact (reconstruct_zero params Finset.univ).trans_ne (zero_ne_one.trans_eq hone.symm)

end Field

/-! ### Binding -/

section Binding

variable {q : ℕ} [Fact q.Prime] {G Party : Type} [AddCommGroup G] [Module (ZMod q) G]
  [Fintype Party]

/-- The Pedersen binding experiment in the group generated by `g`: draw a uniform `β`, give the
dealer the second base `β • g`, and accept when its output is a successful equivocation. -/
@[expose] noncomputable def bindingExperiment [DecidableEq G] (params : Params (ZMod q) Party)
    (g : G) (A : G → ProbComp (Equivocation (ZMod q) G Party params.threshold)) : Experiment := do
  let β ← $ᵗ ZMod q
  let e ← A (β • g)
  return decide (e.Valid params g (β • g))

/-- **Binding of Pedersen VSS from the discrete logarithm.** When `g ≠ 0`, a dealer equivocates
at most as often as the solver that maps the dealer's output through `Equivocation.dlog` solves
the discrete logarithm: there is no loss. -/
theorem succProbability_bindingExperiment_le [DecidableEq G] (params : Params (ZMod q) Party)
    {g : G} (hg : g ≠ 0) (A : G → ProbComp (Equivocation (ZMod q) G Party params.threshold)) :
    Experiment.succProbability (bindingExperiment params g A) ≤
      dlAdvantage q g fun h => (fun e => e.dlog params) <$> A h := by
  refine Game.succProbability_mono ?_
  simp only [bindingExperiment, dlExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ _ fun β _ => ?_
  refine PMF.bind_apply_mono_on_support _ _ fun e _ => ?_
  by_cases he : e.Valid params g (β • g)
  · simp [he, smul_left_injective (ZMod q) hg (e.dlog_smul_eq params hg he)]
  · simp [he]

/-- **Equivocation from the discrete logarithm.** A discrete-logarithm solver wins at most as
often as the dealer that maps the solver's answer through `equivocation` equivocates, plus `1 / q`
for the instance `β = 0`. -/
theorem dlAdvantage_le_bindingExperiment_add [DecidableEq G]
    (params : Params (ZMod q) Party) (g : G) (B : G → ProbComp (ZMod q)) :
    dlAdvantage q g B ≤
      Experiment.succProbability
          (bindingExperiment params g fun h => equivocation params <$> B h) +
        (q : ℝ≥0)⁻¹ := by
  have hzero : ((PMF.uniformOfFintype (ZMod q)).bind fun β => PMF.pure (decide (0 = β))) true =
      ((q : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
    simp
  rw [dlAdvantage, Experiment.succProbability, Experiment.succProbability, Game.succProbability,
    Game.succProbability, ← ENNReal.toNNReal_coe ((q : ℝ≥0)⁻¹), ← hzero,
    ← ENNReal.toNNReal_add (PMF.apply_ne_top _ true) (PMF.apply_ne_top _ true)]
  refine ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ true, PMF.apply_ne_top _ true⟩) ?_
  simp only [bindingExperiment, dlExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine PMF.bind_apply_le_add_on_support _ true fun β _ => ?_
  by_cases hβ : β = 0
  · simp only [hβ, decide_true, PMF.pure_apply, ↓reduceIte]
    exact le_add_of_le_right (PMF.coe_le_one _ _)
  · refine le_add_of_le_left (PMF.bind_apply_mono_on_support _ _ fun b _ => ?_)
    by_cases hb : b = β
    · simp [hb, equivocation_valid params g hβ]
    · simp [hb]

end Binding

end Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen
