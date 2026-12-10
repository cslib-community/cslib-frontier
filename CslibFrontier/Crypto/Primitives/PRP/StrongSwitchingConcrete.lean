/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRP.BirthdayAttack
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Primitives.PRP.StrongSwitching
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Concrete PRP/PRF Strong Switching Bounds and Separations

This module lifts the finite-type PRP/PRF switching bounds from
`CslibFrontier.Crypto.Primitives.PRP.StrongSwitching` and the collision lower bounds from
`CslibFrontier.Crypto.Primitives.PRP.BirthdayAttack` into resource-polymorphic
`Game.IndistinguishableWithin` guarantees, exact `q ≤ 1` and `[Subsingleton D]` (`0`-advantage)
boundaries, and computable `q = 2` separations.

## Main results

* `Cslib.Crypto.PRP.strongForgetfulGame`, `Cslib.Crypto.PRP.strongForwardPRFGame`: concrete
  `Game (StrongAdversary D)` targets for lazy non-injective cache switching and forward-only PRF
  answers with independent uniform inverse answers.
* `Cslib.Crypto.PRP.strongIdeal_forgetful_indistinguishableWithin`,
  `Cslib.Crypto.PRP.ideal_prfIdeal_indistinguishableWithin`,
  `Cslib.Crypto.PRP.strongIdeal_forgetful_indistinguishable_of_within`,
  `Cslib.Crypto.PRP.ideal_prfIdeal_indistinguishable_of_within`: resource-polymorphic
  `q.choose 2 / |D|` switching bounds and asymptotic `Game.Indistinguishable` recovery.
* `Cslib.Crypto.PRP.prf_of_prp_indistinguishableWithin`,
  `Cslib.Crypto.PRP.prp_of_prf_indistinguishableWithin`,
  `Cslib.Crypto.PRP.prp_of_strongPRP_indistinguishableWithin`,
  `Cslib.Crypto.PRP.prf_of_strongPRP_indistinguishableWithin`,
  `Cslib.Crypto.PRP.strongForgetful_of_strongPRP_indistinguishableWithin`,
  `Cslib.Crypto.PRP.strongPRP_of_strongForgetful_indistinguishableWithin`: concrete
  PRP/PRF/strong-PRP security transfers (including query-bounded strong-to-forward transfers).
* `Cslib.Crypto.PRP.strongIdeal_forgetful_indistinguishableWithin_le_one`,
  `Cslib.Crypto.PRP.ideal_prfIdeal_indistinguishableWithin_le_one`,
  `Cslib.Crypto.PRP.prpAdvantage_eq_prfAdvantage_of_isQueryBounded_one`,
  `Cslib.Crypto.PRP.ideal_prfIdeal_subsingleton_indistinguishableWithin`,
  `Cslib.Crypto.PRP.strongIdeal_forgetful_subsingleton_indistinguishableWithin`: exact
  `0`-advantage boundaries for `q ≤ 1` queries or `|D| = 1`.
* `Cslib.Crypto.PRP.strongAdaptiveInverseHitTest`,
  `Cslib.Crypto.PRP.isQueryBounded_strongAdaptiveInverseHitTest`,
  `Cslib.Crypto.PRP.advantage_strongAdaptiveInverseHitTest`,
  `Cslib.Crypto.PRP.advantage_ideal_prfIdeal_birthdayDistinguisher`,
  `Cslib.Crypto.PRP.min_le_advantage_ideal_prfIdeal_of_injective`,
  `Cslib.Crypto.PRP.strongRoundtripTest`,
  `Cslib.Crypto.PRP.isQueryBounded_strongRoundtripTest`,
  `Cslib.Crypto.PRP.advantage_strongRoundtripTest`: sharp computable `q = 2` and birthday
  separations usable directly with `Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023]
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988]
-/

public section

namespace Cslib.Crypto.PRP

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomPermutation
open scoped ENNReal NNReal

section ConcreteGames

/-- Concrete `Game` wrapper for the forgetful bidirectional lazy-cache experiment
`ProbOracleComp.runWith forgetfulAnswer A []` over `StrongAdversary D`. -/
@[expose] noncomputable def strongForgetfulGame (D : Type) [Fintype D] [DecidableEq D]
    [Nonempty D] (A : StrongAdversary D) (_ : ℕ) : Game :=
  (ProbOracleComp.runWith forgetfulAnswer A []).map Prod.fst

/-- Concrete `Game` answering forward queries via a uniform random function `f : D → D` and
inverse queries independently uniformly over `D`. On `StrongAdversary.ofForward B` this coincides
with `PRF.idealExperiment B`, while on bidirectional queries it has no permutation inverse. -/
@[expose] noncomputable def strongForwardPRFGame (D : Type) [Fintype D] [DecidableEq D]
    [Nonempty D] (A : StrongAdversary D) (_ : ℕ) : Game :=
  ProbComp.eval do
    let f ← ProbComp.uniform (D → D)
    A.run fun q => match q with
      | .forward x => pure (f x)
      | .inverse _ => ProbComp.uniform D

/-- On forward-only adversaries `StrongAdversary.ofForward B`, `strongForwardPRFGame` coincides
with `PRF.idealExperiment B`. -/
theorem strongForwardPRFGame_ofForward (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    (B : PRF.Adversary D D) (n : ℕ) :
    strongForwardPRFGame D (StrongAdversary.ofForward B) n =
      ProbComp.eval (PRF.idealExperiment B) := by
  simp only [strongForwardPRFGame, StrongAdversary.ofForward, PRF.idealExperiment,
    ProbOracleComp.run_simulate, ProbOracleComp.run_query, ProbComp.eval_bind]

end ConcreteGames

section SwitchingBounds

/-- Strong PRP/PRF switching under an arbitrary resource predicate `Within`: if every admitted
adversary makes at most `q n r` bidirectional queries, `strongIdealExperiment` and
`strongForgetfulGame D` are within `((q n r).choose 2 : ℝ≥0) / Fintype.card D`. -/
theorem strongIdeal_forgetful_indistinguishableWithin {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {Resource : Type*} (Within : ℕ → Resource → StrongAdversary D → Prop)
    (q : ℕ → Resource → ℕ) (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r)) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForgetfulGame D) Within
      (fun n r => ((q n r).choose 2 : ℝ≥0) / Fintype.card D) := by
  intro n r A hA
  change Game.advantage (ProbComp.eval (strongIdealExperiment A))
    ((ProbOracleComp.runWith forgetfulAnswer A []).map Prod.fst) ≤ _
  exact NNReal.coe_le_coe.mp (by
    simpa using advantage_strongIdealExperiment_forgetful_le (hQ n r A hA))

/-- Forward-only PRP/PRF switching under an arbitrary resource predicate `Within`: if every
admitted adversary makes at most `q n r` queries, `PRP.idealExperiment` and `PRF.idealExperiment`
are within `((q n r).choose 2 : ℝ≥0) / Fintype.card D`. -/
theorem ideal_prfIdeal_indistinguishableWithin {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {Resource : Type*} (Within : ℕ → Resource → PRF.Adversary D D → Prop)
    (q : ℕ → Resource → ℕ) (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r)) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (idealExperiment A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A)) Within
      (fun n r => ((q n r).choose 2 : ℝ≥0) / Fintype.card D) := by
  intro n r A hA
  exact NNReal.coe_le_coe.mp (by
    simpa using advantage_idealExperiment_prfIdealExperiment_le (hQ n r A hA))

/-- Recover asymptotic `Game.Indistinguishable` on a family of finite domains `D n` when every
admitted family of `StrongAdversary (D n)` has negligible `q.choose 2 / |D n|`. -/
theorem strongIdeal_forgetful_indistinguishable_of_within {D : ℕ → Type}
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)] {Resource : Type*}
    {Within : ∀ n, Resource → StrongAdversary (D n) → Prop} {q : ℕ → Resource → ℕ}
    (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r))
    {Poly : (∀ n, StrongAdversary (D n)) → Prop}
    (hpoly : ∀ A, Poly A → ∃ r : ℕ → Resource, (∀ n, Within n (r n) (A n)) ∧
      Negligible fun n => ((q n (r n)).choose 2 : ℝ≥0) / Fintype.card (D n)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (strongIdealExperiment (A n)))
      (fun A n => strongForgetfulGame (D n) (A n) n) Poly := by
  intro A hA
  rcases hpoly A hA with ⟨r, hw, hneg⟩
  refine negligible_of_le hneg fun n => ?_
  exact strongIdeal_forgetful_indistinguishableWithin (fun _ => Within n) (fun _ => q n)
    (fun _ s B hB => hQ n s B hB) n (r n) (A n) (hw n)

/-- Recover asymptotic `Game.Indistinguishable` on `PRP.idealExperiment` vs `PRF.idealExperiment`
for any adversary class `Poly` admitting polynomial `q.choose 2 / |D n|`. -/
theorem ideal_prfIdeal_indistinguishable_of_within {D : ℕ → Type}
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)] {Resource : Type*}
    {Within : ∀ n, Resource → PRF.Adversary (D n) (D n) → Prop} {q : ℕ → Resource → ℕ}
    (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r))
    {Poly : (∀ n, PRF.Adversary (D n) (D n)) → Prop}
    (hpoly : ∀ A, Poly A → ∃ r : ℕ → Resource, (∀ n, Within n (r n) (A n)) ∧
      Negligible fun n => ((q n (r n)).choose 2 : ℝ≥0) / Fintype.card (D n)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (idealExperiment (A n)))
      (fun A n => ProbComp.eval (PRF.idealExperiment (A n))) Poly := by
  intro A hA
  rcases hpoly A hA with ⟨r, hw, hneg⟩
  refine negligible_of_le hneg fun n => ?_
  exact ideal_prfIdeal_indistinguishableWithin (fun _ => Within n) (fun _ => q n)
    (fun _ s B hB => hQ n s B hB) n (r n) (A n) (hw n)

end SwitchingBounds

section TwoSidedTransfers

/-- Concrete PRP security within `ε` implies PRF security within
`ε n r + ((q n r).choose 2 : ℝ≥0) / Fintype.card D`. -/
theorem prf_of_prp_indistinguishableWithin {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Nonempty D] (E : Key → Equiv.Perm D) {Resource : Type*}
    {Within : ℕ → Resource → PRF.Adversary D D → Prop} {ε : ℕ → Resource → ℝ≥0}
    (q : ℕ → Resource → ℕ) (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r))
    (hprp : Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (realExperiment E A))
      (fun A _ => ProbComp.eval (idealExperiment A)) Within ε) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (PRF.realExperiment (fun k => ⇑(E k)) A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A)) Within
      (fun n r => ε n r + ((q n r).choose 2 : ℝ≥0) / Fintype.card D) :=
  hprp.trans (ideal_prfIdeal_indistinguishableWithin Within q hQ)

/-- Concrete PRF security within `ε` implies PRP security within
`ε n r + ((q n r).choose 2 : ℝ≥0) / Fintype.card D`. -/
theorem prp_of_prf_indistinguishableWithin {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Nonempty D] (E : Key → Equiv.Perm D) {Resource : Type*}
    {Within : ℕ → Resource → PRF.Adversary D D → Prop} {ε : ℕ → Resource → ℝ≥0}
    (q : ℕ → Resource → ℕ) (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r))
    (hprf : Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (PRF.realExperiment (fun k => ⇑(E k)) A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A)) Within ε) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (realExperiment E A))
      (fun A _ => ProbComp.eval (idealExperiment A)) Within
      (fun n r => ε n r + ((q n r).choose 2 : ℝ≥0) / Fintype.card D) :=
  hprf.trans (ideal_prfIdeal_indistinguishableWithin Within q hQ).symm

/-- Query-bounded strong PRP security implies forward-only PRP security for any target resource
predicate `Within` bounded by `q n r` queries (`StrongAdversary.isQueryBounded_ofForward`). -/
theorem prp_of_strongPRP_indistinguishableWithin {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] (E : Key → Equiv.Perm D) {Resource : Type*}
    {Within : ℕ → Resource → PRF.Adversary D D → Prop}
    (q : ℕ → Resource → ℕ) (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r))
    {ε : ℕ → ℕ → ℝ≥0}
    (hstrong : Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongRealExperiment E A))
      (fun A _ => ProbComp.eval (strongIdealExperiment A))
      (fun _ b A => A.IsQueryBounded b) ε) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (realExperiment E A))
      (fun A _ => ProbComp.eval (idealExperiment A)) Within
      (fun n r => ε n (q n r)) := by
  intro n r A hA
  change advantage E A ≤ ε n (q n r)
  rw [← strongAdvantage_ofForward]
  exact hstrong n (q n r) (StrongAdversary.ofForward A)
    (StrongAdversary.isQueryBounded_ofForward (hQ n r A hA))

/-- Query-bounded strong PRP security implies forward-only PRF security within
`ε n (q n r) + ((q n r).choose 2 : ℝ≥0) / Fintype.card D`. -/
theorem prf_of_strongPRP_indistinguishableWithin {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Nonempty D] (E : Key → Equiv.Perm D) {Resource : Type*}
    {Within : ℕ → Resource → PRF.Adversary D D → Prop}
    (q : ℕ → Resource → ℕ) (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r))
    {ε : ℕ → ℕ → ℝ≥0}
    (hstrong : Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongRealExperiment E A))
      (fun A _ => ProbComp.eval (strongIdealExperiment A))
      (fun _ b A => A.IsQueryBounded b) ε) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (PRF.realExperiment (fun k => ⇑(E k)) A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A)) Within
      (fun n r => ε n (q n r) + ((q n r).choose 2 : ℝ≥0) / Fintype.card D) :=
  prf_of_prp_indistinguishableWithin E q hQ
    (prp_of_strongPRP_indistinguishableWithin E q hQ hstrong)

/-- Concrete strong PRP security implies indistinguishability from `strongForgetfulGame D` within
`ε n r + ((q n r).choose 2 : ℝ≥0) / Fintype.card D`. -/
theorem strongForgetful_of_strongPRP_indistinguishableWithin {Key D : Type} [Fintype Key]
    [Nonempty Key] [Fintype D] [DecidableEq D] [Nonempty D] (E : Key → Equiv.Perm D)
    {Resource : Type*} {Within : ℕ → Resource → StrongAdversary D → Prop}
    {ε : ℕ → Resource → ℝ≥0} (q : ℕ → Resource → ℕ)
    (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r))
    (hstrong : Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongRealExperiment E A))
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) Within ε) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongRealExperiment E A))
      (strongForgetfulGame D) Within
      (fun n r => ε n r + ((q n r).choose 2 : ℝ≥0) / Fintype.card D) :=
  hstrong.trans (strongIdeal_forgetful_indistinguishableWithin Within q hQ)

/-- Conversely, indistinguishability from `strongForgetfulGame D` within `ε` implies strong PRP
security within `ε n r + ((q n r).choose 2 : ℝ≥0) / Fintype.card D`. -/
theorem strongPRP_of_strongForgetful_indistinguishableWithin {Key D : Type} [Fintype Key]
    [Nonempty Key] [Fintype D] [DecidableEq D] [Nonempty D] (E : Key → Equiv.Perm D)
    {Resource : Type*} {Within : ℕ → Resource → StrongAdversary D → Prop}
    {ε : ℕ → Resource → ℝ≥0} (q : ℕ → Resource → ℕ)
    (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r))
    (hforg : Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongRealExperiment E A))
      (strongForgetfulGame D) Within ε) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongRealExperiment E A))
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) Within
      (fun n r => ε n r + ((q n r).choose 2 : ℝ≥0) / Fintype.card D) :=
  hforg.trans (strongIdeal_forgetful_indistinguishableWithin Within q hQ).symm

end TwoSidedTransfers

section ZeroAdvantageBoundaries

/-- For at most `1` bidirectional query (`q n r ≤ 1`), `strongIdealExperiment` and
`strongForgetfulGame D` have exact `0` distinguishing advantage. -/
theorem strongIdeal_forgetful_indistinguishableWithin_le_one {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {Resource : Type*} (Within : ℕ → Resource → StrongAdversary D → Prop)
    (q : ℕ → Resource → ℕ) (hq : ∀ n r, q n r ≤ 1)
    (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r)) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForgetfulGame D) Within
      (fun _ _ => 0) := by
  intro n r A hA
  have hle := strongIdeal_forgetful_indistinguishableWithin Within q hQ n r A hA
  have hch : (q n r).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (hq n r) Nat.one_lt_two)
  simpa [hch] using hle

/-- For at most `1` forward query (`q n r ≤ 1`), `PRP.idealExperiment` and `PRF.idealExperiment`
have exact `0` distinguishing advantage. -/
theorem ideal_prfIdeal_indistinguishableWithin_le_one {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {Resource : Type*} (Within : ℕ → Resource → PRF.Adversary D D → Prop)
    (q : ℕ → Resource → ℕ) (hq : ∀ n r, q n r ≤ 1)
    (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (q n r)) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (idealExperiment A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A)) Within
      (fun _ _ => 0) := by
  intro n r A hA
  have hle := ideal_prfIdeal_indistinguishableWithin Within q hQ n r A hA
  have hch : (q n r).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (hq n r) Nat.one_lt_two)
  simpa [hch] using hle

/-- On any `1`-query adversary, the PRP and PRF distinguishing advantages of `E` are identical. -/
theorem prpAdvantage_eq_prfAdvantage_of_isQueryBounded_one {Key D : Type} [Fintype Key]
    [Nonempty Key] [Fintype D] [DecidableEq D] [Nonempty D] (E : Key → Equiv.Perm D)
    {A : PRF.Adversary D D} (hQ : A.IsQueryBounded 1) :
    advantage E A = PRF.advantage (fun k => ⇑(E k)) A := by
  have hsub := abs_advantage_sub_prfAdvantage_le E hQ
  have h0 : |(advantage E A : ℝ) - (PRF.advantage (fun k => ⇑(E k)) A : ℝ)| = 0 :=
    le_antisymm (by simpa using hsub) (abs_nonneg _)
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_eq_zero.mp h0))

/-- When `|D| = 1` (`[Subsingleton D]`), every function `D → D` is the identity, so
`PRP.idealExperiment` and `PRF.idealExperiment` are identical (`0` advantage) for every adversary,
even without any query bound. -/
theorem ideal_prfIdeal_subsingleton_indistinguishableWithin {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] [Subsingleton D] {Resource : Type*}
    (Within : ℕ → Resource → PRF.Adversary D D → Prop) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (idealExperiment A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A)) Within
      (fun _ _ => 0) := by
  intro n r A _
  have heq : ProbComp.eval (idealExperiment A) = ProbComp.eval (PRF.idealExperiment A) := by
    have hperm : ∀ π : Equiv.Perm D,
        (fun x : D => (pure (π x) : ProbComp D)) = fun x => pure x :=
      fun π => funext fun _ => congrArg pure (Subsingleton.elim _ _)
    have hfn : ∀ f : D → D, (fun x : D => (pure (f x) : ProbComp D)) = fun x => pure x :=
      fun f => funext fun _ => congrArg pure (Subsingleton.elim _ _)
    simp only [idealExperiment, PRF.idealExperiment, ProbComp.eval_bind, hperm, hfn,
      PMF.bind_const]
  dsimp only
  rw [heq, Game.advantage_self]

private theorem evalPerm_eq_const {D : Type} [Subsingleton D] (π : Equiv.Perm D) (d₀ : D) :
    (fun q : PermQuery D => evalPerm π q) = fun _ => d₀ :=
  funext fun _ => Subsingleton.elim _ _

/-- When `|D| = 1` (`[Subsingleton D]`), `strongIdealExperiment` and `strongForgetfulGame D` are
identical (`0` advantage) for every bidirectional adversary, even without any query bound. -/
theorem strongIdeal_forgetful_subsingleton_indistinguishableWithin {D : Type} [Fintype D]
    [DecidableEq D] [Nonempty D] [Subsingleton D] {Resource : Type*}
    (Within : ℕ → Resource → StrongAdversary D → Prop) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForgetfulGame D) Within
      (fun _ _ => 0) := by
  intro n r A _
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have hstep : ∀ (q : PermQuery D) (c : Cache D), True →
      (forgetfulAnswer q c).map (fun p => (p.1, ())) =
        (StateT.lift (PMF.pure d₀) : StateT Unit PMF D) () := by
    intro q c _
    have hconst : (fun p : D × Cache D => (p.1, ())) = Function.const (D × Cache D) (d₀, ()) :=
      funext fun p => Prod.ext (Subsingleton.elim _ _) rfl
    rw [hconst, PMF.map_const]
    simp [StateT.lift]
  have hfst := ProbOracleComp.runWith_map_fst_of_invariant forgetfulAnswer
    (fun (_ : PermQuery D) => (StateT.lift (PMF.pure d₀) : StateT Unit PMF D))
    (fun _ => ()) (fun _ => True) (fun _ _ _ _ _ _ => trivial) hstep A [] trivial
  rw [ProbOracleComp.runWith_lift, OracleComp.evalWith_eq_interpret,
    ProbOracleComp.interpret_pure_eq_eval_run, PMF.map_comp] at hfst
  have hideal : ProbComp.eval (strongIdealExperiment A) =
      ProbComp.eval (A.run fun _ => pure d₀) := by
    simp only [strongIdealExperiment, ProbComp.eval_bind, evalPerm_eq_const _ d₀, PMF.bind_const]
  dsimp only
  rw [hideal, strongForgetfulGame, hfst,
    show (Prod.fst ∘ fun a : Bool => (a, ())) = id from rfl, PMF.map_id, Game.advantage_self]

end ZeroAdvantageBoundaries

section Separations

/-- Computable `2`-query strong adversary that queries `y ← forward x₀` and then queries
`x ← inverse (step y)`, outputting `decide (x = x₀)`. When `∀ y, step y ≠ y`, a permutation
never returns `x₀`, whereas `forgetfulAnswer` collides back onto `x₀` with probability `|D|⁻¹`. -/
@[expose] def strongAdaptiveInverseHitTest {D : Type} [DecidableEq D] (x₀ : D) (step : D → D) :
    StrongAdversary D := (do
  let y ← ProbOracleComp.query (spec := PermOracleSpec D) (PermQuery.forward x₀)
  let x ← ProbOracleComp.query (spec := PermOracleSpec D) (PermQuery.inverse (step y))
  pure (decide (x = x₀)) : ProbOracleComp (PermOracleSpec D) Bool)

/-- `strongAdaptiveInverseHitTest x₀ step` makes at most `2` bidirectional queries. -/
theorem isQueryBounded_strongAdaptiveInverseHitTest {D : Type} [DecidableEq D]
    (x₀ : D) (step : D → D) : (strongAdaptiveInverseHitTest x₀ step).IsQueryBounded 2 := by
  change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
  exact (ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
    (ProbOracleComp.isCostBounded_query _ _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Under `strongIdealExperiment`, `strongAdaptiveInverseHitTest x₀ step` always returns `false`
when `∀ y, step y ≠ y`. -/
theorem eval_strongIdealExperiment_strongAdaptiveInverseHitTest {D : Type} [Fintype D]
    [DecidableEq D] (x₀ : D) {step : D → D} (hstep : ∀ y, step y ≠ y) :
    ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest x₀ step)) =
      PMF.pure false := by
  have hπ : ∀ π : Equiv.Perm D,
      ProbComp.eval ((strongAdaptiveInverseHitTest x₀ step).run fun q => pure (evalPerm π q)) =
        PMF.pure false := by
    intro π
    have hne : π.symm (step (π x₀)) ≠ x₀ := fun h =>
      hstep (π x₀) (by simpa using congrArg π h)
    simp [strongAdaptiveInverseHitTest, evalPerm, hne]
  simp only [strongIdealExperiment, ProbComp.eval_bind, hπ, PMF.bind_const]

/-- Under `strongForgetfulGame D`, `strongAdaptiveInverseHitTest x₀ step` returns `true` with the
probability that an independent uniform element of `D` equals `x₀` when `∀ y, step y ≠ y`. -/
theorem strongForgetfulGame_strongAdaptiveInverseHitTest {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (x₀ : D) {step : D → D} (hstep : ∀ y, step y ≠ y) (n : ℕ) :
    strongForgetfulGame D (strongAdaptiveInverseHitTest x₀ step) n =
      (PMF.uniformOfFintype D).map (fun x => decide (x = x₀)) := by
  have hf : forgetfulAnswer (PermQuery.forward x₀) ([] : Cache D) =
      (PMF.uniformOfFintype D).map (fun y => (y, [(x₀, y)])) :=
    forgetfulAnswer_forward_of_none rfl
  have hi : ∀ y : D, forgetfulAnswer (PermQuery.inverse (step y)) [(x₀, y)] =
      (PMF.uniformOfFintype D).map (fun x => (x, (x, step y) :: [(x₀, y)])) :=
    fun y => forgetfulAnswer_inverse_of_none (by simp [invLookup, hstep y])
  simp only [strongForgetfulGame, strongAdaptiveInverseHitTest, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hf, PMF.bind_map, PMF.map_bind,
    Function.comp_def]
  have hinner : (fun y : D =>
      (forgetfulAnswer (PermQuery.inverse (step y)) [(x₀, y)]).bind
        fun p => PMF.map Prod.fst (PMF.pure (decide (p.1 = x₀), p.2))) =
      fun _ => (PMF.uniformOfFintype D).map (fun x => decide (x = x₀)) := by
    funext y
    rw [hi y]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hinner, PMF.bind_const]

private theorem uniform_decide_eq_succProbability {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (x₀ : D) :
    Game.succProbability ((PMF.uniformOfFintype D).map (fun x => decide (x = x₀))) =
      (Fintype.card D : ℝ≥0)⁻¹ := by
  rw [Game.succProbability_eq_iff_apply_true_eq, PMF.map_apply, tsum_eq_single x₀]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    simp [ha]

/-- Sharp `2`-query separation for `strongIdealExperiment` vs `strongForgetfulGame D`:
`strongAdaptiveInverseHitTest x₀ step` achieves exact distinguishing advantage
`(Fintype.card D : ℝ≥0)⁻¹ = 2.choose 2 / |D|`. Callers refute concrete `Within` bounds directly
via `Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_strongAdaptiveInverseHitTest {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (x₀ : D) {step : D → D} (hstep : ∀ y, step y ≠ y) (n : ℕ) :
    Game.advantage (ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest x₀ step)))
        (strongForgetfulGame D (strongAdaptiveInverseHitTest x₀ step) n) =
      (Fintype.card D : ℝ≥0)⁻¹ := by
  rw [eval_strongIdealExperiment_strongAdaptiveInverseHitTest x₀ hstep,
    strongForgetfulGame_strongAdaptiveInverseHitTest x₀ hstep n,
    Game.advantage_pure_false_left, uniform_decide_eq_succProbability]

/-- On distinct `x₀ ≠ x₁`, `birthdayDistinguisher ![x₀, x₁]` achieves exact advantage
`(Fintype.card D : ℝ≥0)⁻¹ = 2.choose 2 / |D|` between `PRP.idealExperiment` and
`PRF.idealExperiment`. -/
theorem advantage_ideal_prfIdeal_birthdayDistinguisher {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {x₀ x₁ : D} (hx : x₀ ≠ x₁) :
    Game.advantage (ProbComp.eval (idealExperiment (birthdayDistinguisher ![x₀, x₁])))
        (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![x₀, x₁]))) =
      (Fintype.card D : ℝ≥0)⁻¹ := by
  have hinj : Function.Injective ![x₀, x₁] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  have h := coe_advantage_birthdayDistinguisher (E := (id : Equiv.Perm D → Equiv.Perm D)) hinj
  change Game.advantage
      (ProbComp.eval (realExperiment (id : Equiv.Perm D → Equiv.Perm D)
        (birthdayDistinguisher ![x₀, x₁])))
      (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![x₀, x₁]))) =
    (Fintype.card D : ℝ≥0)⁻¹
  rw [← NNReal.coe_inj, h, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.sub_zero, mul_one, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, NNReal.coe_inv,
    NNReal.coe_natCast]
  have hpos : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hpos]
  ring

/-- Any injective `Q`-tuple `x : Fin Q → D` yields a birthday collision lower bound of
`min (1 / 2) ((Q * (Q - 1) : ℕ) / (4 * Fintype.card D))` between `PRP.idealExperiment` and
`PRF.idealExperiment`. Callers refute concrete `Within` bounds directly via
`Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt`. -/
theorem min_le_advantage_ideal_prfIdeal_of_injective {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {Q : ℕ} {x : Fin Q → D} (hx : Function.Injective x) :
    min (1 / 2 : ℝ≥0) (((Q * (Q - 1) : ℕ) : ℝ≥0) / ((4 * Fintype.card D : ℕ) : ℝ≥0)) ≤
      Game.advantage (ProbComp.eval (idealExperiment (birthdayDistinguisher x)))
        (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher x))) := by
  change min (1 / 2 : ℝ≥0) _ ≤
    Game.advantage
      (ProbComp.eval (realExperiment (id : Equiv.Perm D → Equiv.Perm D)
        (birthdayDistinguisher x)))
      (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher x)))
  rw [← NNReal.coe_le_coe]
  have h := min_le_advantage_birthdayDistinguisher (E := (id : Equiv.Perm D → Equiv.Perm D)) hx
  have hfrac : ((((Q * (Q - 1) : ℕ) : ℝ≥0) / ((4 * Fintype.card D : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) =
      (Q : ℝ) * ((Q : ℝ) - 1) / (4 * (Fintype.card D : ℝ)) := by
    simp only [NNReal.coe_div, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    cases Q with
    | zero => simp
    | succ q =>
      rw [Nat.add_sub_cancel]
      push_cast
      ring
  have hmin : min (1 / 2 : ℝ) ((Q : ℝ) * ((Q : ℝ) - 1) / (4 * (Fintype.card D : ℝ))) ≤
      min ((Q : ℝ) * ((Q : ℝ) - 1) / (4 * (Fintype.card D : ℝ))) 0.63 := by
    rw [min_comm (1 / 2 : ℝ)]
    exact min_le_min le_rfl (by norm_num)
  rw [NNReal.coe_min, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, hfrac]
  exact le_trans hmin h

/-- Computable `2`-query bidirectional round-trip distinguisher: query `y ← forward x₀`, then
`x ← inverse y`, and output `decide (x = x₀)`. -/
@[expose] def strongRoundtripTest {D : Type} [DecidableEq D] (x₀ : D) : StrongAdversary D := (do
  let y ← ProbOracleComp.query (spec := PermOracleSpec D) (PermQuery.forward x₀)
  let x ← ProbOracleComp.query (spec := PermOracleSpec D) (PermQuery.inverse y)
  pure (decide (x = x₀)) : ProbOracleComp (PermOracleSpec D) Bool)

/-- `strongRoundtripTest x₀` makes at most `2` bidirectional queries. -/
theorem isQueryBounded_strongRoundtripTest {D : Type} [DecidableEq D] (x₀ : D) :
    (strongRoundtripTest x₀).IsQueryBounded 2 := by
  change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
  exact (ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
    (ProbOracleComp.isCostBounded_query _ _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Under `strongIdealExperiment`, `strongRoundtripTest x₀` always returns `true`. -/
theorem eval_strongIdealExperiment_strongRoundtripTest {D : Type} [Fintype D] [DecidableEq D]
    (x₀ : D) :
    ProbComp.eval (strongIdealExperiment (strongRoundtripTest x₀)) = PMF.pure true := by
  have hπ : ∀ π : Equiv.Perm D,
      ProbComp.eval ((strongRoundtripTest x₀).run fun q => pure (evalPerm π q)) =
        PMF.pure true := by
    intro π
    simp [strongRoundtripTest, evalPerm]
  simp only [strongIdealExperiment, ProbComp.eval_bind, hπ, PMF.bind_const]

/-- Under `strongForwardPRFGame D`, `strongRoundtripTest x₀` outputs `true` with probability
`(Fintype.card D : ℝ≥0)⁻¹`. -/
theorem strongForwardPRFGame_strongRoundtripTest {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (x₀ : D) (n : ℕ) :
    strongForwardPRFGame D (strongRoundtripTest x₀) n =
      (PMF.uniformOfFintype D).map (fun x => decide (x = x₀)) := by
  simp only [strongForwardPRFGame, strongRoundtripTest, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, pure_bind]
  dsimp only [PermOracleSpec]
  rw [PMF.bind_const, ← PMF.bind_pure_comp]
  rfl

/-- Bidirectional separation against forward-only PRF security: `strongRoundtripTest x₀` achieves
exact advantage `1 - (Fintype.card D : ℝ≥0)⁻¹` between `strongIdealExperiment` and
`strongForwardPRFGame D`, whereas on forward-only adversaries `strongForwardPRFGame_ofForward`
and `ideal_prfIdeal_indistinguishableWithin` yield a `q.choose 2 / |D|` switching bound. Callers
refute concrete `Within` bounds via `Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_strongRoundtripTest {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (x₀ : D) (n : ℕ) :
    Game.advantage (ProbComp.eval (strongIdealExperiment (strongRoundtripTest x₀)))
        (strongForwardPRFGame D (strongRoundtripTest x₀) n) =
      1 - (Fintype.card D : ℝ≥0)⁻¹ := by
  rw [eval_strongIdealExperiment_strongRoundtripTest, strongForwardPRFGame_strongRoundtripTest,
    Game.advantage_pure_true_left, Game.failProbability_eq, uniform_decide_eq_succProbability]

end Separations

end Cslib.Crypto.PRP
