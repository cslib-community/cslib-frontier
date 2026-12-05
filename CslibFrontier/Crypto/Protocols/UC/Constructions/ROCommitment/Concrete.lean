/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Choose
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Concrete Query- and Time-Bounded UC Security for Random-Oracle Commitment

Provides explicit concrete `Game.IndistinguishableWithin` security bounds (over query- and
coin-bounded `OracleComp.IsQueryBounded`, as well as joint `(t, q)` `ComputesOracleInTimeOn`
runtime + query predicates) and adversary-absorption overhead formulas for
`roCommitProtocol saltBits outBits` realizing `fcom` in the local programmable random-oracle
hybrid model (`#11047`, `#8377`, `#6043`, `#4088`), built additively on
`CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment` and
`CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize` with zero modifications to
existing UC modules:

* `roCommitDummyConcreteError saltBits outBits κ q`: explicit `ℝ≥0` concrete dummy-adversary
  error `max (((q - 1 : ℕ) : ℝ≥0) / 2 ^ saltBits κ) ((q.choose 2 : ℕ) / 2 ^ outBits κ)`.
* `roCommitDummy_advantage_le_of_queryBounded` &
  `roCommit_dummy_indistinguishableWithin_queries`: pointwise and `OracleComp.IsQueryBounded`
  dummy-adversary bounds for `roCommitSim saltBits outBits`.
* `roCommit_advantage_le_of_queryBounded` & `roCommit_indistinguishableWithin_queries`:
  general-adversary concrete bounds for `compSim (roCommitSim saltBits outBits) A` with explicit
  absorbed query budget `qA + 1 + qZ * (qA + 2)`.
* `roCommit_dummy_indistinguishableWithin_timeAndQueries`,
  `roCommit_indistinguishableWithin_timeAndQueries`, and `roCommit_sampled_advantage_le`:
  `(t, q)` concrete and auxiliary-sampler specializations.
* `realizesWithin_roCommit_of_concrete` & `realizes_roCommit_of_concrete`: compatibility bridges
  back to `RealizesWithin` and `Realizes` (`realizes_roCommit`), complementing uniform strict-PPT
  `roCommit_emulatesOn_admissible`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.roCommitDummyConcreteError`: concrete `(κ, q)` distinguishing error
  of `roCommitProtocol saltBits outBits` against `roCommitSim saltBits outBits`.

## Main results

* `Cslib.Crypto.Protocols.UC.roCommitDummyConcreteError_eq`: equality with `roCommitDummyError`
  at constant `Polynomial.C q` (and at `pZ.eval κ`).
* `Cslib.Crypto.Protocols.UC.roCommitDummyConcreteError_mono`,
  `Cslib.Crypto.Protocols.UC.negligible_roCommitDummyConcreteError`: monotonicity in `q` and
  negligibility along polynomially bounded query schedules.
* `Cslib.Crypto.Protocols.UC.roCommitDummy_advantage_le_of_queryBounded`,
  `Cslib.Crypto.Protocols.UC.roCommit_dummy_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.UC.roCommit_dummy_indistinguishableWithin_timeAndQueries`: dummy
  concrete UC security bounds.
* `Cslib.Crypto.Protocols.UC.roCommit_advantage_le_of_queryBounded`,
  `Cslib.Crypto.Protocols.UC.roCommit_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.UC.roCommit_indistinguishableWithin_timeAndQueries`,
  `Cslib.Crypto.Protocols.UC.roCommit_sampled_advantage_le`: black-box simulator concrete UC
  security bounds with explicit absorbed query count.
* `Cslib.Crypto.Protocols.UC.realizesWithin_roCommit_of_concrete`,
  `Cslib.Crypto.Protocols.UC.realizes_roCommit_of_concrete`: call-bounded UC bridges.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework and black-box
  simulation overhead.
* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: ideal
  commitment functionality `fcom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete `(κ, q)` error surface and properties -/

/-- Concrete `(κ, q)` distinguishing error for `roCommitProtocol saltBits outBits` with
dummy adversary and simulator `roCommitSim saltBits outBits`:
`max (((q - 1 : ℕ) : ℝ≥0) / 2 ^ saltBits κ) ((q.choose 2 : ℝ≥0) / 2 ^ outBits κ)`. -/
@[expose] noncomputable def roCommitDummyConcreteError (saltBits outBits : ℕ → ℕ)
    (κ q : ℕ) : ℝ≥0 :=
  max (((q - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ)
      (((q.choose 2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ)

/-- `roCommitDummyError saltBits outBits pZ κ` coincides with
`roCommitDummyConcreteError saltBits outBits κ (pZ.eval κ)`. -/
theorem roCommitDummyConcreteError_eq (saltBits outBits : ℕ → ℕ) (pZ : Polynomial ℕ) (κ : ℕ) :
    roCommitDummyError saltBits outBits pZ κ =
      roCommitDummyConcreteError saltBits outBits κ (pZ.eval κ) :=
  rfl

/-- `roCommitDummyConcreteError` is monotone in the query bound `q`. -/
theorem roCommitDummyConcreteError_mono (saltBits outBits : ℕ → ℕ) (κ : ℕ) {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) :
    roCommitDummyConcreteError saltBits outBits κ q₁ ≤
      roCommitDummyConcreteError saltBits outBits κ q₂ := by
  refine max_le_max ?_ ?_
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hq 1)) (by positivity)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hq)) (by positivity)

/-- Along any polynomially bounded query schedule `Q`, `roCommitDummyConcreteError` is negligible
whenever `saltBits κ ≥ κ` and `outBits κ ≥ κ` eventually. -/
theorem negligible_roCommitDummyConcreteError {saltBits outBits : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {Q : ℕ → ℕ} (hQ : PolynomiallyBounded Q) :
    Negligible (fun κ => roCommitDummyConcreteError saltBits outBits κ (Q κ)) := by
  have h1 : Negligible (fun κ => ((Q κ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ) :=
    Negligible.polynomiallyBounded_div (hQ.tsub fun _ => 1)
      (by simpa only [one_div] using negligible_inv_two_pow_of_eventually_le hSalt)
  have h2 : Negligible (fun κ => ((Q κ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ) :=
    Negligible.polynomiallyBounded_div hQ.choose_two
      (by simpa only [one_div] using negligible_inv_two_pow_of_eventually_le hOut)
  exact negligible_of_le (h1.add h2) fun κ => max_le (le_add_right le_rfl) (le_add_left le_rfl)

/-! ### Dummy-adversary concrete UC bounds -/

/-- Pointwise concrete dummy-adversary distinguishing bound for `roCommitProtocol` at `(κ, z)`
whenever `OracleComp.IsQueryBounded (Z κ z) q`, requiring no uniform polynomial schedule across
other inputs. -/
theorem roCommitDummy_advantage_le_of_queryBounded (saltBits outBits : ℕ → ℕ)
    (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR}
    {κ : ℕ} {z : List Bool} {q : ℕ} (hZ : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) C Z κ z ≤
      roCommitDummyConcreteError saltBits outBits κ q := by
  let Z' : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR :=
    fun _ _ => Z κ z
  have hZ' : Z'.PolyBounded (Polynomial.C q) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have hadv := advantage_roCommitSim_le saltBits outBits C (Z := Z') hZ' κ z
  rw [roCommitDummyConcreteError_eq, Polynomial.eval_C] at hadv
  exact hadv

/-- Concrete `OracleComp.IsQueryBounded` UC security of `roCommitProtocol` with `dummyAdversary`
across every static corruption set `C ⊆ Fin 2`. -/
theorem roCommit_dummy_indistinguishableWithin_queries (saltBits outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR)
        κ => (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun Z κ => (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q)
      (roCommitDummyConcreteError saltBits outBits) :=
  fun _ _ _ hq => roCommitDummy_advantage_le_of_queryBounded saltBits outBits C hq

/-- Concrete `(t, q)` `ComputesOracleInTimeOn` + `OracleComp.IsQueryBounded` UC security of
`roCommitProtocol` with `dummyAdversary` across every static corruption set `C ⊆ Fin 2`. -/
theorem roCommit_dummy_indistinguishableWithin_timeAndQueries (saltBits outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR)
        κ => (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun Z κ => (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) Z =>
        (∃ T : EnvParam → ℕ, ComputesOracleInTimeOn encEnvParam encBool T
          (fun e => ProbOracleComp.lowerWith
            (WordInterface.exec fcomPartyPort roCommitRealNetPort)
            e.replyBound (Z e.secParam e.aux)) ∧ T ⟨κ, r.1, []⟩ ≤ r.1) ∧
        OracleComp.IsQueryBounded (Z κ []) r.2)
      (fun κ r => roCommitDummyConcreteError saltBits outBits κ r.2) :=
  fun _ _ _ ⟨_, hq⟩ => roCommitDummy_advantage_le_of_queryBounded saltBits outBits C hq

/-! ### General-adversary concrete bounds with explicit absorption overhead -/

/-- Pointwise concrete distinguishing bound for an arbitrary adversary `A` satisfying
`(A κ C).IsBounded qA` and environment `Z` satisfying `OracleComp.IsQueryBounded (Z κ z) qZ`:
absorbing `A` into `Z` produces at most `qA + 1 + qZ * (qA + 2)` queries to the dummy interface. -/
theorem roCommit_advantage_le_of_queryBounded (saltBits outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    {κ : ℕ} {z : List Bool} {qA qZ : ℕ}
    (hA : (A κ C).IsBounded qA) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      A (compSim (roCommitSim saltBits outBits) A) C Z κ z ≤
      roCommitDummyConcreteError saltBits outBits κ (qA + 1 + qZ * (qA + 2)) := by
  let A' : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR := fun _ _ => A κ C
  let Z' : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR := fun _ _ => Z κ z
  have hA' : A'.PolyBounded (Polynomial.C qA) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hA
  have hZ' : Z'.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have hAbs := absorbAdversary_polyBounded C hA' hZ' κ z
  rw [eval_absorbPoly, Polynomial.eval_C, Polynomial.eval_C] at hAbs
  have hAdv := roCommitDummy_advantage_le_of_queryBounded saltBits outBits C
    (Z := absorbAdversary C A' Z') hAbs
  have hEq : advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      A (compSim (roCommitSim saltBits outBits) A) C Z κ z =
      advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
        (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) C (absorbAdversary C A' Z') κ z := by
    rw [advantage_compSim]
    rfl
  exact hEq ▸ hAdv

/-- Concrete `OracleComp.IsQueryBounded` UC security for any adversary `A` with per-activation
bound `qA κ`. -/
theorem roCommit_indistinguishableWithin_queries (saltBits outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (C : Finset (Fin 2)) (qA : ℕ → ℕ) (hA : ∀ κ, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) κ =>
        (exec (roCommitProtocol saltBits outBits) A C Z κ []).eval)
      (fun Z κ =>
        (exec fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q)
      (fun κ qZ => roCommitDummyConcreteError saltBits outBits κ (qA κ + 1 + qZ * (qA κ + 2))) :=
  fun κ _ _ hZ => roCommit_advantage_le_of_queryBounded saltBits outBits A C _ (hA κ) hZ

/-- Concrete `(t, q)` `ComputesOracleInTimeOn` + `OracleComp.IsQueryBounded` UC security for any
adversary `A` with per-activation bound `qA κ`. -/
theorem roCommit_indistinguishableWithin_timeAndQueries (saltBits outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (C : Finset (Fin 2)) (qA : ℕ → ℕ) (hA : ∀ κ, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) κ =>
        (exec (roCommitProtocol saltBits outBits) A C Z κ []).eval)
      (fun Z κ =>
        (exec fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) Z =>
        (∃ T : EnvParam → ℕ, ComputesOracleInTimeOn encEnvParam encBool T
          (fun e => ProbOracleComp.lowerWith (WordInterface.exec fcomPartyPort control)
            e.replyBound (Z e.secParam e.aux)) ∧ T ⟨κ, r.1, []⟩ ≤ r.1) ∧
        OracleComp.IsQueryBounded (Z κ []) r.2)
      (fun κ r =>
        roCommitDummyConcreteError saltBits outBits κ (qA κ + 1 + r.2 * (qA κ + 2))) :=
  fun κ _ _ ⟨_, hZ⟩ => roCommit_advantage_le_of_queryBounded saltBits outBits A C _ (hA κ) hZ

/-- Auxiliary-sampled concrete UC distinguishing bound for `roCommitProtocol` with arbitrary
sampler `draw : Computational.Sampler`, whenever every auxiliary input in `(draw κ).eval.support`
makes at most `qZ` environment queries. -/
theorem roCommit_sampled_advantage_le (saltBits outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (draw : Computational.Sampler) {κ qA qZ : ℕ}
    (hA : (A κ C).IsBounded qA)
    (hZ : ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (Z κ z) qZ) :
    Game.advantage
      (Computational.sampled (exec (roCommitProtocol saltBits outBits) A C Z) draw κ)
      (Computational.sampled
        (exec fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z) draw κ) ≤
      roCommitDummyConcreteError saltBits outBits κ (qA + 1 + qZ * (qA + 2)) :=
  Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    roCommit_advantage_le_of_queryBounded saltBits outBits A C Z hA (hZ z hz)

/-! ### Compatibility bridges to `RealizesWithin` and `Realizes` -/

/-- Recover `RealizesWithin (roCommitProtocol saltBits outBits) fcom` cleanly via
`realizesWithin_roCommit`. -/
theorem realizesWithin_roCommit_of_concrete (saltBits outBits : ℕ → ℕ) :
    RealizesWithin (roCommitProtocol saltBits outBits) fcom (compSimPoly 3)
      (fun pA pZ κ => roCommitDummyConcreteError saltBits outBits κ ((absorbPoly pZ pA).eval κ)) :=
  realizesWithin_roCommit saltBits outBits

/-- Recover asymptotic `Realizes (roCommitProtocol saltBits outBits) fcom` cleanly through
`negligible_roCommitDummyConcreteError` whenever `saltBits κ ≥ κ` and `outBits κ ≥ κ`
eventually. -/
theorem realizes_roCommit_of_concrete {saltBits outBits : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ) :
    Realizes (roCommitProtocol saltBits outBits) fcom :=
  (realizesWithin_roCommit_of_concrete saltBits outBits).emulates fun pA pZ =>
    negligible_roCommitDummyConcreteError hSalt hOut
      (PolynomiallyBounded.polynomial_eval (absorbPoly pZ pA))

end Cslib.Crypto.Protocols.UC
