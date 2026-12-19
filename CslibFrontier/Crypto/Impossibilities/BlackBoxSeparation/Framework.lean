/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Linarith

/-!
# Black-Box Reduction Taxonomy and Adaptive Heavy-Query Learner Template

This module provides the reusable core of the black-box separation engine:

* **Part A — Reingold–Trevisan–Vadhan (`[ReingoldTrevisanVadhan2004]`) taxonomy of reductions**:
  oracle-relativized cryptographic primitives (`OraclePrimitive`, `AsymptoticOraclePrimitive`),
  fully black-box (`FullyBlackBoxReduction`, `AsymptoticFullyBlackBoxReduction`), semi-black-box
  (`SemiBlackBoxReduction`, `AsymptoticSemiBlackBoxReduction`), and relativizing reductions
  (`RelativizingReduction`, `AsymptoticRelativizingReduction`), the inclusion hierarchy
  `FBB → SBB → REL`, and the master oracle-separation refutation theorems for both fixed oracles
  and oracle distributions (`OraclePrimitive.avg`).
* **Part B — Generic Adaptive Heavy-Query Learner Template (`HeavyQuerySpec`)**:
  an abstract multi-round adaptive oracle-query learner (`HeavyQuerySpec.adaptiveQueryLearner`)
  over an arbitrary finite joint law `law : PMF Ω` with a bounded honest query set
  (`|targetQueries ω| ≤ totalBudget`), together with the potential-function expected-query bound
  `E[|queries|] ≤ totalBudget / δ`, Markov tail and truncation-loss bounds, and the round-halting
  no-heavy-query invariant. `HeavyQuerySpec` is deliberately decoupled from
  `CslibFrontier/Crypto/Computational/KeyExchange/RandomOracle/` so that it remains reusable across
  black-box separations without modifying the existing key-exchange development, while reusing
  `Cslib.RandomOracle.Cache` via `QueryCache`.

## Main definitions

* `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive.oneSided`,
  `Cslib.Crypto.BlackBoxSeparation.OraclePrimitive.avg`: concrete oracle-relativized primitives and
  their oracle-distribution average.
* `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.SemiBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.RelativizingReduction`: concrete RTV reduction hierarchy.
* `Cslib.Crypto.BlackBoxSeparation.AsymptoticOraclePrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticSemiBlackBoxReduction`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticRelativizingReduction`: asymptotic (`Negligible`) RTV
  reduction hierarchy.
* `Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec`,
  `Cslib.Crypto.BlackBoxSeparation.QueryCache`,
  `Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner`: reusable adaptive
  heavy-query learner template.

## Main results

* `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction.id`,
  `Cslib.Crypto.BlackBoxSeparation.FullyBlackBoxReduction.toSemiBlackBox`,
  `Cslib.Crypto.BlackBoxSeparation.SemiBlackBoxReduction.toRelativizing`,
  `Cslib.Crypto.BlackBoxSeparation.nonempty_semiBlackBox_of_fullyBlackBox`,
  `Cslib.Crypto.BlackBoxSeparation.nonempty_relativizing_of_semiBlackBox`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticFullyBlackBoxReduction.toSemiBlackBox`,
  `Cslib.Crypto.BlackBoxSeparation.AsymptoticSemiBlackBoxReduction.toRelativizing`: concrete and
  asymptotic RTV hierarchy inclusions.
* `Cslib.Crypto.BlackBoxSeparation.not_relativizingReduction_of_separating_oracle`,
  `Cslib.Crypto.BlackBoxSeparation.not_fullyBlackBoxReduction_of_separating_distribution`,
  `Cslib.Crypto.BlackBoxSeparation.not_asymptoticRelativizingReduction_of_separating_oracle`,
  `Cslib.Crypto.BlackBoxSeparation.not_asymptoticFullyBlackBoxReduction_of_separating_distribution`:
  master oracle-separation refutation theorems.
* `Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner_expected_queries_le`,
  `Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner_markov_tail`,
  `Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner_truncation_loss_le`,
  `Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner_no_heavy_after_phase`:
  expected-query bound, Markov tail/truncation bounds, and round-halting no-heavy-query invariant.

## References

Citations use bibliographic metadata only (`references.bib`); paywalled proceedings texts were not
locally inspected and no paper-internal numbering is claimed:

* [O. Reingold, L. Trevisan, S. Vadhan, *Notions of Reducibility between Cryptographic
  Primitives*][ReingoldTrevisanVadhan2004], TCC 2004, LNCS 2951, 1–20.
* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.BlackBoxSeparation

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Part A: Reingold–Trevisan–Vadhan Black-Box Reduction Taxonomy -/

/-- A concrete oracle-relativized cryptographic primitive over a universe `World` of oracles (or
oracle environments). An implementation `f : Impl` is syntactically/functionally valid relative to
`w : World` when `Valid w f` holds, and security against adversaries of resource budget `b : Budget`
is measured by `Game.advantage (game1 w f A) (game2 w f A) : ℝ≥0`. -/
structure OraclePrimitive (World : Type*) where
  /-- Type of candidate implementations (oracle-aided constructions). -/
  Impl : Type*
  /-- Type of adversaries attacking implementations of this primitive. -/
  Adv : Type*
  /-- Resource or query budget index for adversaries. -/
  Budget : Type*
  /-- Functional validity / correctness of implementation `f` relative to oracle world `w`. -/
  Valid : World → Impl → Prop
  /-- Resource admissibility of adversary `A` at budget `b`. -/
  Admissible : Budget → Adv → Prop
  /-- Left security experiment for implementation `f` and adversary `A` relative to `w`. -/
  game1 : World → Impl → Adv → Game
  /-- Right security experiment (`PMF.pure false` for one-sided games). -/
  game2 : World → Impl → Adv → Game

namespace OraclePrimitive

/-- Distinguishing advantage of adversary `A` against implementation `f` in oracle world `w`. -/
@[expose] noncomputable def advantage {World : Type*} (P : OraclePrimitive World)
    (w : World) (f : P.Impl) (A : P.Adv) : ℝ≥0 :=
  Game.advantage (P.game1 w f A) (P.game2 w f A)

/-- Construct a one-sided search, inversion, collision, or key-recovery oracle primitive whose right
experiment is certain failure `PMF.pure false`. -/
@[expose] noncomputable def oneSided {World : Type*} (Impl Adv Budget : Type*)
    (Valid : World → Impl → Prop) (Admissible : Budget → Adv → Prop)
    (game : World → Impl → Adv → Game) : OraclePrimitive World where
  Impl := Impl
  Adv := Adv
  Budget := Budget
  Valid := Valid
  Admissible := Admissible
  game1 := game
  game2 := fun _ _ _ => PMF.pure false

/-- For a one-sided oracle primitive, `advantage` equals `Game.succProbability`. -/
@[simp, scoped grind =]
theorem oneSided_advantage {World : Type*} {Impl Adv Budget : Type*}
    {Valid : World → Impl → Prop} {Admissible : Budget → Adv → Prop}
    {game : World → Impl → Adv → Game} (w : World) (f : Impl) (A : Adv) :
    (oneSided Impl Adv Budget Valid Admissible game).advantage w f A =
      Game.succProbability (game w f A) := by
  simp [oneSided, advantage]

/-- Implementation `f` of `P` is `(b, ε)`-secure in oracle world `w` when every `b`-admissible
adversary achieves advantage at most `ε`. -/
@[expose] def SecureAt {World : Type*} (P : OraclePrimitive World)
    (w : World) (f : P.Impl) (b : P.Budget) (ε : ℝ≥0) : Prop :=
  ∀ A, P.Admissible b A → P.advantage w f A ≤ ε

/-- Implementation `f` of `P` is `(b, δ)`-broken in oracle world `w` when some `b`-admissible
adversary achieves advantage at least `δ`. -/
@[expose] def BrokenAt {World : Type*} (P : OraclePrimitive World)
    (w : World) (f : P.Impl) (b : P.Budget) (δ : ℝ≥0) : Prop :=
  ∃ A, P.Admissible b A ∧ δ ≤ P.advantage w f A

/-- Enlarging the error bound preserves `SecureAt`. -/
theorem SecureAt.mono {World : Type*} {P : OraclePrimitive World}
    {w : World} {f : P.Impl} {b : P.Budget} {ε₁ ε₂ : ℝ≥0}
    (h : P.SecureAt w f b ε₁) (hle : ε₁ ≤ ε₂) : P.SecureAt w f b ε₂ :=
  fun A hA => (h A hA).trans hle

/-- A `(b, δ)`-break with `ε < δ` refutes `(b, ε)`-security. -/
theorem not_secureAt_of_brokenAt {World : Type*} {P : OraclePrimitive World}
    {w : World} {f : P.Impl} {b : P.Budget} {ε δ : ℝ≥0}
    (hbreak : P.BrokenAt w f b δ) (hlt : ε < δ) : ¬ P.SecureAt w f b ε := by
  rintro hsec
  obtain ⟨A, hA, hδ⟩ := hbreak
  exact not_le_of_gt hlt (hδ.trans (hsec A hA))

/-- Average an oracle primitive over distributions `μ : PMF Oracle`: validity holds across
`μ.support` and experiments sample `O ← μ` before running `game1` / `game2`. -/
noncomputable abbrev avg {Oracle : Type*} (P : OraclePrimitive Oracle) :
    OraclePrimitive (PMF Oracle) where
  Impl := P.Impl
  Adv := P.Adv
  Budget := P.Budget
  Valid μ f := ∀ O ∈ μ.support, P.Valid O f
  Admissible := P.Admissible
  game1 μ f A := μ.bind fun O => P.game1 O f A
  game2 μ f A := μ.bind fun O => P.game2 O f A

/-- Averaging a one-sided primitive keeps `game2 = PMF.pure false`, so its advantage is the averaged
success probability. -/
@[simp, scoped grind =]
theorem avg_oneSided_advantage {Oracle : Type*} {Impl Adv Budget : Type*}
    {Valid : Oracle → Impl → Prop} {Admissible : Budget → Adv → Prop}
    {game : Oracle → Impl → Adv → Game} (μ : PMF Oracle) (f : Impl) (A : Adv) :
    (oneSided Impl Adv Budget Valid Admissible game).avg.advantage μ f A =
      Game.succProbability (μ.bind fun O => game O f A) := by
  simp [oneSided, advantage, PMF.bind_const]

end OraclePrimitive

/-- A concrete **fully black-box (FBB) reduction** constructing primitive `Q` from primitive `P`
([ReingoldTrevisanVadhan2004]): a single oracle construction `construct : P.Impl → Q.Impl` and a
single black-box security reduction `reduce : P.Impl → Q.Adv → P.Adv` transferring advantage through
`loss` and resource budgets through `mapBudget` uniformly over all oracle worlds `w : World`. -/
structure FullyBlackBoxReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) where
  /-- Uniform oracle construction turning any valid `P`-implementation into a `Q`-implementation. -/
  construct : P.Impl → Q.Impl
  /-- Uniform black-box reduction turning any `Q`-adversary into a `P`-adversary. -/
  reduce : P.Impl → Q.Adv → P.Adv
  /-- Construction preserves validity relative to every oracle world. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Reduction maps `b`-admissible `Q`-adversaries to `mapBudget b`-admissible `P`-adversaries. -/
  admissible : ∀ f b A, Q.Admissible b A → P.Admissible (mapBudget b) (reduce f A)
  /-- The advantage-loss curve is monotone in the source advantage. -/
  loss_mono : ∀ b, Monotone (loss b)
  /-- Concrete security reduction bound holding uniformly across all oracle worlds `w`. -/
  advantage_le : ∀ w f b A, P.Valid w f → Q.Admissible b A →
    Q.advantage w (construct f) A ≤ loss b (P.advantage w f (reduce f A))

/-- A concrete **semi-black-box (SBB) reduction** constructing `Q` from `P`
([ReingoldTrevisanVadhan2004]): a uniform black-box construction `construct : P.Impl → Q.Impl` whose
security transfer may depend non-black-box on the oracle world `w` and the breaking adversary. -/
structure SemiBlackBoxReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) where
  /-- Uniform oracle construction turning any valid `P`-implementation into a `Q`-implementation. -/
  construct : P.Impl → Q.Impl
  /-- Construction preserves validity relative to every oracle world. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Security of `f` relative to `w` implies security of `construct f` relative to `w`. -/
  security : ∀ w f b ε, P.Valid w f →
    P.SecureAt w f (mapBudget b) ε → Q.SecureAt w (construct f) b (loss b ε)

/-- A concrete **relativizing (REL) reduction** from `P` to `Q` ([ReingoldTrevisanVadhan2004]): in
every oracle world `w`, the existence of a valid secure implementation of `P` implies the existence
of a valid secure implementation of `Q` (both construction and security proof may depend on `w`). -/
structure RelativizingReduction {World : Type*} (P Q : OraclePrimitive World)
    (mapBudget : Q.Budget → P.Budget) (loss : Q.Budget → ℝ≥0 → ℝ≥0) : Prop where
  /-- Relative to every oracle world `w`, a secure `P` yields a secure `Q`. -/
  exists_secure : ∀ w b ε,
    (∃ f, P.Valid w f ∧ P.SecureAt w f (mapBudget b) ε) →
      ∃ g, Q.Valid w g ∧ Q.SecureAt w g b (loss b ε)

/-- The identity fully black-box reduction from any primitive `P` to itself. -/
@[expose] def FullyBlackBoxReduction.id {World : Type*} (P : OraclePrimitive World) :
    FullyBlackBoxReduction P P _root_.id (fun _ x => x) where
  construct := _root_.id
  reduce _ := _root_.id
  valid _ _ hf := hf
  admissible _ _ _ hA := hA
  loss_mono _ _ _ hle := hle
  advantage_le _ _ _ _ _ _ := le_rfl

/-- Every fully black-box reduction induces a semi-black-box reduction. -/
@[expose] def FullyBlackBoxReduction.toSemiBlackBox {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (R : FullyBlackBoxReduction P Q mapBudget loss) :
    SemiBlackBoxReduction P Q mapBudget loss where
  construct := R.construct
  valid := R.valid
  security w f b _ hf hsec A hA :=
    (R.advantage_le w f b A hf hA).trans
      (R.loss_mono b (hsec (R.reduce f A) (R.admissible f b A hA)))

/-- Every semi-black-box reduction induces a relativizing reduction. -/
theorem SemiBlackBoxReduction.toRelativizing {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (R : SemiBlackBoxReduction P Q mapBudget loss) :
    RelativizingReduction P Q mapBudget loss :=
  ⟨fun w b ε ⟨f, hf, hsec⟩ => ⟨R.construct f, R.valid w f hf, R.security w f b ε hf hsec⟩⟩

/-- Every fully black-box reduction induces a relativizing reduction. -/
theorem FullyBlackBoxReduction.toRelativizing {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (R : FullyBlackBoxReduction P Q mapBudget loss) :
    RelativizingReduction P Q mapBudget loss :=
  R.toSemiBlackBox.toRelativizing

/-- Proposition-level RTV hierarchy inclusion: existence of a fully black-box reduction implies
existence of a semi-black-box reduction. -/
theorem nonempty_semiBlackBox_of_fullyBlackBox {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (h : Nonempty (FullyBlackBoxReduction P Q mapBudget loss)) :
    Nonempty (SemiBlackBoxReduction P Q mapBudget loss) :=
  h.map FullyBlackBoxReduction.toSemiBlackBox

/-- Proposition-level RTV hierarchy inclusion: existence of a semi-black-box reduction implies a
relativizing reduction. -/
theorem nonempty_relativizing_of_semiBlackBox {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (h : Nonempty (SemiBlackBoxReduction P Q mapBudget loss)) :
    RelativizingReduction P Q mapBudget loss :=
  h.elim SemiBlackBoxReduction.toRelativizing

/-- Contrapositive characterization of the semi-black-box security clause: any `b`-admissible
adversary beating `loss b ε` against `construct f` yields a `mapBudget b`-admissible adversary
beating `ε` against `f`. -/
theorem semiBlackBox_security_iff_exists_breaker {World : Type*} {P Q : OraclePrimitive World}
    {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (w : World) (f : P.Impl) (g : Q.Impl) (b : Q.Budget) (ε : ℝ≥0) :
    (P.SecureAt w f (mapBudget b) ε → Q.SecureAt w g b (loss b ε)) ↔
      ((∃ A, Q.Admissible b A ∧ loss b ε < Q.advantage w g A) →
        ∃ B, P.Admissible (mapBudget b) B ∧ ε < P.advantage w f B) := by
  simp only [OraclePrimitive.SecureAt]
  constructor
  · intro h ⟨A, hA, hlt⟩
    by_contra hnone
    push Not at hnone
    exact not_le_of_gt hlt (h hnone A hA)
  · intro h hsec A hA
    by_contra hgt
    push Not at hgt
    obtain ⟨B, hB, hlt⟩ := h ⟨A, hA, hgt⟩
    exact not_le_of_gt hlt (hsec B hB)

/-- **Master Oracle Separation Refutation Theorem (Relativizing)**: if relative to a separating
oracle world `w`, there exists a valid `(mapBudget b, ε)`-secure implementation of `P` while every
valid implementation `g` of `Q` is `(b, δ)`-broken with `loss b ε < δ`, then no relativizing
reduction from `P` to `Q` with profile `(mapBudget, loss)` exists. -/
theorem not_relativizingReduction_of_separating_oracle {World : Type*}
    {P Q : OraclePrimitive World} {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (w : World) (b : Q.Budget) (ε δ : ℝ≥0) (f : P.Impl)
    (hf : P.Valid w f) (hsec : P.SecureAt w f (mapBudget b) ε)
    (hbreak : ∀ g, Q.Valid w g → Q.BrokenAt w g b δ) (hlt : loss b ε < δ) :
    ¬ RelativizingReduction P Q mapBudget loss := by
  intro R
  obtain ⟨g, hg, hgsec⟩ := R.exists_secure w b ε ⟨f, hf, hsec⟩
  exact OraclePrimitive.not_secureAt_of_brokenAt (hbreak g hg) hlt hgsec

/-- **Master Oracle Separation Refutation Theorem (Semi-Black-Box)**: a separating oracle world `w`
refutes every semi-black-box reduction with profile `(mapBudget, loss)`. -/
theorem not_semiBlackBoxReduction_of_separating_oracle {World : Type*}
    {P Q : OraclePrimitive World} {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (w : World) (b : Q.Budget) (ε δ : ℝ≥0) (f : P.Impl)
    (hf : P.Valid w f) (hsec : P.SecureAt w f (mapBudget b) ε)
    (hbreak : ∀ g, Q.Valid w g → Q.BrokenAt w g b δ) (hlt : loss b ε < δ) :
    ¬ Nonempty (SemiBlackBoxReduction P Q mapBudget loss) :=
  fun ⟨R⟩ => not_relativizingReduction_of_separating_oracle w b ε δ f hf hsec hbreak hlt
    R.toRelativizing

/-- **Master Oracle Separation Refutation Theorem (Fully Black-Box)**: a separating oracle world `w`
refutes every fully black-box reduction with profile `(mapBudget, loss)`. -/
theorem not_fullyBlackBoxReduction_of_separating_oracle {World : Type*}
    {P Q : OraclePrimitive World} {mapBudget : Q.Budget → P.Budget} {loss : Q.Budget → ℝ≥0 → ℝ≥0}
    (w : World) (b : Q.Budget) (ε δ : ℝ≥0) (f : P.Impl)
    (hf : P.Valid w f) (hsec : P.SecureAt w f (mapBudget b) ε)
    (hbreak : ∀ g, Q.Valid w g → Q.BrokenAt w g b δ) (hlt : loss b ε < δ) :
    ¬ Nonempty (FullyBlackBoxReduction P Q mapBudget loss) :=
  fun ⟨R⟩ => not_relativizingReduction_of_separating_oracle w b ε δ f hf hsec hbreak hlt
    R.toRelativizing

/-- Averaging a pointwise affine success-probability bound over an arbitrary distribution `μ`. -/
private theorem succProbability_bind_le_mul_add {Oracle : Type*} (μ : PMF Oracle)
    (g h : Oracle → Game) (c err : ℝ≥0)
    (hle : ∀ O ∈ μ.support, Game.succProbability (g O) ≤ c * Game.succProbability (h O) + err) :
    Game.succProbability (μ.bind g) ≤ c * Game.succProbability (μ.bind h) + err := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal, PMF.bind_apply, PMF.bind_apply]
  have hpt : ∀ O ∈ μ.support, g O true ≤ (c : ℝ≥0∞) * h O true + (err : ℝ≥0∞) := fun O hO => by
    have := ENNReal.coe_le_coe.mpr (hle O hO)
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, Game.coe_succProbability_ennreal] using this
  calc
    ∑' O, μ O * g O true
      ≤ ∑' O, μ O * ((c : ℝ≥0∞) * h O true + (err : ℝ≥0∞)) :=
        Probability.PMF.tsum_mul_mono_support μ hpt
    _ = (c : ℝ≥0∞) * (∑' O, μ O * h O true) + (err : ℝ≥0∞) := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
          ← ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun O => by ring

/-- Lifting a single-oracle affine fully black-box reduction between one-sided primitives to their
oracle-distribution averages `P.avg` and `Q.avg`. -/
@[expose] def FullyBlackBoxReduction.toAvgOfOneSided {Oracle : Type*} {P Q : OraclePrimitive Oracle}
    {mapBudget : Q.Budget → P.Budget} {c err : Q.Budget → ℝ≥0}
    (hP2 : ∀ O f B, P.game2 O f B = PMF.pure false)
    (hQ2 : ∀ O g A, Q.game2 O g A = PMF.pure false)
    (R : FullyBlackBoxReduction P Q mapBudget (fun b x => c b * x + err b)) :
    FullyBlackBoxReduction P.avg Q.avg mapBudget (fun b x => c b * x + err b) where
  construct := R.construct
  reduce := R.reduce
  valid μ f hf O hO := R.valid O f (hf O hO)
  admissible := R.admissible
  loss_mono := R.loss_mono
  advantage_le μ f b A hf hA := by
    have hq : Q.avg.advantage μ (R.construct f) A =
        Game.succProbability (μ.bind fun O => Q.game1 O (R.construct f) A) := by
      change Game.advantage (μ.bind fun O => Q.game1 O (R.construct f) A)
          (μ.bind fun O => Q.game2 O (R.construct f) A) = _
      have h2 : (fun O => Q.game2 O (R.construct f) A) = fun _ => PMF.pure false :=
        funext fun O => hQ2 O (R.construct f) A
      rw [h2, PMF.bind_const, Game.advantage_pure_false]
    have hp : P.avg.advantage μ f (R.reduce f A) =
        Game.succProbability (μ.bind fun O => P.game1 O f (R.reduce f A)) := by
      change Game.advantage (μ.bind fun O => P.game1 O f (R.reduce f A))
          (μ.bind fun O => P.game2 O f (R.reduce f A)) = _
      have h2 : (fun O => P.game2 O f (R.reduce f A)) = fun _ => PMF.pure false :=
        funext fun O => hP2 O f (R.reduce f A)
      rw [h2, PMF.bind_const, Game.advantage_pure_false]
    rw [hq, hp]
    refine succProbability_bind_le_mul_add μ _ _ (c b) (err b) fun O hO => ?_
    have hOadv := R.advantage_le O f b A (hf O hO) hA
    change Game.advantage (Q.game1 O (R.construct f) A) (Q.game2 O (R.construct f) A) ≤
      c b * Game.advantage (P.game1 O f (R.reduce f A)) (P.game2 O f (R.reduce f A)) + err b
      at hOadv
    rw [hQ2, hP2, Game.advantage_pure_false, Game.advantage_pure_false] at hOadv
    exact hOadv

/-- **Master Oracle-Distribution Refutation Theorem (Single-Oracle Affine FBB)**: an oracle
distribution `μ : PMF Oracle` relative to which a one-sided primitive `P` has a valid
`(mapBudget b, ε)`-secure implementation while every valid implementation of a one-sided primitive
`Q` is `(b, δ)`-broken with `c b * ε + err b < δ` refutes every single-oracle affine fully
black-box reduction from `P` to `Q`. -/
theorem not_fullyBlackBoxReduction_of_separating_distribution {Oracle : Type*}
    {P Q : OraclePrimitive Oracle} {mapBudget : Q.Budget → P.Budget} {c err : Q.Budget → ℝ≥0}
    (hP2 : ∀ O f B, P.game2 O f B = PMF.pure false)
    (hQ2 : ∀ O g A, Q.game2 O g A = PMF.pure false)
    (μ : PMF Oracle) (b : Q.Budget) (ε δ : ℝ≥0) (f : P.Impl)
    (hf : P.avg.Valid μ f) (hsec : P.avg.SecureAt μ f (mapBudget b) ε)
    (hbreak : ∀ g, Q.avg.Valid μ g → Q.avg.BrokenAt μ g b δ) (hlt : c b * ε + err b < δ) :
    ¬ Nonempty (FullyBlackBoxReduction P Q mapBudget (fun b x => c b * x + err b)) :=
  fun ⟨R⟩ => not_fullyBlackBoxReduction_of_separating_oracle μ b ε δ f hf hsec hbreak hlt
    ⟨R.toAvgOfOneSided hP2 hQ2⟩

/-! ### Asymptotic (`Negligible`) RTV Reduction Taxonomy -/

/-- An asymptotic (`ℕ`-indexed) oracle-relativized cryptographic primitive over a family of oracle
worlds `World : ℕ → Type*`. Security is `Game.Indistinguishable` (negligible advantage for every
admissible adversary family). -/
structure AsymptoticOraclePrimitive (World : ℕ → Type*) where
  /-- Type of candidate implementation families. -/
  Impl : Type*
  /-- Type of adversary families. -/
  Adv : Type*
  /-- Functional validity of implementation `f` relative to oracle family `w`. -/
  Valid : ((n : ℕ) → World n) → Impl → Prop
  /-- Admissibility of adversary family `A` (e.g., polynomially bounded queries). -/
  Admissible : Adv → Prop
  /-- Left security game family. -/
  game1 : ((n : ℕ) → World n) → Impl → Adv → ℕ → Game
  /-- Right security game family (`PMF.pure false` for one-sided games). -/
  game2 : ((n : ℕ) → World n) → Impl → Adv → ℕ → Game

namespace AsymptoticOraclePrimitive

/-- Construct a one-sided asymptotic oracle primitive whose right game is `PMF.pure false`. -/
@[expose] noncomputable def oneSided {World : ℕ → Type*} (Impl Adv : Type*)
    (Valid : ((n : ℕ) → World n) → Impl → Prop) (Admissible : Adv → Prop)
    (game : ((n : ℕ) → World n) → Impl → Adv → ℕ → Game) :
    AsymptoticOraclePrimitive World where
  Impl := Impl
  Adv := Adv
  Valid := Valid
  Admissible := Admissible
  game1 := game
  game2 := fun _ _ _ _ => PMF.pure false

/-- Implementation `f` of `P` is asymptotically secure relative to oracle family `w` when every
admissible adversary has negligible advantage. -/
@[expose] def Secure {World : ℕ → Type*} (P : AsymptoticOraclePrimitive World)
    (w : (n : ℕ) → World n) (f : P.Impl) : Prop :=
  Game.Indistinguishable (P.game1 w f) (P.game2 w f) P.Admissible

/-- Implementation `f` of `P` is asymptotically broken relative to `w` when some admissible
adversary has non-negligible advantage. -/
@[expose] def Broken {World : ℕ → Type*} (P : AsymptoticOraclePrimitive World)
    (w : (n : ℕ) → World n) (f : P.Impl) : Prop :=
  ∃ A, P.Admissible A ∧ ¬ Negligible (fun n => Game.advantage (P.game1 w f A n) (P.game2 w f A n))

/-- An admissible adversary achieving constant advantage `c ≠ 0` at every parameter breaks `f`. -/
theorem broken_of_const_le {World : ℕ → Type*} {P : AsymptoticOraclePrimitive World}
    {w : (n : ℕ) → World n} {f : P.Impl} {c : ℝ≥0} (hc : c ≠ 0)
    (A : P.Adv) (hA : P.Admissible A)
    (hle : ∀ n, c ≤ Game.advantage (P.game1 w f A n) (P.game2 w f A n)) :
    P.Broken w f :=
  ⟨A, hA, fun hneg => not_negligible_const hc (negligible_of_le hneg hle)⟩

/-- Patch a family of supported oracles from `μ` with a given realization `O` at index `n`. -/
noncomputable def patchOracle {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) (O : Oracle n) (k : ℕ) : Oracle k :=
  if h : k = n then h ▸ O else Classical.choose (μ k).support_nonempty

/-- Evaluating `patchOracle μ n O` at index `n` recovers `O`. -/
@[simp, scoped grind =]
theorem patchOracle_self {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) (O : Oracle n) : patchOracle μ n O n = O := by
  simp [patchOracle]

/-- Every coordinate of `patchOracle μ n O` lies in the support of `μ` when `O ∈ (μ n).support`. -/
theorem patchOracle_mem_support {Oracle : ℕ → Type*} (μ : (n : ℕ) → PMF (Oracle n))
    (n : ℕ) {O : Oracle n} (hO : O ∈ (μ n).support) (k : ℕ) :
    patchOracle μ n O k ∈ (μ k).support := by
  unfold patchOracle
  split_ifs with hk
  · subst hk
    exact hO
  · exact Classical.choose_spec (μ k).support_nonempty

/-- Average an asymptotic oracle primitive over a family of oracle distributions
`μ n : PMF (Oracle n)`. -/
noncomputable abbrev avg {Oracle : ℕ → Type*} (P : AsymptoticOraclePrimitive Oracle) :
    AsymptoticOraclePrimitive (fun n => PMF (Oracle n)) where
  Impl := P.Impl
  Adv := P.Adv
  Valid μ f := ∀ O : (n : ℕ) → Oracle n, (∀ n, O n ∈ (μ n).support) → P.Valid O f
  Admissible := P.Admissible
  game1 μ f A n := (μ n).bind fun O => P.game1 (patchOracle μ n O) f A n
  game2 μ f A n := (μ n).bind fun O => P.game2 (patchOracle μ n O) f A n

end AsymptoticOraclePrimitive

/-- An asymptotic **fully black-box reduction** from `P` to `Q` with polynomially bounded
multiplicative loss and negligible additive error (matching
`Game.Indistinguishable.of_reduction`). -/
structure AsymptoticFullyBlackBoxReduction {World : ℕ → Type*}
    (P Q : AsymptoticOraclePrimitive World) where
  /-- Uniform oracle construction. -/
  construct : P.Impl → Q.Impl
  /-- Uniform black-box security reduction. -/
  reduce : P.Impl → Q.Adv → P.Adv
  /-- Construction preserves validity relative to every oracle family. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Reduction preserves admissibility. -/
  admissible : ∀ f A, Q.Admissible A → P.Admissible (reduce f A)
  /-- Uniform polynomial-loss, negligible-error advantage bound for every admissible adversary. -/
  advantage_le : ∀ f A, Q.Admissible A →
    ∃ (loss : ℕ → ℕ) (err : ℕ → ℝ≥0), PolynomiallyBounded loss ∧ Negligible err ∧
      ∀ w, P.Valid w f → ∀ n,
        Game.advantage (Q.game1 w (construct f) A n) (Q.game2 w (construct f) A n) ≤
          loss n * Game.advantage (P.game1 w f (reduce f A) n) (P.game2 w f (reduce f A) n) + err n

/-- An asymptotic **semi-black-box reduction** from `P` to `Q`: uniform black-box construction
`construct`, with non-black-box security transfer relative to every oracle family `w`. -/
structure AsymptoticSemiBlackBoxReduction {World : ℕ → Type*}
    (P Q : AsymptoticOraclePrimitive World) where
  /-- Uniform oracle construction. -/
  construct : P.Impl → Q.Impl
  /-- Construction preserves validity relative to every oracle family. -/
  valid : ∀ w f, P.Valid w f → Q.Valid w (construct f)
  /-- Security of `f` relative to `w` implies security of `construct f` relative to `w`. -/
  security : ∀ w f, P.Valid w f → P.Secure w f → Q.Secure w (construct f)

/-- An asymptotic **relativizing reduction** from `P` to `Q`: relative to every oracle family `w`,
existence of a valid secure `P` implies existence of a valid secure `Q`. -/
structure AsymptoticRelativizingReduction {World : ℕ → Type*}
    (P Q : AsymptoticOraclePrimitive World) : Prop where
  /-- Relative to every oracle family `w`, a secure `P` yields a secure `Q`. -/
  exists_secure : ∀ w, (∃ f, P.Valid w f ∧ P.Secure w f) → ∃ g, Q.Valid w g ∧ Q.Secure w g

/-- Every asymptotic fully black-box reduction induces an asymptotic semi-black-box reduction. -/
@[expose] def AsymptoticFullyBlackBoxReduction.toSemiBlackBox {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World}
    (R : AsymptoticFullyBlackBoxReduction P Q) : AsymptoticSemiBlackBoxReduction P Q where
  construct := R.construct
  valid := R.valid
  security w f hf hsec :=
    Game.Indistinguishable.of_reduction hsec (R.reduce f) (R.admissible f) fun A hA =>
      let ⟨loss, err, hloss, herr, hle⟩ := R.advantage_le f A hA
      ⟨loss, err, hloss, herr, hle w hf⟩

/-- Every asymptotic semi-black-box reduction induces an asymptotic relativizing reduction. -/
theorem AsymptoticSemiBlackBoxReduction.toRelativizing {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World}
    (R : AsymptoticSemiBlackBoxReduction P Q) : AsymptoticRelativizingReduction P Q :=
  ⟨fun w ⟨f, hf, hsec⟩ => ⟨R.construct f, R.valid w f hf, R.security w f hf hsec⟩⟩

/-- Every asymptotic fully black-box reduction induces an asymptotic relativizing reduction. -/
theorem AsymptoticFullyBlackBoxReduction.toRelativizing {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World}
    (R : AsymptoticFullyBlackBoxReduction P Q) : AsymptoticRelativizingReduction P Q :=
  R.toSemiBlackBox.toRelativizing

/-- **Master Asymptotic Oracle Separation Refutation Theorem (Relativizing)**: a separating oracle
family `w` where `P` has a valid secure implementation while every valid `Q`-implementation is
broken refutes every asymptotic relativizing reduction from `P` to `Q`. -/
theorem not_asymptoticRelativizingReduction_of_separating_oracle {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World} (w : (n : ℕ) → World n) (f : P.Impl)
    (hf : P.Valid w f) (hsec : P.Secure w f) (hbreak : ∀ g, Q.Valid w g → Q.Broken w g) :
    ¬ AsymptoticRelativizingReduction P Q := by
  intro R
  obtain ⟨g, hg, hgsec⟩ := R.exists_secure w ⟨f, hf, hsec⟩
  obtain ⟨A, hA, hnot⟩ := hbreak g hg
  exact hnot (hgsec A hA)

/-- **Master Asymptotic Oracle Separation Refutation Theorem (Semi-Black-Box)**. -/
theorem not_asymptoticSemiBlackBoxReduction_of_separating_oracle {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World} (w : (n : ℕ) → World n) (f : P.Impl)
    (hf : P.Valid w f) (hsec : P.Secure w f) (hbreak : ∀ g, Q.Valid w g → Q.Broken w g) :
    ¬ Nonempty (AsymptoticSemiBlackBoxReduction P Q) :=
  fun ⟨R⟩ => not_asymptoticRelativizingReduction_of_separating_oracle w f hf hsec hbreak
    R.toRelativizing

/-- **Master Asymptotic Oracle Separation Refutation Theorem (Fully Black-Box)**. -/
theorem not_asymptoticFullyBlackBoxReduction_of_separating_oracle {World : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive World} (w : (n : ℕ) → World n) (f : P.Impl)
    (hf : P.Valid w f) (hsec : P.Secure w f) (hbreak : ∀ g, Q.Valid w g → Q.Broken w g) :
    ¬ Nonempty (AsymptoticFullyBlackBoxReduction P Q) :=
  fun ⟨R⟩ => not_asymptoticRelativizingReduction_of_separating_oracle w f hf hsec hbreak
    R.toRelativizing

/-- Lifting a single-oracle asymptotic fully black-box reduction between one-sided primitives to
their oracle-distribution averages `P.avg` and `Q.avg`. -/
@[expose] def AsymptoticFullyBlackBoxReduction.toAvgOfOneSided {Oracle : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive Oracle}
    (hP2 : ∀ w f B n, P.game2 w f B n = PMF.pure false)
    (hQ2 : ∀ w g A n, Q.game2 w g A n = PMF.pure false)
    (R : AsymptoticFullyBlackBoxReduction P Q) :
    AsymptoticFullyBlackBoxReduction P.avg Q.avg where
  construct := R.construct
  reduce := R.reduce
  valid μ f hf O hO := R.valid O f (hf O hO)
  admissible := R.admissible
  advantage_le f A hA := by
    obtain ⟨loss, err, hloss, herr, hle⟩ := R.advantage_le f A hA
    refine ⟨loss, err, hloss, herr, fun μ hf n => ?_⟩
    have hq : Game.advantage (Q.avg.game1 μ (R.construct f) A n)
        (Q.avg.game2 μ (R.construct f) A n) =
        Game.succProbability (Q.avg.game1 μ (R.construct f) A n) := by
      change Game.advantage (Q.avg.game1 μ (R.construct f) A n)
          ((μ n).bind fun O => Q.game2 (AsymptoticOraclePrimitive.patchOracle μ n O)
            (R.construct f) A n) = _
      have h2 : (fun O => Q.game2 (AsymptoticOraclePrimitive.patchOracle μ n O)
          (R.construct f) A n) = fun _ => PMF.pure false :=
        funext fun O => hQ2 _ (R.construct f) A n
      rw [h2, PMF.bind_const, Game.advantage_pure_false]
    have hp : Game.advantage (P.avg.game1 μ f (R.reduce f A) n)
        (P.avg.game2 μ f (R.reduce f A) n) =
        Game.succProbability (P.avg.game1 μ f (R.reduce f A) n) := by
      change Game.advantage (P.avg.game1 μ f (R.reduce f A) n)
          ((μ n).bind fun O => P.game2 (AsymptoticOraclePrimitive.patchOracle μ n O) f
            (R.reduce f A) n) = _
      have h2 : (fun O => P.game2 (AsymptoticOraclePrimitive.patchOracle μ n O) f
          (R.reduce f A) n) = fun _ => PMF.pure false :=
        funext fun O => hP2 _ f (R.reduce f A) n
      rw [h2, PMF.bind_const, Game.advantage_pure_false]
    rw [hq, hp]
    refine succProbability_bind_le_mul_add (μ n) _ _ (loss n) (err n) fun O hO => ?_
    have hbound := hle (AsymptoticOraclePrimitive.patchOracle μ n O)
      (hf _ (AsymptoticOraclePrimitive.patchOracle_mem_support μ n hO)) n
    rw [hQ2, hP2, Game.advantage_pure_false, Game.advantage_pure_false] at hbound
    exact hbound

/-- **Master Asymptotic Oracle-Distribution Refutation Theorem (Single-Oracle FBB)**: an oracle
distribution family `μ` relative to which one-sided `P.avg` has a valid secure implementation while
every valid `Q.avg`-implementation is broken refutes every single-oracle asymptotic fully black-box
reduction from `P` to `Q`. -/
theorem not_asymptoticFullyBlackBoxReduction_of_separating_distribution {Oracle : ℕ → Type*}
    {P Q : AsymptoticOraclePrimitive Oracle}
    (hP2 : ∀ w f B n, P.game2 w f B n = PMF.pure false)
    (hQ2 : ∀ w g A n, Q.game2 w g A n = PMF.pure false)
    (μ : (n : ℕ) → PMF (Oracle n)) (f : P.Impl)
    (hf : P.avg.Valid μ f) (hsec : P.avg.Secure μ f)
    (hbreak : ∀ g, Q.avg.Valid μ g → Q.avg.Broken μ g) :
    ¬ Nonempty (AsymptoticFullyBlackBoxReduction P Q) :=
  fun ⟨R⟩ => not_asymptoticFullyBlackBoxReduction_of_separating_oracle
    (World := fun n => PMF (Oracle n)) (P := P.avg) (Q := Q.avg) μ f hf hsec hbreak
    ⟨R.toAvgOfOneSided hP2 hQ2⟩

/-! ### Part B: Reusable Adaptive Oracle-Query Learner and Heavy-Query Finder Template -/

/-- Partial table recording oracle query-answer pairs learned so far, reusing
`Cslib.RandomOracle.Cache`. -/
abbrev QueryCache (Query Digest : Type) : Type :=
  Cslib.RandomOracle.Cache (fun _ : Query => Digest)

/-- Finite set of queries whose answers are recorded in cache `E`. -/
@[expose] def cacheDom {Query Digest : Type} [Fintype Query] (E : QueryCache Query Digest) :
    Finset Query :=
  Finset.univ.filter fun q => (E q).isSome

/-- Oracle `H` agrees with partial cache `E` on every recorded coordinate. -/
@[expose] def agreesCache {Query Digest : Type} (H : Query → Digest)
    (E : QueryCache Query Digest) : Prop :=
  ∀ q d, E q = some d → H q = d

/-- The empty query cache has empty domain. -/
@[simp, scoped grind =]
theorem cacheDom_empty {Query Digest : Type} [Fintype Query] :
    cacheDom (fun _ : Query => (none : Option Digest)) = ∅ := by
  ext q
  simp [cacheDom]

/-- Recording an answer at query `q` inserts `q` into `cacheDom`. -/
@[simp, scoped grind =]
theorem cacheDom_update_some {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    (E : QueryCache Query Digest) (q : Query) (d : Digest) :
    cacheDom (Function.update E q (some d)) = insert q (cacheDom E) := by
  ext x
  by_cases hx : x = q
  · subst hx
    simp [cacheDom]
  · simp [cacheDom, hx]

/-- Run a deterministic greedy query-picker `pick` against oracle `H` for at most `fuel` steps,
halting as soon as `pick` returns `none` or an already-cached query. -/
@[expose] def learnerPhaseLoop {Query Digest : Type} [DecidableEq Query]
    (pick : QueryCache Query Digest → Option Query) (H : Query → Digest) :
    ℕ → QueryCache Query Digest → QueryCache Query Digest
  | 0, E => E
  | fuel + 1, E =>
      match pick E with
      | none => E
      | some q =>
          if E q = none then
            learnerPhaseLoop pick H fuel (Function.update E q (some (H q)))
          else E

private theorem learnerPhaseLoop_apply_of_some {Query Digest : Type} [DecidableEq Query]
    (pick : QueryCache Query Digest → Option Query) (H : Query → Digest) :
    ∀ (fuel : ℕ) (E : QueryCache Query Digest) (q : Query) (d : Digest),
      E q = some d → learnerPhaseLoop pick H fuel E q = some d
  | 0, _, _, _, h => h
  | fuel + 1, E, q, d, h => by
      simp only [learnerPhaseLoop]
      cases hp : pick E with
      | none => exact h
      | some x =>
        dsimp only
        split_ifs with hx
        · apply learnerPhaseLoop_apply_of_some pick H fuel
          have hne : q ≠ x := fun hqx => by
            rw [hqx, hx] at h
            cases h
          simpa [Function.update_of_ne hne] using h
        · exact h

private theorem agreesCache_learnerPhaseLoop {Query Digest : Type} [DecidableEq Query]
    (pick : QueryCache Query Digest → Option Query) (H : Query → Digest) :
    ∀ (fuel : ℕ) (E : QueryCache Query Digest),
      agreesCache H E → agreesCache H (learnerPhaseLoop pick H fuel E)
  | 0, _, h => h
  | fuel + 1, E, h => by
      simp only [learnerPhaseLoop]
      cases hp : pick E with
      | none => exact h
      | some x =>
        dsimp only
        split_ifs with hx
        · refine agreesCache_learnerPhaseLoop pick H fuel _ fun y d hy => ?_
          by_cases hyx : y = x
          · subst hyx
            simp only [Function.update_self, Option.some.injEq] at hy
            exact hy
          · rw [Function.update_of_ne hyx] at hy
            exact h y d hy
        · exact h

private theorem learnerPhaseLoop_eq_of_agrees {Query Digest : Type} [DecidableEq Query]
    (pick : QueryCache Query Digest → Option Query) (H₁ H₂ : Query → Digest) :
    ∀ (fuel : ℕ) (E : QueryCache Query Digest),
      agreesCache H₁ (learnerPhaseLoop pick H₂ fuel E) →
        learnerPhaseLoop pick H₁ fuel E = learnerPhaseLoop pick H₂ fuel E
  | 0, _, _ => rfl
  | fuel + 1, E, hag => by
      simp only [learnerPhaseLoop] at hag ⊢
      cases hp : pick E with
      | none => rfl
      | some x =>
        simp only [hp] at hag
        dsimp only at hag ⊢
        split_ifs with hx
        · simp only [hx, ↓reduceIte] at hag
          have hx2 : learnerPhaseLoop pick H₂ fuel (Function.update E x (some (H₂ x))) x =
              some (H₂ x) :=
            learnerPhaseLoop_apply_of_some pick H₂ fuel _ x (H₂ x) (by simp)
          have hEq : H₁ x = H₂ x := hag x (H₂ x) hx2
          rw [hEq]
          exact learnerPhaseLoop_eq_of_agrees pick H₁ H₂ fuel _ hag
        · rfl

private theorem learnerPhaseLoop_halted {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    (pick : QueryCache Query Digest → Option Query) (H : Query → Digest) :
    ∀ (fuel : ℕ) (E : QueryCache Query Digest),
      Fintype.card Query - (cacheDom E).card ≤ fuel →
        ∀ q, pick (learnerPhaseLoop pick H fuel E) = some q →
          learnerPhaseLoop pick H fuel E q ≠ none
  | 0, E, hfuel, q, _ => by
      have hcard : (cacheDom E).card = Fintype.card Query :=
        le_antisymm (Finset.card_le_univ _) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfuel))
      have hmem : q ∈ cacheDom E := (Finset.eq_univ_of_card _ hcard).symm ▸ Finset.mem_univ q
      simpa [learnerPhaseLoop, cacheDom, Option.isSome_iff_ne_none] using hmem
  | fuel + 1, E, hfuel, q, hpick => by
      simp only [learnerPhaseLoop] at hpick ⊢
      cases hp : pick E with
      | none => simp [hp] at hpick
      | some x =>
        simp only [hp] at hpick
        dsimp only at hpick ⊢
        split_ifs with hx
        · simp only [hx, ↓reduceIte] at hpick
          have hnot : x ∉ cacheDom E := by simp [cacheDom, hx]
          have hcard : (cacheDom (Function.update E x (some (H x)))).card =
              (cacheDom E).card + 1 := by
            rw [cacheDom_update_some, Finset.card_insert_of_notMem hnot]
          exact learnerPhaseLoop_halted pick H fuel _ (by omega) q hpick
        · simp only [hx, ↓reduceIte] at hpick
          rw [hp] at hpick
          injection hpick with hqx
          exact hqx ▸ hx

/-- Specification for the reusable multi-round adaptive heavy-query learner template: a finite
joint probability space `(Ω, law)` generating an oracle `oracle ω`, monotonically refining public
views `view r ω` across `rounds` phases, and a target set `targetQueries ω` of size at most
`totalBudget`. -/
structure HeavyQuerySpec (Query Digest Ω : Type)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Ω] where
  /-- Number of adaptive learning phases. -/
  rounds : ℕ
  /-- Type of public view observed at phase `r`. -/
  View : Fin rounds → Type
  /-- Underlying oracle table determined by sample `ω`. -/
  oracle : Ω → Query → Digest
  /-- Public view revealed up to phase `r` on sample `ω`. -/
  view : (r : Fin rounds) → Ω → View r
  /-- Later public views determine earlier public views (growing-transcript monotonicity). -/
  view_mono : ∀ (r₁ r₂ : Fin rounds), r₁ ≤ r₂ → ∀ ω₁ ω₂,
    view r₂ ω₁ = view r₂ ω₂ → view r₁ ω₁ = view r₁ ω₂
  /-- Honest-party query set to be learned on sample `ω`. -/
  targetQueries : Ω → Finset Query
  /-- Worst-case upper bound on the number of honest target queries. -/
  totalBudget : ℕ
  /-- Every sample makes at most `totalBudget` target queries. -/
  card_targetQueries_le : ∀ ω, (targetQueries ω).card ≤ totalBudget
  /-- Joint probability distribution over samples `ω`. -/
  law : PMF Ω

namespace HeavyQuerySpec

variable {Query Digest Ω : Type} [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Ω]

/-- Total probability mass of the `(v, E)` fiber at phase `r`. -/
@[expose] noncomputable def fiberProb (S : HeavyQuerySpec Query Digest Ω)
    (r : Fin S.rounds) (E : QueryCache Query Digest) (v : S.View r) : ℝ :=
  open Classical in
  ∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v then (S.law ω).toReal else 0

/-- Total probability mass of the `(v, E)` fiber on which `q ∈ S.targetQueries ω`. -/
@[expose] noncomputable def fiberQueryProb (S : HeavyQuerySpec Query Digest Ω)
    (r : Fin S.rounds) (E : QueryCache Query Digest) (v : S.View r) (q : Query) : ℝ :=
  open Classical in
  ∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v ∧ q ∈ S.targetQueries ω then
    (S.law ω).toReal else 0

/-- Greedy heavy-query selector at phase `r`: picks an uncached query `q` whose conditional hit
probability on the `(v, E)` fiber is at least `δ`, if one exists. -/
@[expose] noncomputable def heavyPick (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ)
    (r : Fin S.rounds) (v : S.View r) (E : QueryCache Query Digest) : Option Query :=
  open Classical in
  if h : ∃ q : Query, E q = none ∧
      δ * S.fiberProb r E v ≤ S.fiberQueryProb r E v q then
    some (Classical.choose h)
  else none

/-- Cache built by running `heavyPick S δ` through the first `k ≤ S.rounds` phases on sample `ω`. -/
@[expose] noncomputable def prefixCache (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ) (ω : Ω) :
    (k : ℕ) → k ≤ S.rounds → QueryCache Query Digest
  | 0, _ => fun _ => none
  | k + 1, hk =>
      learnerPhaseLoop (S.heavyPick δ ⟨k, hk⟩ (S.view ⟨k, hk⟩ ω)) (S.oracle ω)
        (Fintype.card Query) (S.prefixCache δ ω k (Nat.le_of_succ_le hk))

/-- Final cache produced by the adaptive heavy-query learner after all `S.rounds` phases. -/
@[expose] noncomputable def adaptiveQueryLearner (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ)
    (ω : Ω) : QueryCache Query Digest :=
  S.prefixCache δ ω S.rounds le_rfl

private theorem prefixCache_apply_of_some (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ) (ω : Ω)
    {k : ℕ} (hk : k + 1 ≤ S.rounds) (q : Query) (d : Digest)
    (h : S.prefixCache δ ω k (Nat.le_of_succ_le hk) q = some d) :
    S.prefixCache δ ω (k + 1) hk q = some d :=
  learnerPhaseLoop_apply_of_some _ _ _ _ q d h

private theorem agreesCache_prefixCache (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ) (ω : Ω) :
    ∀ (k : ℕ) (hk : k ≤ S.rounds), agreesCache (S.oracle ω) (S.prefixCache δ ω k hk)
  | 0, _ => fun _ _ h => by cases h
  | k + 1, hk => agreesCache_learnerPhaseLoop _ _ _ _
      (agreesCache_prefixCache S δ ω k (Nat.le_of_succ_le hk))

private theorem prefixCache_eq_of_agrees (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ)
    (ω₁ ω₂ : Ω) :
    ∀ (k : ℕ) (hk : k ≤ S.rounds),
      (∀ r : Fin S.rounds, r.val < k → S.view r ω₁ = S.view r ω₂) →
      agreesCache (S.oracle ω₁) (S.prefixCache δ ω₂ k hk) →
      S.prefixCache δ ω₁ k hk = S.prefixCache δ ω₂ k hk
  | 0, _, _, _ => rfl
  | k + 1, hk, hview, hag => by
      have hagPrev : agreesCache (S.oracle ω₁) (S.prefixCache δ ω₂ k (Nat.le_of_succ_le hk)) :=
        fun q d hq => hag q d (prefixCache_apply_of_some S δ ω₂ hk q d hq)
      have hprev := prefixCache_eq_of_agrees S δ ω₁ ω₂ k (Nat.le_of_succ_le hk)
        (fun r hr => hview r (Nat.lt_succ_of_lt hr)) hagPrev
      have hvk : S.view ⟨k, hk⟩ ω₁ = S.view ⟨k, hk⟩ ω₂ := hview ⟨k, hk⟩ (Nat.lt_succ_self k)
      simp only [prefixCache, hprev, hvk]
      exact learnerPhaseLoop_eq_of_agrees _ _ _ _ _ (by simpa only [prefixCache] using hag)

/-- Potential function `|targetQueries ω ∩ cacheDom E| - δ * |cacheDom E|`. -/
private def potential (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ)
    (ω : Ω) (E : QueryCache Query Digest) : ℝ :=
  ((S.targetQueries ω ∩ cacheDom E).card : ℝ) - δ * ((cacheDom E).card : ℝ)

private theorem potential_step_eq (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ)
    (ω : Ω) (E : QueryCache Query Digest) (q : Query) (hq : E q = none) :
    potential S δ ω (Function.update E q (some (S.oracle ω q))) - potential S δ ω E =
      (if q ∈ S.targetQueries ω then (1 : ℝ) else 0) - δ := by
  have hnot : q ∉ cacheDom E := by simp [cacheDom, hq]
  have hcardE : (cacheDom (Function.update E q (some (S.oracle ω q)))).card =
      (cacheDom E).card + 1 := by
    rw [cacheDom_update_some, Finset.card_insert_of_notMem hnot]
  have hinter : S.targetQueries ω ∩ cacheDom (Function.update E q (some (S.oracle ω q))) =
      if q ∈ S.targetQueries ω then insert q (S.targetQueries ω ∩ cacheDom E)
      else S.targetQueries ω ∩ cacheDom E := by
    rw [cacheDom_update_some]
    by_cases hqt : q ∈ S.targetQueries ω
    · simp only [hqt, ↓reduceIte]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hx'⟩ => hx'.elim (fun hxq => Or.inl hxq) (fun h => Or.inr ⟨hx, h⟩),
        fun hx => hx.elim (fun hxq => ⟨hxq ▸ hqt, Or.inl hxq⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
    · simp only [hqt, ↓reduceIte]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hx'⟩ => ⟨hx, hx'.resolve_left fun hxq => hqt (hxq ▸ hx)⟩,
        fun ⟨hx, hx'⟩ => ⟨hx, Or.inr hx'⟩⟩
  unfold potential
  rw [hcardE, hinter]
  split_ifs with hqt
  · have hnot' : q ∉ S.targetQueries ω ∩ cacheDom E := fun h => hnot (Finset.mem_inter.mp h).2
    rw [Finset.card_insert_of_notMem hnot']
    push_cast
    ring
  · push_cast
    ring

private theorem phase_potential_step_ge (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ)
    (r : Fin S.rounds) (v : S.View r) (E : QueryCache Query Digest) (q : Query)
    (hq : E q = none) (hheavy : δ * S.fiberProb r E v ≤ S.fiberQueryProb r E v q) :
    open Classical in
    (∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v then
        (S.law ω).toReal * potential S δ ω E else 0) ≤
      ∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v then
        (S.law ω).toReal * potential S δ ω (Function.update E q (some (S.oracle ω q))) else 0 := by
  classical
  have hdiff :
      (∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v then
          (S.law ω).toReal * potential S δ ω (Function.update E q (some (S.oracle ω q))) else 0) -
        (∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v then
          (S.law ω).toReal * potential S δ ω E else 0) =
        S.fiberQueryProb r E v q - δ * S.fiberProb r E v := by
    rw [← Finset.sum_sub_distrib, fiberQueryProb, fiberProb, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : agreesCache (S.oracle ω) E ∧ S.view r ω = v
    · simp only [h, ↓reduceIte, true_and, ← mul_sub, potential_step_eq S δ ω E q hq]
      by_cases hqt : q ∈ S.targetQueries ω <;> simp [hqt] <;> ring
    · have hnot : ¬ (agreesCache (S.oracle ω) E ∧ S.view r ω = v ∧ q ∈ S.targetQueries ω) :=
        fun h' => h ⟨h'.1, h'.2.1⟩
      simp [h, hnot]
  linarith

private theorem fiber_split_by_answer (S : HeavyQuerySpec Query Digest Ω)
    (r : Fin S.rounds) (v : S.View r) (E : QueryCache Query Digest) (q : Query) (hq : E q = none)
    (g : QueryCache Query Digest → Ω → ℝ) :
    open Classical in
    (∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v then
        g (Function.update E q (some (S.oracle ω q))) ω else 0) =
      ∑ d : Digest, ∑ ω : Ω,
        if agreesCache (S.oracle ω) (Function.update E q (some d)) ∧ S.view r ω = v then
          g (Function.update E q (some d)) ω else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : agreesCache (S.oracle ω) E ∧ S.view r ω = v
  · simp only [h]
    rw [Finset.sum_eq_single (S.oracle ω q)]
    · have hag : agreesCache (S.oracle ω) (Function.update E q (some (S.oracle ω q))) := by
        intro y d hy
        by_cases hyq : y = q
        · subst hyq
          simp only [Function.update_self, Option.some.injEq] at hy
          exact hy
        · rw [Function.update_of_ne hyq] at hy
          exact h.1 y d hy
      simp only [hag, and_self, ↓reduceIte]
    · intro d _ hne
      have hnot : ¬ agreesCache (S.oracle ω) (Function.update E q (some d)) :=
        fun hag => hne (hag q d (by simp)).symm
      simp only [hnot, false_and, ↓reduceIte]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    have hnot : ¬ (agreesCache (S.oracle ω) (Function.update E q (some d)) ∧ S.view r ω = v) := by
      rintro ⟨hag, hv⟩
      refine h ⟨fun y dy hy => ?_, hv⟩
      have hne : y ≠ q := fun hq' => by
        rw [hq', hq] at hy
        cases hy
      exact hag y dy (by simpa [Function.update_of_ne hne] using hy)
    simp [hnot]

private theorem phase_potential_ge (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ)
    (r : Fin S.rounds) (v : S.View r) :
    ∀ (fuel : ℕ) (E : QueryCache Query Digest),
      open Classical in
      (∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v then
          (S.law ω).toReal * potential S δ ω E else 0) ≤
        ∑ ω : Ω, if agreesCache (S.oracle ω) E ∧ S.view r ω = v then
          (S.law ω).toReal *
            potential S δ ω (learnerPhaseLoop (S.heavyPick δ r v) (S.oracle ω) fuel E) else 0
  | 0, _ => le_rfl
  | fuel + 1, E => by
      classical
      simp only [learnerPhaseLoop]
      cases hp : S.heavyPick δ r v E with
      | none => exact le_rfl
      | some q =>
        dsimp only
        split_ifs with hq
        · have hheavy : δ * S.fiberProb r E v ≤ S.fiberQueryProb r E v q := by
            unfold heavyPick at hp
            split_ifs at hp with hex
            injection hp with hqe
            exact hqe ▸ (Classical.choose_spec hex).2
          have hstep := phase_potential_step_ge S δ r v E q hq hheavy
          refine hstep.trans ?_
          rw [fiber_split_by_answer S r v E q hq (fun E' ω =>
              (S.law ω).toReal * potential S δ ω E'),
            fiber_split_by_answer S r v E q hq (fun E' ω =>
              (S.law ω).toReal *
                potential S δ ω (learnerPhaseLoop (S.heavyPick δ r v) (S.oracle ω) fuel E'))]
          exact Finset.sum_le_sum fun d _ =>
            phase_potential_ge S δ r v fuel (Function.update E q (some d))
        · exact le_rfl

private theorem prefixCache_potential_nonneg (S : HeavyQuerySpec Query Digest Ω) (δ : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ S.rounds),
      0 ≤ ∑ ω : Ω, (S.law ω).toReal * potential S δ ω (S.prefixCache δ ω k hk)
  | 0, _ => by
      simp [prefixCache, potential]
  | k + 1, hk => by
      classical
      let r : Fin S.rounds := ⟨k, hk⟩
      have hprev := prefixCache_potential_nonneg S δ k (Nat.le_of_succ_le hk)
      refine hprev.trans ?_
      let key : Ω → S.View r × QueryCache Query Digest :=
        fun ω => (S.view r ω, S.prefixCache δ ω k (Nat.le_of_succ_le hk))
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image key) (g := key)
        (fun ω _ => Finset.mem_image_of_mem key (Finset.mem_univ ω)),
        ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image key) (g := key)
          (fun ω _ => Finset.mem_image_of_mem key (Finset.mem_univ ω))]
      refine Finset.sum_le_sum fun pair hpair => ?_
      obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hpair
      have hmem_iff (ω : Ω) :
          key ω = key ω₀ ↔ agreesCache (S.oracle ω) (S.prefixCache δ ω₀ k (Nat.le_of_succ_le hk)) ∧
            S.view r ω = S.view r ω₀ := by
        constructor
        · intro heq
          have hv : S.view r ω = S.view r ω₀ := congrArg Prod.fst heq
          have hE : S.prefixCache δ ω k (Nat.le_of_succ_le hk) =
              S.prefixCache δ ω₀ k (Nat.le_of_succ_le hk) := congrArg Prod.snd heq
          exact ⟨hE ▸ agreesCache_prefixCache S δ ω k (Nat.le_of_succ_le hk), hv⟩
        · rintro ⟨hag, hv⟩
          have hviews : ∀ j : Fin S.rounds, j.val < k → S.view j ω = S.view j ω₀ := fun j hj =>
            S.view_mono j r (Nat.le_of_lt hj) ω ω₀ hv
          exact Prod.ext hv (prefixCache_eq_of_agrees S δ ω ω₀ k (Nat.le_of_succ_le hk) hviews hag)
      simp only [Finset.sum_filter, hmem_iff]
      have hphase := phase_potential_ge S δ r (S.view r ω₀) (Fintype.card Query)
        (S.prefixCache δ ω₀ k (Nat.le_of_succ_le hk))
      refine (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)).trans (hphase.trans (le_of_eq
        (Finset.sum_congr rfl fun ω _ => ?_)))
      · by_cases h : agreesCache (S.oracle ω) (S.prefixCache δ ω₀ k (Nat.le_of_succ_le hk)) ∧
            S.view r ω = S.view r ω₀
        · have hE : S.prefixCache δ ω k (Nat.le_of_succ_le hk) =
              S.prefixCache δ ω₀ k (Nat.le_of_succ_le hk) :=
            congrArg Prod.snd ((hmem_iff ω).mpr h)
          simp only [h, hE]
        · simp only [h, ↓reduceIte]
      · by_cases h : agreesCache (S.oracle ω) (S.prefixCache δ ω₀ k (Nat.le_of_succ_le hk)) ∧
            S.view r ω = S.view r ω₀
        · have hE : S.prefixCache δ ω k (Nat.le_of_succ_le hk) =
              S.prefixCache δ ω₀ k (Nat.le_of_succ_le hk) :=
            congrArg Prod.snd ((hmem_iff ω).mpr h)
          simp only [h, prefixCache, r, hE]
        · simp only [h, ↓reduceIte]

/-- **Expected-Query Bound for the Adaptive Heavy-Query Learner**: for any threshold `δ > 0`,
`E[|cacheDom (adaptiveQueryLearner S δ ω)|] ≤ S.totalBudget / δ`. -/
theorem adaptiveQueryLearner_expected_queries_le (S : HeavyQuerySpec Query Digest Ω)
    (δ : ℝ) (hδ : 0 < δ) :
    (∑ ω : Ω, (S.law ω).toReal * ((cacheDom (S.adaptiveQueryLearner δ ω)).card : ℝ)) ≤
      (S.totalBudget : ℝ) / δ := by
  have hpot := prefixCache_potential_nonneg S δ S.rounds le_rfl
  have hhits : (∑ ω : Ω, (S.law ω).toReal *
        ((S.targetQueries ω ∩ cacheDom (S.adaptiveQueryLearner δ ω)).card : ℝ)) ≤
      (S.totalBudget : ℝ) := by
    calc
      ∑ ω : Ω, (S.law ω).toReal *
          ((S.targetQueries ω ∩ cacheDom (S.adaptiveQueryLearner δ ω)).card : ℝ)
        ≤ ∑ ω : Ω, (S.law ω).toReal * (S.totalBudget : ℝ) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans
              (S.card_targetQueries_le ω))) ENNReal.toReal_nonneg
      _ = (∑ ω : Ω, (S.law ω).toReal) * (S.totalBudget : ℝ) := (Finset.sum_mul ..).symm
      _ = (S.totalBudget : ℝ) := by
          have hsum : (∑ ω : Ω, (S.law ω).toReal) = 1 := by
            have h1 : (∑ ω : Ω, S.law ω) = 1 := by
              rw [← S.law.tsum_coe, tsum_fintype]
            rw [← ENNReal.toReal_sum (fun ω _ => S.law.apply_ne_top ω), h1, ENNReal.toReal_one]
          rw [hsum, one_mul]
  have hsplit : (∑ ω : Ω, (S.law ω).toReal * potential S δ ω (S.adaptiveQueryLearner δ ω)) =
      (∑ ω : Ω, (S.law ω).toReal *
        ((S.targetQueries ω ∩ cacheDom (S.adaptiveQueryLearner δ ω)).card : ℝ)) -
      δ * (∑ ω : Ω, (S.law ω).toReal * ((cacheDom (S.adaptiveQueryLearner δ ω)).card : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by
      unfold potential
      ring
  dsimp only [adaptiveQueryLearner] at hsplit hhits ⊢
  rw [le_div_iff₀ hδ, mul_comm]
  linarith

/-- **Markov Tail Bound for the Adaptive Heavy-Query Learner**: the probability that the learner
exceeds `Q_max > 0` queries is at most `S.totalBudget / (δ * Q_max)`. -/
theorem adaptiveQueryLearner_markov_tail (S : HeavyQuerySpec Query Digest Ω)
    (δ : ℝ) (hδ : 0 < δ) (Q_max : ℕ) (hQ : 0 < Q_max) :
    Pr[S.law, {ω | Q_max < (cacheDom (S.adaptiveQueryLearner δ ω)).card}] ≤
      (S.totalBudget : ℝ) / (δ * (Q_max : ℝ)) := by
  have hQpos : (0 : ℝ) < Q_max := Nat.cast_pos.mpr hQ
  have hsub : {ω : Ω | Q_max < (cacheDom (S.adaptiveQueryLearner δ ω)).card} ⊆
      {ω : Ω | (Q_max : ℝ) ≤ ((cacheDom (S.adaptiveQueryLearner δ ω)).card : ℝ)} :=
    fun _ h => show (Q_max : ℝ) ≤ _ from Nat.cast_le.mpr (Nat.le_of_lt h)
  have hmono : Pr[S.law, {ω | Q_max < (cacheDom (S.adaptiveQueryLearner δ ω)).card}] ≤
      Pr[S.law, {ω | (Q_max : ℝ) ≤ ((cacheDom (S.adaptiveQueryLearner δ ω)).card : ℝ)}] :=
    ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (S.law.toOuterMeasure.mono hsub)
  have hmarkov := Probability.PMF.toOuterMeasure_toReal_le_tsum_div_of_summable S.law
    (f := fun ω => ((cacheDom (S.adaptiveQueryLearner δ ω)).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (hasSum_fintype _).summable hQpos
  rw [tsum_fintype] at hmarkov
  have hexp := S.adaptiveQueryLearner_expected_queries_le δ hδ
  rw [← div_div]
  exact hmono.trans (hmarkov.trans (div_le_div_of_nonneg_right hexp hQpos.le))

/-- **Markov Truncation-Loss Bound**: for any score `score : Ω → ℝ` bounded above by `1`, zeroing
out samples where the adaptive learner exceeds `Q_max` queries loses at most
`S.totalBudget / (δ * Q_max)`. -/
theorem adaptiveQueryLearner_truncation_loss_le (S : HeavyQuerySpec Query Digest Ω)
    (δ : ℝ) (hδ : 0 < δ) (Q_max : ℕ) (hQ : 0 < Q_max)
    (score : Ω → ℝ) (hscore1 : ∀ ω, score ω ≤ 1) :
    (∑ ω : Ω, (S.law ω).toReal * score ω) -
      (∑ ω : Ω, if (cacheDom (S.adaptiveQueryLearner δ ω)).card ≤ Q_max then
        (S.law ω).toReal * score ω else 0) ≤
      (S.totalBudget : ℝ) / (δ * (Q_max : ℝ)) := by
  classical
  have htail := S.adaptiveQueryLearner_markov_tail δ hδ Q_max hQ
  have hdiff : (∑ ω : Ω, (S.law ω).toReal * score ω) -
      (∑ ω : Ω, if (cacheDom (S.adaptiveQueryLearner δ ω)).card ≤ Q_max then
        (S.law ω).toReal * score ω else 0) ≤
      Pr[S.law, {ω | Q_max < (cacheDom (S.adaptiveQueryLearner δ ω)).card}] := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hle : (cacheDom (S.adaptiveQueryLearner δ ω)).card ≤ Q_max
    · have hnot : ¬ Q_max < (cacheDom (S.adaptiveQueryLearner δ ω)).card := by omega
      simp [hle, hnot]
    · have hlt : Q_max < (cacheDom (S.adaptiveQueryLearner δ ω)).card := by omega
      simp only [hle, hlt, ↓reduceIte, sub_zero, Set.mem_ofPred_eq]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hscore1 ω)
  exact hdiff.trans htail

/-- **Round-Halting No-Heavy-Query Invariant**: immediately after phase `r`, no uncached query
remains `δ`-heavy on the `(S.view r ω, E)` fiber. -/
theorem adaptiveQueryLearner_no_heavy_after_phase (S : HeavyQuerySpec Query Digest Ω)
    (δ : ℝ) (ω : Ω) (r : Fin S.rounds) (q : Query)
    (hq : q ∉ cacheDom (S.prefixCache δ ω (r.val + 1) r.isLt)) :
    S.fiberQueryProb r (S.prefixCache δ ω (r.val + 1) r.isLt) (S.view r ω) q <
      δ * S.fiberProb r (S.prefixCache δ ω (r.val + 1) r.isLt) (S.view r ω) := by
  let E := S.prefixCache δ ω (r.val + 1) r.isLt
  have hhalted := learnerPhaseLoop_halted (S.heavyPick δ r (S.view r ω)) (S.oracle ω)
    (Fintype.card Query) (S.prefixCache δ ω r.val (Nat.le_of_lt r.isLt)) (Nat.sub_le _ _)
  have hnone : E q = none := by simpa [E, cacheDom, Option.isSome_iff_ne_none] using hq
  by_contra hge
  push Not at hge
  have hex : ∃ q' : Query, E q' = none ∧
      δ * S.fiberProb r E (S.view r ω) ≤ S.fiberQueryProb r E (S.view r ω) q' :=
    ⟨q, hnone, hge⟩
  have hpick : S.heavyPick δ r (S.view r ω) E = some (Classical.choose hex) := by
    unfold heavyPick
    simp [hex]
  exact hhalted (Classical.choose hex) hpick (Classical.choose_spec hex).1

end HeavyQuerySpec

end Cslib.Crypto.BlackBoxSeparation
