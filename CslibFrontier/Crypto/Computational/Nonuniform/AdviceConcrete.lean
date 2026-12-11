/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Nonuniform.Advice
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Game.StageControl
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen

/-!
# Concrete security, finite-control PPT equivalences, and separations for advised adversaries

Provides finite-resource (`Game.IndistinguishableWithin`, `Game.SuccWithin`) empty-advice bridges,
finite-control (`StageControlBudget`) halting-time budget equivalences for
`Cslib.Crypto.encAdvisedInput`, and sharp computable advice separations for `Cslib.Crypto`:

* **Empty-advice `{Resource}`/`{Within}` bridges** (`ParameterBlindAdversary`, `WithinNilAdvice`,
  `indistinguishableWithin_iff_nilAdvice`, `succWithin_iff_nilAdvice`): equate uniform word-game
  adversaries with empty-advice adversaries (`advice = []`) over arbitrary `{Resource}` and
  `{Within}` predicates, alongside the asymptotic `IsPPT` ↔ `IsPPTOn encAdvisedInput` equivalence
  (`gameIndistinguishable_isPPT_iff_nilAdvice`).
* **Finite-control PPT-budget equivalences** (`WithinControlAdviceTimeUpTo`,
  `WithinControlAdviceTimeUpTo.mono`, `not_withinControlAdviceTimeUpTo_zero_states`,
  `isPPTOn_encAdvisedInput_iff_exists_polyBounded_computesInControlTimeOn`,
  `exists_withinControlAdviceTimeUpTo_of_isPPTOn`,
  `indistinguishableWithAdvice_of_controlTimeBounded_upTo`,
  `inversionHardWithAdvice_of_controlTimeBounded_upTo`): characterize `IsPPTOn encAdvisedInput` by
  constant-dimension finite-control (`ComputesInControlTimeOn`) halting realizations and bridge
  `WithinControlAdviceTimeUpTo` budgets to `IndistinguishableWithAdvice` and
  `InversionHardWithAdvice`.
* **Sharp computable advice separations (`= 1`, `1 - 2 ^ (-len)`, `≤ 1 / k` vs `= 0`)**
  (`adviceEchoAdversary`, `adviceEqDistinguisher`, `hiddenPointGame`,
  `succProbability_hiddenPoint_withAdvice`, `succProbability_hiddenPoint_nilAdvice_eq_zero`,
  `advantage_pure_withAdvice`, `advantage_pure_nilAdvice_eq_zero`,
  `succProbability_uniformList_adviceEqDistinguisher`, `advantage_uniformList_withAdvice`,
  `advantage_uniformList_nilAdvice_eq_zero`, `parameterBlind_sum_succProbability_nilAdvice_le_one`,
  `exists_succProbability_le_inv_parameterBlind_nilAdvice`): with `advice = target`, `0`-coin
  advised adversaries achieve exact success/advantage `= 1` (or `1 - ((2 : ℝ≥0) ^ len)⁻¹` against
  `BitString.uniformList len`), whereas empty advice (`advice = []`) achieves `0` on those
  witnesses and every parameter-blind `ParameterBlindAdversary` satisfies `∑ i : Fin k, succ ≤ 1`
  (hence `≤ (k : ℝ≥0)⁻¹` on some index `i : Fin k`). Combine the `= 1` / `1 - 2 ^ (-len)` bounds
  with `Game.SuccWithin.not_of_lt` and `Game.IndistinguishableWithin.not_of_lt` to refute finite
  resource bounds.

## Cost models and scope

* `WithinControlAdviceTimeUpTo` uses `ComputesInControlTimeOn encAdvisedInput` with explicit tape
  and control-state bounds `(b.tapes, b.states)` via `StageControlBudget`, avoiding the unbounded
  description-size collapse (`#5285`) of transition-count-only halting predicates
  (`Game.WithinTimeUpTo`). As in `Game.WithinControlTimeUpTo`, error bounds `ε n b` may depend on
  `(b.tapes, b.states, b.steps)` while asymptotic recovery checks negligibility along uniform
  `StageControlBudget.IsPolynomial` schedules with fixed machine dimensions.

## References

All finite-resource predicates, adapters, concrete-to-asymptotic bridges, and finite advice
separations in this module are original library infrastructure building on finite-control budgets
(`CslibFrontier.Crypto.Game.StageControl`) and the asymptotic non-uniform notions of:

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 7.
* [O. Goldreich,
  *Foundations of Cryptography (Fragments of a Book – Version 2.03)*][Goldreich1998Fragments],
  Section 1.3.3 (pp. 18–20), Definition 2.2.1 (p. 29), Definition 2.2.6 (p. 36), Definition 3.2.2
  (p. 78), Definition 3.3.2 (p. 85), and Chapter 3, Exercise 8 (p. 121).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 3.1, 3.11, and 4.1.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Empty-advice predicates and resource-polymorphic `{Resource}`/`{Within}` bridges -/

/-- Parameter-blind advised programs: behavior depends only on `(adv, word)`, never on `n`. -/
@[expose] def ParameterBlindAdversary {β : Type}
    (adversary : (ℕ × List Bool) × List Bool → ProbComp β) : Prop :=
  ∀ n₁ n₂ adv word, adversary ((n₁, adv), word) = adversary ((n₂, adv), word)

/-- Lift a uniform resource predicate to advised adversaries evaluated on empty advice `[]`. -/
@[expose] def WithinNilAdvice {β : Type} {Resource : Type*}
    (WithinUnif : ℕ → Resource → (ℕ → List Bool → ProbComp β) → Prop)
    (n : ℕ) (r : Resource) (adversary : (ℕ × List Bool) × List Bool → ProbComp β) : Prop :=
  WithinUnif n r (fun n word => adversary ((n, []), word))

/-- **Uniform vs empty-advice equivalence (`Game.IndistinguishableWithin`)** over arbitrary
`{Resource : Type*}`, `{WithinUnif}`, and game families `game1`, `game2`. -/
theorem indistinguishableWithin_iff_nilAdvice {β : Type} {Resource : Type*}
    (game1 game2 : (ℕ → List Bool → ProbComp β) → ℕ → Game)
    (WithinUnif : ℕ → Resource → (ℕ → List Bool → ProbComp β) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.IndistinguishableWithin game1 game2 WithinUnif ε ↔
      Game.IndistinguishableWithin
        (fun a n => game1 (fun n word => a ((n, []), word)) n)
        (fun a n => game2 (fun n word => a ((n, []), word)) n)
        (WithinNilAdvice WithinUnif) ε :=
  ⟨fun h n r _ hw => h n r _ hw,
   fun h n r u hw => h n r (fun ((n, _), word) => u n word) hw⟩

/-- **Uniform vs empty-advice equivalence (`Game.SuccWithin`)** over arbitrary
`{Resource : Type*}`, `{WithinUnif}`, and one-sided game family `game`. -/
theorem succWithin_iff_nilAdvice {β : Type} {Resource : Type*}
    (game : (ℕ → List Bool → ProbComp β) → ℕ → Game)
    (WithinUnif : ℕ → Resource → (ℕ → List Bool → ProbComp β) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin game WithinUnif ε ↔
      Game.SuccWithin
        (fun a n => game (fun n word => a ((n, []), word)) n)
        (WithinNilAdvice WithinUnif) ε := by
  rw [← Game.indistinguishableWithin_pure_false_iff,
    ← Game.indistinguishableWithin_pure_false_iff]
  exact indistinguishableWithin_iff_nilAdvice game (fun _ _ => PMF.pure false) WithinUnif ε

/-! ### Finite-control PPT-budget equivalences and asymptotic bridges -/

/-- Concrete finite-control and halting-step admissibility for an advised adversary
`adversary : (ℕ × List Bool) × List Bool → ProbComp β` on all advice strings `adv` with
`adv.length ≤ advLen n` and challenge words `word` with `word.length ≤ wordLen n`.
Explicitly tracks work-tape count `b.tapes`, control-state cardinality `b.states`, and step cap
`b.steps` via `ComputesInControlTimeOn encAdvisedInput`, separating machine description size from
step budgets under `StageControlBudget`. -/
@[expose] def WithinControlAdviceTimeUpTo {β : Type} (output : β ↪ List Bool)
    (advLen wordLen : ℕ → ℕ) (n : ℕ) (b : StageControlBudget)
    (adversary : (ℕ × List Bool) × List Bool → ProbComp β) : Prop :=
  ∃ T₀ : (ℕ × List Bool) × List Bool → ℕ,
    (∀ adv word, adv.length ≤ advLen n → word.length ≤ wordLen n →
      T₀ ((n, adv), word) ≤ b.steps) ∧
    ComputesInControlTimeOn encAdvisedInput output b.tapes b.states T₀ adversary

/-- Enlarging the `StageControlBudget` componentwise preserves `WithinControlAdviceTimeUpTo`. -/
theorem WithinControlAdviceTimeUpTo.mono {β : Type} {output : β ↪ List Bool}
    {advLen wordLen : ℕ → ℕ} {n : ℕ} {b₁ b₂ : StageControlBudget}
    {adversary : (ℕ × List Bool) × List Bool → ProbComp β}
    (h : WithinControlAdviceTimeUpTo output advLen wordLen n b₁ adversary) (hle : b₁.Le b₂) :
    WithinControlAdviceTimeUpTo output advLen wordLen n b₂ adversary := by
  rcases h with ⟨T₀, hsteps, hctrl⟩
  exact ⟨T₀, fun adv word ha hw => (hsteps adv word ha hw).trans hle.2.2,
    hctrl.mono hle.1 hle.2.1 fun _ => le_rfl⟩

/-- Zero control states cannot satisfy `WithinControlAdviceTimeUpTo`. -/
theorem not_withinControlAdviceTimeUpTo_zero_states {β : Type} {output : β ↪ List Bool}
    {advLen wordLen : ℕ → ℕ} {n tapes steps : ℕ}
    {adversary : (ℕ × List Bool) × List Bool → ProbComp β} :
    ¬ WithinControlAdviceTimeUpTo output advLen wordLen n ⟨tapes, 0, steps⟩ adversary := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- **Advised finite-control PPT equivalence**: `IsPPTOn encAdvisedInput output adversary` holds if
and only if `adversary` has a constant-`(tapes, states)` halting realization
`ComputesInControlTimeOn encAdvisedInput` under a schedule polynomially bounded in
`n + adv.length + word.length`. -/
theorem isPPTOn_encAdvisedInput_iff_exists_polyBounded_computesInControlTimeOn {β : Type}
    {output : β ↪ List Bool} {adversary : (ℕ × List Bool) × List Bool → ProbComp β} :
    IsPPTOn encAdvisedInput output adversary ↔
      ∃ tapes states : ℕ, ∃ t : ℕ → ℕ → ℕ → ℕ,
        PolyBounded (fun ((n, k), m) => n + k + m) (fun ((n, k), m) => t n k m) ∧
        ComputesInControlTimeOn encAdvisedInput output tapes states
          (fun ((n, adv), word) => t n adv.length word.length) adversary := by
  constructor
  · intro h
    obtain ⟨tapes, states, c, d, -, -, hc⟩ :=
      ControlTime.exists_computesInControlTimeOn_of_isPPTOn h
    refine ⟨tapes, states, fun n k m => c * 4 ^ d * (n + k + m + 1) ^ d,
      PolyBounded.of_forall_le (c * 4 ^ d) d (fun _ => le_rfl),
      hc.mono le_rfl le_rfl fun ((n, adv), word) => ?_⟩
    have hsize : (encAdvisedInput ((n, adv), word)).length + 1 ≤
        4 * (n + adv.length + word.length + 1) := by
      enc_len
    calc ControlTime.gluePoly c d (encAdvisedInput ((n, adv), word)).length
        = c * ((encAdvisedInput ((n, adv), word)).length + 1) ^ d := rfl
      _ ≤ c * (4 * (n + adv.length + word.length + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize d)
      _ = c * 4 ^ d * (n + adv.length + word.length + 1) ^ d := by
        rw [Nat.mul_pow, ← Nat.mul_assoc]
  · rintro ⟨_, _, t, ht, hcomp⟩
    exact hcomp.computesInTimeOn.isPPTOn (by growth_poly)

/-- Extract a `StageControlBudget.IsPolynomial` schedule realizing `WithinControlAdviceTimeUpTo`
from an `IsPPTOn encAdvisedInput` program whenever `advLen` and `wordLen` are polynomially
bounded. -/
theorem exists_withinControlAdviceTimeUpTo_of_isPPTOn {β : Type} {output : β ↪ List Bool}
    {adversary : (ℕ × List Bool) × List Bool → ProbComp β}
    (h : IsPPTOn encAdvisedInput output adversary)
    {advLen wordLen : ℕ → ℕ}
    (hadv : PolynomiallyBounded advLen) (hword : PolynomiallyBounded wordLen) :
    ∃ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget ∧
      ∀ n, WithinControlAdviceTimeUpTo output advLen wordLen n (budget n) adversary := by
  obtain ⟨tapes, states, t, ht, hcomp⟩ :=
    isPPTOn_encAdvisedInput_iff_exists_polyBounded_computesInControlTimeOn.mp h
  obtain ⟨c, d, hle⟩ := ht.exists_le
  let B : ℕ → ℕ := fun n => c * (n + advLen n + wordLen n + 1) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul
      ((((PolynomiallyBounded.id.add hadv).add hword).add (.const 1)).pow d)
  refine ⟨fun n => ⟨tapes, states, B n⟩, ⟨fun _ => rfl, fun _ => rfl, hB⟩,
    fun n => ⟨fun ((m, adv), word) => t m adv.length word.length, fun adv word ha hw => ?_, hcomp⟩⟩
  have hle' := hle ((n, adv.length), word.length)
  dsimp only at hle'
  exact hle'.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

/-- **General game-level PPT equivalence at empty advice**, lifting uniform adversaries via
`IsPPT.dropAdvice` and specializing advised adversaries via `IsPPTOn.nilAdvice`. -/
theorem gameIndistinguishable_isPPT_iff_nilAdvice {β : Type} {output : β ↪ List Bool}
    (game1 game2 : (ℕ → List Bool → ProbComp β) → ℕ → Game) :
    Game.Indistinguishable game1 game2 (IsPPT output) ↔
      Game.Indistinguishable
        (fun a n => game1 (fun n word => a ((n, []), word)) n)
        (fun a n => game2 (fun n word => a ((n, []), word)) n)
        (IsPPTOn encAdvisedInput output) :=
  ⟨fun h a ha => h (fun n word => a ((n, []), word)) ha.nilAdvice,
   fun h u hu => h (fun input : (ℕ × List Bool) × List Bool => u input.1.1 input.2) hu.dropAdvice⟩

/-- **Concrete `(WithinControlAdviceTimeUpTo, ε)` security implies `IndistinguishableWithAdvice`**,
for any polynomially bounded advice family `advice` and challenge-length bound `auxLen` when `ε` is
negligible along every `StageControlBudget.IsPolynomial` schedule. -/
theorem indistinguishableWithAdvice_of_controlTimeBounded_upTo
    {advice : ℕ → List Bool} (hadvice : PolynomiallyBounded (fun n => (advice n).length))
    {auxLen : ℕ → ℕ} (haux : PolynomiallyBounded auxLen)
    {X Y : ℕ → PMF (List Bool)} {ε : ℕ → StageControlBudget → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun a n => distinguishingGame (X n) (fun word => a ((n, advice n), word)))
      (fun a n => distinguishingGame (Y n) (fun word => a ((n, advice n), word)))
      (WithinControlAdviceTimeUpTo encBool (fun n => (advice n).length) auxLen) ε)
    (hneg : ∀ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    IndistinguishableWithAdvice advice X Y :=
  Game.IndistinguishableWithin.indistinguishable StageControlBudget.IsPolynomial h
    (fun _ ha =>
      let ⟨budget, hpoly, hw⟩ := exists_withinControlAdviceTimeUpTo_of_isPPTOn ha hadvice haux
      ⟨budget, hpoly, Filter.Eventually.of_forall hw⟩)
    hneg

/-- **Concrete one-sided `Game.SuccWithin` inversion security under `WithinControlAdviceTimeUpTo`
implies `InversionHardWithAdvice`** when `ε` is negligible along every
`StageControlBudget.IsPolynomial` schedule. -/
theorem inversionHardWithAdvice_of_controlTimeBounded_upTo
    {f : List Bool → List Bool} {advice : ℕ → List Bool}
    (hadvice : PolynomiallyBounded (fun n => (advice n).length))
    {auxLen : ℕ → ℕ} (haux : PolynomiallyBounded auxLen)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (h : Game.SuccWithin
      (fun a n => ProbComp.eval (inversionGame f (fun n word => a ((n, advice n), word)) n))
      (WithinControlAdviceTimeUpTo encBits (fun n => (advice n).length) auxLen) ε)
    (hneg : ∀ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    InversionHardWithAdvice f advice := by
  refine .of_inversion_negligible fun a ha => ?_
  obtain ⟨budget, hpoly, hwithin⟩ := exists_withinControlAdviceTimeUpTo_of_isPPTOn ha hadvice haux
  exact negligible_of_le (hneg budget hpoly) fun n => h n (budget n) a (hwithin n)

/-! ### Sharp computable advice separations (`= 1`, `1 - 2 ^ (-len)`, `≤ 1 / k` vs `= 0`) -/

/-- Deterministic `0`-coin search adversary echoing its advice string `adv`. -/
@[expose] def adviceEchoAdversary : (ℕ × List Bool) × List Bool → ProbComp (List Bool) :=
  fun ((_, adv), _) => pure adv

/-- Deterministic `0`-coin distinguisher accepting iff the sample word equals the advice word. -/
@[expose] def adviceEqDistinguisher : (ℕ × List Bool) × List Bool → ProbComp Bool :=
  fun ((_, adv), word) => pure (decide (word = adv))

/-- Hidden-point search game: run `adversary n []` and accept iff its output equals `target n`.
-/
@[expose] def hiddenPointGame (target : ℕ → List Bool)
    (adversary : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : ProbComp Bool := do
  let guess ← adversary n []
  pure (decide (guess = target n))

/-- With `advice = target`, `adviceEchoAdversary` wins `hiddenPointGame target` with probability
`= 1`. Combine with `Game.SuccWithin.not_of_lt` to refute any finite bound `< 1` whose `{Within}`
admits `adviceEchoAdversary`. -/
theorem succProbability_hiddenPoint_withAdvice (target : ℕ → List Bool) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (hiddenPointGame target
        (fun n word => adviceEchoAdversary ((n, target n), word)) n)) = 1 := by
  simp [hiddenPointGame, adviceEchoAdversary, Game.succProbability]

/-- With empty advice `[]`, `adviceEchoAdversary` wins `hiddenPointGame target` with probability
`= 0` whenever `target n ≠ []`. -/
theorem succProbability_hiddenPoint_nilAdvice_eq_zero {target : ℕ → List Bool} {n : ℕ}
    (hne : target n ≠ []) :
    Game.succProbability (ProbComp.eval
      (hiddenPointGame target (fun n word => adviceEchoAdversary ((n, []), word)) n)) = 0 := by
  have hne' : ([] : List Bool) ≠ target n := hne.symm
  simp [hiddenPointGame, adviceEchoAdversary, hne', Game.succProbability]

/-- With `advice = target`, `adviceEqDistinguisher` separates `PMF.pure (target n)` from
`PMF.pure (alt n)` with exact advantage `= 1` whenever `target n ≠ alt n`. Combine with
`Game.IndistinguishableWithin.not_of_lt` to refute finite bounds `< 1`. -/
theorem advantage_pure_withAdvice {target alt : ℕ → List Bool} {n : ℕ}
    (hne : target n ≠ alt n) :
    Game.advantage
      (distinguishingGame (PMF.pure (target n))
        (fun word => adviceEqDistinguisher ((n, target n), word)))
      (distinguishingGame (PMF.pure (alt n))
        (fun word => adviceEqDistinguisher ((n, target n), word))) = 1 := by
  have hne' : alt n ≠ target n := hne.symm
  have hreal : distinguishingGame (PMF.pure (target n))
      (fun word => adviceEqDistinguisher ((n, target n), word)) = PMF.pure true := by
    simp [distinguishingGame_eq_bind, adviceEqDistinguisher]
  have hideal : distinguishingGame (PMF.pure (alt n))
      (fun word => adviceEqDistinguisher ((n, target n), word)) = PMF.pure false := by
    simp [distinguishingGame_eq_bind, adviceEqDistinguisher, hne']
  rw [hreal, hideal]
  simp [Game.advantage, Game.succProbability]

/-- With empty advice `[]`, `adviceEqDistinguisher` has exact advantage `= 0` between
`PMF.pure (target n)` and `PMF.pure (alt n)` whenever both words are nonempty. -/
theorem advantage_pure_nilAdvice_eq_zero {target alt : ℕ → List Bool} {n : ℕ}
    (ht : target n ≠ []) (ha : alt n ≠ []) :
    Game.advantage
      (distinguishingGame (PMF.pure (target n))
        (fun word => adviceEqDistinguisher ((n, []), word)))
      (distinguishingGame (PMF.pure (alt n))
        (fun word => adviceEqDistinguisher ((n, []), word))) = 0 := by
  simp [distinguishingGame_eq_bind, adviceEqDistinguisher, ht, ha]

/-- When `adv.length = len`, `adviceEqDistinguisher ((n, adv), ·)` accepts
`BitString.uniformList len` with exact probability `((2 : ℝ≥0) ^ len)⁻¹`. -/
theorem succProbability_uniformList_adviceEqDistinguisher {adv : List Bool} {len : ℕ}
    (n : ℕ) (hlen : adv.length = len) :
    Game.succProbability
      (distinguishingGame (BitString.uniformList len)
        (fun word => adviceEqDistinguisher ((n, adv), word))) =
      ((2 : ℝ≥0) ^ len)⁻¹ := by
  have hmem : adv = List.ofFn (BitString.ofList len adv) := (BitString.ofFn_ofList hlen).symm
  have htrue : distinguishingGame (BitString.uniformList len)
      (fun word => adviceEqDistinguisher ((n, adv), word)) true = ((2 : ℝ≥0∞) ^ len)⁻¹ := by
    rw [distinguishingGame_eq_bind]
    simp only [adviceEqDistinguisher, BitString.uniformList, pmf_norm, PMF.bind_apply,
      PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [tsum_eq_single (BitString.ofList len adv)]
    · simp [← hmem]
    · intro x hx
      have hne : List.ofFn x ≠ adv := fun heq => hx (by rw [← heq, BitString.ofList_ofFn])
      simp [hne]
  ennreal_to_nnreal [Game.succProbability] using htrue

/-- With `advice = target` of length `len n`, `adviceEqDistinguisher` separates
`PMF.pure (target n)` from `BitString.uniformList (len n)` with exact advantage
`1 - ((2 : ℝ≥0) ^ len n)⁻¹`. Combine with `Game.IndistinguishableWithin.not_of_lt` to refute
finite bounds `< 1 - ((2 : ℝ≥0) ^ len n)⁻¹`. -/
theorem advantage_uniformList_withAdvice {target : ℕ → List Bool} {len : ℕ → ℕ} {n : ℕ}
    (hlen : (target n).length = len n) :
    Game.advantage
      (distinguishingGame (PMF.pure (target n))
        (fun word => adviceEqDistinguisher ((n, target n), word)))
      (distinguishingGame (BitString.uniformList (len n))
        (fun word => adviceEqDistinguisher ((n, target n), word))) =
      1 - ((2 : ℝ≥0) ^ len n)⁻¹ := by
  have hreal : distinguishingGame (PMF.pure (target n))
      (fun word => adviceEqDistinguisher ((n, target n), word)) = PMF.pure true := by
    simp [distinguishingGame_eq_bind, adviceEqDistinguisher]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact congrArg (1 - ·) (succProbability_uniformList_adviceEqDistinguisher n hlen)

/-- With empty advice `[]`, `adviceEqDistinguisher` has exact advantage `= 0` between
`PMF.pure (target n)` and `BitString.uniformList (len n)` whenever `target n ≠ []` and
`0 < len n`. -/
theorem advantage_uniformList_nilAdvice_eq_zero {target : ℕ → List Bool} {len : ℕ → ℕ} {n : ℕ}
    (ht : target n ≠ []) (hpos : 0 < len n) :
    Game.advantage
      (distinguishingGame (PMF.pure (target n))
        (fun word => adviceEqDistinguisher ((n, []), word)))
      (distinguishingGame (BitString.uniformList (len n))
        (fun word => adviceEqDistinguisher ((n, []), word))) = 0 := by
  have hreal : distinguishingGame (PMF.pure (target n))
      (fun word => adviceEqDistinguisher ((n, []), word)) = PMF.pure false := by
    simp [distinguishingGame_eq_bind, adviceEqDistinguisher, ht]
  have hideal : distinguishingGame (BitString.uniformList (len n))
      (fun word => adviceEqDistinguisher ((n, []), word)) = PMF.pure false := by
    simp only [distinguishingGame_eq_bind, adviceEqDistinguisher, ProbComp.eval_pure]
    have hconst : (BitString.uniformList (len n)).map (fun word => decide (word = [])) =
        (BitString.uniformList (len n)).map (Function.const _ false) := by
      refine Probability.PMF.map_congr_on_support _ _ _ fun word hword => ?_
      obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hword
      have hne : List.ofFn v ≠ [] := fun heq => by
        have hlen : (List.ofFn v).length = 0 := by rw [heq]; rfl
        simp at hlen
        omega
      simp [hne]
    change (BitString.uniformList (len n)).map (fun word => decide (word = [])) = PMF.pure false
    rw [hconst, PMF.map_const]
  rw [hreal, hideal, Game.advantage_self]

/-- **Universal empty-advice multi-target impossibility**: every parameter-blind
`ParameterBlindAdversary` evaluated with empty advice `[]` satisfies `∑ i : Fin k, succ_i ≤ 1` over
any `k` pairwise-distinct targets `target : ℕ → List Bool`. -/
theorem parameterBlind_sum_succProbability_nilAdvice_le_one {k : ℕ}
    {target : ℕ → List Bool} (hdisj : ∀ i j : Fin k, i ≠ j → target i.val ≠ target j.val)
    {adversary : (ℕ × List Bool) × List Bool → ProbComp (List Bool)}
    (hblind : ParameterBlindAdversary adversary) :
    ∑ i : Fin k, Game.succProbability (ProbComp.eval
      (hiddenPointGame target (fun n word => adversary ((n, []), word)) i.val)) ≤ 1 := by
  let p : PMF (List Bool) := ProbComp.eval (adversary ((0, []), []))
  have hterm : ∀ i : Fin k,
      ((Game.succProbability (ProbComp.eval
        (hiddenPointGame target (fun n word => adversary ((n, []), word)) i.val)) : ℝ≥0) :
          ℝ≥0∞) = p (target i.val) := fun i => by
    have heq : adversary ((i.val, []), []) = adversary ((0, []), []) := hblind i.val 0 [] []
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    simp only [hiddenPointGame, pmf_norm, heq, PMF.bind_apply, PMF.pure_apply, p]
    rw [tsum_eq_single (target i.val)]
    · simp
    · intro g hg
      have hne : (decide (g = target i.val)) = false := decide_eq_false hg
      simp [hne]
  have hinj : Function.Injective (fun i : Fin k => target i.val) := fun i j hij =>
    by_contra fun hne => hdisj i j hne hij
  have hle_enn : (∑ i : Fin k, ((Game.succProbability (ProbComp.eval
      (hiddenPointGame target (fun n word => adversary ((n, []), word)) i.val)) : ℝ≥0) :
        ℝ≥0∞)) ≤ 1 := by
    simp_rw [hterm]
    calc ∑ i : Fin k, p (target i.val)
        = ∑ w ∈ Finset.image (fun i : Fin k => target i.val) Finset.univ, p w := by
          rw [Finset.sum_image fun a _ b _ h => hinj h]
      _ ≤ ∑' g : List Bool, p g := sum_le_tsum _
      _ = 1 := p.tsum_coe
  exact_mod_cast hle_enn

/-- **Empty-advice Pigeonhole Bound vs `= 1` Advice**: for `0 < k` pairwise-distinct targets
`target`, every parameter-blind `ParameterBlindAdversary` evaluated with empty advice `[]` succeeds
with probability at most `(k : ℝ≥0)⁻¹` on at least one `i : Fin k` (whereas `advice = target`
achieves `= 1` on every `i : Fin k` via `succProbability_hiddenPoint_withAdvice`). -/
theorem exists_succProbability_le_inv_parameterBlind_nilAdvice {k : ℕ} (hk : 0 < k)
    {target : ℕ → List Bool} (hdisj : ∀ i j : Fin k, i ≠ j → target i.val ≠ target j.val)
    {adversary : (ℕ × List Bool) × List Bool → ProbComp (List Bool)}
    (hblind : ParameterBlindAdversary adversary) :
    ∃ i : Fin k, Game.succProbability (ProbComp.eval
      (hiddenPointGame target (fun n word => adversary ((n, []), word)) i.val)) ≤ (k : ℝ≥0)⁻¹ := by
  by_contra hlt
  push Not at hlt
  have hsum_gt : (1 : ℝ≥0) < ∑ i : Fin k, Game.succProbability (ProbComp.eval
      (hiddenPointGame target (fun n word => adversary ((n, []), word)) i.val)) := by
    have hconst : (1 : ℝ≥0) = ∑ _i : Fin k, (k : ℝ≥0)⁻¹ := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk.ne']
    rw [hconst]
    exact Finset.sum_lt_sum (fun i _ => (hlt i).le) ⟨⟨0, hk⟩, Finset.mem_univ _, hlt ⟨0, hk⟩⟩
  exact not_le_of_gt hsum_gt (parameterBlind_sum_succProbability_nilAdvice_le_one hdisj hblind)

end Cslib.Crypto
