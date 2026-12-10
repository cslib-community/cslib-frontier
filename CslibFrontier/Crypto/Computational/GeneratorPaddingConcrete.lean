/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GeneratorPadding
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security, coin budgets, and separations for padded generators

Provides concrete finite-parameter and resource-indexed (`Game.IndistinguishableWithin`) guarantees,
uniform/advised/nonuniform asymptotic lifts, and sharp hypothesis-necessity separations for
`Cslib.Crypto.GeneratorPadding.generate` and `Cslib.Crypto.GeneratorPadding.test`:

* **Statistical `CloseTo` lifts** (`closeTo_ideal_padding`, `closeTo_generate_of_closeTo`,
  `indistinguishableWithin_level_of_closeTo`, `indistinguishableWithin_of_closeTo`): whenever
  `seedBits ≤ commonBits` and `seedBits < outputBits`, `ε`-closeness of a raw distribution (or of
  `(uniformList seedBits).map generator`) to `uniformList outputBits` lifts directly to
  `Game.IndistinguishableWithin` over arbitrary `{Resource} {Within}` via
  `GeneratorPadding.generate_distribution` and `GeneratorPadding.ideal_distribution`.
* **Exact coin-sampling & query budgets** (`isCostBounded_test_iff`, `isQueryBounded_test_iff`,
  `isCostBounded_test`, `isQueryBounded_test`, `queriesSatisfy_test_binary`, `WithinCoinCost`,
  `WithinCoinQueries`, `withinCoinCost_test`, `withinCoinQueries_test`): exact `↔` characterization
  and forward bounds showing `GeneratorPadding.test seedBits commonBits adversary word` charges
  `(commonBits - seedBits) * cost 1` padding-coin draws plus the adversary's coin budget on the
  padded word.
* **Concrete reductions & asymptotic bridges** (`advantage_distinguishingGame_eq`,
  `indistinguishableWithin_level_of_reduction`, `indistinguishableWithin_generate_of_reduction`,
  `indistinguishableWithin_withinCoinCost`, `indistinguishableWithin_withinCoinQueries`,
  `indistinguishableWithAdvice`, `indistinguishable`, `nonuniformlyIndistinguishable`,
  `indistinguishable_prg_padding`): caller-supplied conditional `{Within}` transfers, explicit
  `WithinCoinCost` / `WithinCoinQueries` concrete transfers, and asymptotic lifts via
  `GeneratorPadding.isPPTOn_test` (including direct padding of a `PseudorandomGenerator`).
* **Sharp hypothesis separations (`= 1` & `< 1`)** (`lengthCheckTest`,
  `lengthCheckDistinguisher`, `headFalseTest`, `headFalseDistinguisher`, `eqWordTest`,
  `eqDistinguisher`, `exactLengthOrEmpty`, `headFalseGenerator`, `constFalseGenerator`):
  1. **Necessity of `seedBits ≤ commonBits` (`= 1` break):** for any `rawGen`,
     `exactLengthOrEmpty seedBits rawGen` preserves raw `(uniformList seedBits).map rawGen` laws
     and `Game.IndistinguishableWithin` security with `0` overhead, yet when
     `commonBits < seedBits`, `lengthCheckTest (commonBits + 1)` achieves exact advantage `= 1`,
     refuting `Game.IndistinguishableWithin` for every `ε < 1`.
  2. **Necessity of `seedBits < outputBits` (`= 1` break):** even when `seedBits ≤ commonBits` and
     the raw generator `id` is `0`-uniform (`outputBits = seedBits`), `ideal_distribution` fails
     and `lengthCheckTest (commonBits + 1)` achieves exact advantage `= 1`.
  3. **Tight `1 / 2` & `1 - 2 ^ (-(commonBits + 1))` insecure regimes:** when both
     `seedBits ≤ commonBits` and `seedBits < outputBits` hold, `headFalseGenerator` is tightly
     `1 / 2`-close to `uniformList (seedBits + 1)` (`closeTo_headFalseGenerator`) and achieves exact
     advantage `= 1 / 2`, while `constFalseGenerator` achieves exact advantage
     `= 1 - ((2 : ℝ≥0) ^ (commonBits + 1))⁻¹`.

## Cost models and scope

* **Conditional concrete reductions (`#4088`, `#5285`, `#5293`):**
  `indistinguishableWithin_level_of_reduction` and `indistinguishableWithin_generate_of_reduction`
  are conditional algebraic concrete transfers over caller-supplied `{RawWithin, TargetWithin}`,
  `mapRes`, and `hwithin`, rather than standalone computational reductions, because they do not
  prove encoded TM / circuit runtimes or description-size bounds (`#5285`). Uniform, advised, and
  nonuniform strict-PPT asymptotic security is proved in `indistinguishableWithAdvice`,
  `indistinguishable`, and `nonuniformlyIndistinguishable` via `GeneratorPadding.isPPTOn_test`.
  Subject to `#5285`, do not instantiate `{Within}` for computational hardness with `IsPPT` /
  `IsOraclePPT` or unbounded control-size predicates (`Game.WithinTime`); `WithinCoinCost` /
  `WithinCoinQueries` bound only `ProbComp` random-coin draws (`0`-coin breaks use `budget = 0`).

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Chapter 3.
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006][Holenstein2006], Section 5, final proof of Theorem 1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023].
-/

public section

namespace Cslib.Crypto.GeneratorPadding

open Probability BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Statistical `CloseTo` lifts over arbitrary `{Within}` -/

/-- Statistical `ε`-closeness of an arbitrary raw word distribution `raw` to
`uniformList outputBits` is preserved by uniform suffix padding whenever `seedBits < outputBits`
(including `ε = 0` when `raw = uniformList outputBits`). -/
theorem closeTo_ideal_padding (seedBits outputBits commonBits : ℕ) (raw : PMF (List Bool))
    {ε : ℝ≥0∞} (hexpands : seedBits < outputBits)
    (hclose : CloseTo raw (uniformList outputBits) ε) :
    CloseTo
      (raw.bind fun word =>
        (uniformList (commonBits - seedBits)).map
          (fun padding => (word ++ padding).take (commonBits + 1)))
      (uniformList (commonBits + 1)) ε := by
  let mix : List Bool → PMF (List Bool) := fun word =>
    (uniformList (commonBits - seedBits)).map
      (fun padding => (word ++ padding).take (commonBits + 1))
  rw [← ideal_distribution (seedBits := seedBits) (outputBits := outputBits)
    (commonBits := commonBits) hexpands]
  exact hclose.bind_left mix

/-- If `(uniformList seedBits).map generator` is within statistical distance `ε` of
`uniformList outputBits` for `seedBits < outputBits` and `seedBits ≤ commonBits`, then the padded
generator output is within statistical distance `ε` of `uniformList (commonBits + 1)`. -/
theorem closeTo_generate_of_closeTo (seedBits outputBits commonBits : ℕ)
    (generator : List Bool → List Bool) {ε : ℝ≥0∞}
    (hfits : seedBits ≤ commonBits) (hexpands : seedBits < outputBits)
    (hclose : CloseTo ((uniformList seedBits).map generator) (uniformList outputBits) ε) :
    CloseTo ((uniformList commonBits).map (generate seedBits commonBits generator))
      (uniformList (commonBits + 1)) ε := by
  rw [generate_distribution generator hfits]
  exact closeTo_ideal_padding seedBits outputBits commonBits _ hexpands hclose

/-- Single-level statistical `CloseTo` lift to concrete `Game.IndistinguishableWithin` over
arbitrary `{Resource} {Within}` when `seedBits ≤ commonBits` and `seedBits < outputBits`. -/
theorem indistinguishableWithin_level_of_closeTo {Resource : Type*}
    (seedBits outputBits commonBits : ℕ) (generator : List Bool → List Bool)
    (hfits : seedBits ≤ commonBits) (hexpands : seedBits < outputBits)
    (Within : ℕ → Resource → (List Bool → ProbComp Bool) → Prop) {ε : ℝ≥0}
    (hclose : CloseTo ((uniformList seedBits).map generator) (uniformList outputBits) ε) :
    Game.IndistinguishableWithin
      (fun adversary _ => distinguishingGame
        ((uniformList commonBits).map (generate seedBits commonBits generator)) adversary)
      (fun adversary _ => distinguishingGame (uniformList (commonBits + 1)) adversary)
      Within (fun _ _ => ε) := fun _ _ _ _ =>
  Game.advantage_bind_le_of_closeTo
    (closeTo_generate_of_closeTo seedBits outputBits commonBits generator hfits hexpands hclose) _

/-- Family-level statistical `CloseTo` lift to concrete `Game.IndistinguishableWithin` over
arbitrary `{Resource} {Within}` when `seedBits n ≤ commonBits n` and
`seedBits n < outputBits n`. -/
theorem indistinguishableWithin_of_closeTo {Resource : Type*}
    {seedBits outputBits commonBits : ℕ → ℕ} {generator : ℕ → List Bool → List Bool}
    (Within : ℕ → Resource → Distinguisher → Prop)
    (hfits : ∀ n, seedBits n ≤ commonBits n) (hexpands : ∀ n, seedBits n < outputBits n)
    {ε : ℕ → ℝ≥0}
    (hclose : ∀ n, CloseTo ((uniformList (seedBits n)).map (generator n))
      (uniformList (outputBits n)) (ε n)) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (commonBits n)).map
          (generate (seedBits n) (commonBits n) (generator n))) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (commonBits n + 1)) (adversary n))
      Within (fun n _ => ε n) := fun n _ _ _ =>
  Game.advantage_bind_le_of_closeTo
    (closeTo_generate_of_closeTo (seedBits n) (outputBits n) (commonBits n) (generator n)
      (hfits n) (hexpands n) (hclose n)) _

/-! ### Exact coin-sampling cost bounds for `GeneratorPadding.test` -/

/-- **Exact coin-cost characterization for `GeneratorPadding.test`**: `test seedBits commonBits
adversary word` incurs cost at most `k` under `cost` if and only if
`(commonBits - seedBits) * cost 1 ≤ k` and `adversary ((word ++ padding).take (commonBits + 1))`
incurs cost at most `k - (commonBits - seedBits) * cost 1` for every `(commonBits - seedBits)`-bit
`padding`. -/
theorem isCostBounded_test_iff (cost : ℕ → ℕ) (seedBits commonBits : ℕ)
    (adversary : List Bool → ProbComp Bool) (word : List Bool) (k : ℕ) :
    OracleComp.IsCostBounded cost (test seedBits commonBits adversary word) k ↔
      (commonBits - seedBits) * cost 1 ≤ k ∧
        ∀ padding : List Bool, padding.length = commonBits - seedBits →
          OracleComp.IsCostBounded cost (adversary ((word ++ padding).take (commonBits + 1)))
            (k - (commonBits - seedBits) * cost 1) := by
  have hgen : ∀ (m : ℕ) (cont : List Bool → ProbComp Bool) (j : ℕ),
      OracleComp.IsCostBounded cost (BitString.sampleList m >>= cont) j ↔
        m * cost 1 ≤ j ∧
          ∀ s : List Bool, s.length = m → OracleComp.IsCostBounded cost (cont s) (j - m * cost 1) :=
    by
    intro m cont j
    induction m generalizing cont j with
    | zero =>
      simp only [BitString.sampleList, pure_bind, Nat.zero_mul, Nat.zero_le, Nat.sub_zero,
        true_and]
      exact ⟨fun h s hs => by rwa [List.eq_nil_of_length_eq_zero hs], fun h => h [] rfl⟩
    | succ m ih =>
      have hsplit : (BitString.sampleList (m + 1) >>= cont) =
          ProbComp.uniform Bool >>= fun b =>
            BitString.sampleList m >>= fun rest => cont (b :: rest) := by
        simp [BitString.sampleList]
      let e : Fin (Fintype.card Bool - 1 + 1) ≃ Bool :=
        (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin Bool).symm
      have hhead : OracleComp.IsCostBounded cost (ProbComp.uniform Bool >>= fun b =>
          BitString.sampleList m >>= fun rest => cont (b :: rest)) j ↔
          cost 1 ≤ j ∧ ∀ b : Bool, OracleComp.IsCostBounded cost
            (BitString.sampleList m >>= fun rest => cont (b :: rest)) (j - cost 1) := by
        change OracleComp.IsCostBounded cost (PFunctor.FreeM.liftBind (P := ⟨ℕ, unifSpec⟩)
          (Fintype.card Bool - 1) fun i => BitString.sampleList m >>= fun r =>
            cont (e i :: r)) j ↔ _
        rw [OracleComp.IsCostBounded.liftBind_iff]
        have h1 : Fintype.card Bool - 1 = 1 := by simp
        rw [show cost (Fintype.card Bool - 1) = cost 1 by rw [h1]]
        exact and_congr Iff.rfl
          ⟨fun h b => by simpa only [Equiv.apply_symm_apply] using h (e.symm b), fun h i => h _⟩
      rw [hsplit, hhead]
      simp_rw [ih]
      constructor
      · rintro ⟨hj, hrest⟩
        obtain ⟨hm, _⟩ := hrest false
        refine ⟨by rw [Nat.succ_mul]; omega, fun s hs => ?_⟩
        cases s with
        | nil => simp at hs
        | cons b rest =>
          rw [show j - (m + 1) * cost 1 = j - cost 1 - m * cost 1 by
            rw [Nat.succ_mul, Nat.add_comm (m * cost 1), Nat.sub_add_eq]]
          exact (hrest b).2 rest (by simpa using hs)
      · rintro ⟨hm, hs⟩
        refine ⟨le_trans (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _) hm, fun b =>
          ⟨by rw [Nat.succ_mul] at hm; omega, fun rest hrest => ?_⟩⟩
        rw [show j - cost 1 - m * cost 1 = j - (m + 1) * cost 1 by
          rw [Nat.succ_mul, Nat.add_comm (m * cost 1), Nat.sub_add_eq]]
        exact hs (b :: rest) (by simpa using hrest)
  exact hgen (commonBits - seedBits) _ k

/-- **Exact fair-coin query count characterization for `GeneratorPadding.test`**. -/
theorem isQueryBounded_test_iff (seedBits commonBits : ℕ)
    (adversary : List Bool → ProbComp Bool) (word : List Bool) (k : ℕ) :
    (test seedBits commonBits adversary word).IsQueryBounded k ↔
      commonBits - seedBits ≤ k ∧
        ∀ padding : List Bool, padding.length = commonBits - seedBits →
          (adversary ((word ++ padding).take (commonBits + 1))).IsQueryBounded
            (k - (commonBits - seedBits)) := by
  simpa [OracleComp.IsQueryBounded] using
    isCostBounded_test_iff (fun _ => 1) seedBits commonBits adversary word k

/-- If `adversary` incurs coin cost at most `q` on every word, then `GeneratorPadding.test` incurs
coin cost at most `(commonBits - seedBits) * cost 1 + q`. -/
theorem isCostBounded_test (cost : ℕ → ℕ) (seedBits commonBits : ℕ)
    (adversary : List Bool → ProbComp Bool) {q : ℕ}
    (hadversary : ∀ word : List Bool, OracleComp.IsCostBounded cost (adversary word) q)
    (word : List Bool) :
    OracleComp.IsCostBounded cost (test seedBits commonBits adversary word)
      ((commonBits - seedBits) * cost 1 + q) :=
  (BitString.isCostBounded_sampleList cost (commonBits - seedBits)).bind fun _ => hadversary _

/-- If `adversary` makes at most `q` uniform coin draws on every word, then `GeneratorPadding.test`
makes at most `commonBits - seedBits + q` uniform coin draws. -/
theorem isQueryBounded_test (seedBits commonBits : ℕ)
    (adversary : List Bool → ProbComp Bool) {q : ℕ}
    (hadversary : ∀ word : List Bool, (adversary word).IsQueryBounded q) (word : List Bool) :
    (test seedBits commonBits adversary word).IsQueryBounded (commonBits - seedBits + q) := by
  simpa [OracleComp.IsQueryBounded] using
    isCostBounded_test (fun _ => 1) seedBits commonBits adversary hadversary word

/-- If `adversary` uses only binary fair-coin draws (`(· = 1)`), so does `GeneratorPadding.test`. -/
theorem queriesSatisfy_test_binary (seedBits commonBits : ℕ)
    (adversary : List Bool → ProbComp Bool)
    (hadversary : ∀ word : List Bool, OracleComp.QueriesSatisfy (· = 1) (adversary word))
    (word : List Bool) :
    OracleComp.QueriesSatisfy (· = 1) (test seedBits commonBits adversary word) := by
  classical
  have hpad : OracleComp.QueriesSatisfy (· = 1) (BitString.sampleList (commonBits - seedBits)) := by
    refine (BitString.isCostBounded_sampleList (fun q => if q = 1 then 0 else 1)
      (commonBits - seedBits)).of_le fun q => ?_
    by_cases hq : q = 1 <;> simp [hq]
  exact hpad.bind fun _ => hadversary _

/-- Concrete coin-budget admissibility on `Distinguisher`: at security parameter `n`, on every
challenge word, `adversary n word` incurs coin-sampling cost at most `budget` under `cost`.
Like `Game.WithinQueries`, this bounds only `ProbComp` coin draws and leaves deterministic work
unbounded (`#5285`). -/
@[expose] def WithinCoinCost (cost : ℕ → ℕ) (n budget : ℕ)
    (adversary : Distinguisher) : Prop :=
  ∀ word : List Bool, OracleComp.IsCostBounded cost (adversary n word) budget

/-- Concrete fair-coin query admissibility on `Distinguisher`: at security parameter `n`, on every
challenge word, `adversary n word` makes at most `q` uniform coin draws (`#5285`). -/
abbrev WithinCoinQueries : ℕ → ℕ → Distinguisher → Prop :=
  WithinCoinCost (fun _ => 1)

/-- Applying `GeneratorPadding.test` at security parameter `n` adds
`(commonBits n - seedBits n) * cost 1` coin cost to a `WithinCoinCost cost n q` budget. -/
theorem withinCoinCost_test (cost : ℕ → ℕ) (seedBits commonBits : ℕ → ℕ) {n q : ℕ}
    {adversary : Distinguisher} (hadversary : WithinCoinCost cost n q adversary) :
    WithinCoinCost cost n ((commonBits n - seedBits n) * cost 1 + q)
      (fun m word => test (seedBits m) (commonBits m) (adversary m) word) :=
  fun word => isCostBounded_test cost (seedBits n) (commonBits n) (adversary n) hadversary word

/-- Applying `GeneratorPadding.test` at security parameter `n` adds `commonBits n - seedBits n`
fair-coin queries to a `WithinCoinQueries n q` budget. -/
theorem withinCoinQueries_test (seedBits commonBits : ℕ → ℕ) {n q : ℕ}
    {adversary : Distinguisher} (hadversary : WithinCoinQueries n q adversary) :
    WithinCoinQueries n (commonBits n - seedBits n + q)
      (fun m word => test (seedBits m) (commonBits m) (adversary m) word) := by
  simpa only [WithinCoinQueries, mul_one] using
    withinCoinCost_test (fun _ => 1) seedBits commonBits hadversary

/-! ### Conditional reductions, coin-cost transfers, and asymptotic recovery -/

/-- Exact `distinguishingGame` advantage identity relating `GeneratorPadding.generate` and
`GeneratorPadding.test` whenever `seedBits ≤ commonBits` and `seedBits < outputBits`. -/
theorem advantage_distinguishingGame_eq (seedBits outputBits commonBits : ℕ)
    (generator : List Bool → List Bool) (adversary : List Bool → ProbComp Bool)
    (hfits : seedBits ≤ commonBits) (hexpands : seedBits < outputBits) :
    Game.advantage
      (distinguishingGame ((uniformList commonBits).map (generate seedBits commonBits generator))
        adversary)
      (distinguishingGame (uniformList (commonBits + 1)) adversary) =
    Game.advantage
      (distinguishingGame ((uniformList seedBits).map generator)
        (test seedBits commonBits adversary))
      (distinguishingGame (uniformList outputBits)
        (test seedBits commonBits adversary)) := by
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
    advantage_eq generator adversary hfits hexpands

/-- **Per-level conditional `Game.IndistinguishableWithin` transfer (`#4088`, `#5285`, `#5293`)**:
transfers concrete `(RawWithin, ε)` security of a raw generator against single-word tests
`List Bool → ProbComp Bool` to `(TargetWithin, fun n r => ε n (mapRes n r))` security of
`generate`, assuming `seedBits ≤ commonBits`, `seedBits < outputBits`, and caller-supplied
`mapRes` + `hwithin`. Does not bound encoded TM runtime or description size (`#5285`). -/
theorem indistinguishableWithin_level_of_reduction {RawResource TargetResource : Type*}
    (seedBits outputBits commonBits : ℕ) (generator : List Bool → List Bool)
    (hfits : seedBits ≤ commonBits) (hexpands : seedBits < outputBits)
    {RawWithin : ℕ → RawResource → (List Bool → ProbComp Bool) → Prop}
    {TargetWithin : ℕ → TargetResource → (List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → RawResource → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary _ => distinguishingGame ((uniformList seedBits).map generator) adversary)
      (fun adversary _ => distinguishingGame (uniformList outputBits) adversary)
      RawWithin ε)
    (mapRes : ℕ → TargetResource → RawResource)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      RawWithin n (mapRes n r) (test seedBits commonBits adversary)) :
    Game.IndistinguishableWithin
      (fun adversary _ => distinguishingGame
        ((uniformList commonBits).map (generate seedBits commonBits generator)) adversary)
      (fun adversary _ => distinguishingGame (uniformList (commonBits + 1)) adversary)
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  refine (hraw.of_reduction (test seedBits commonBits) mapRes (fun _ _ => 1) (fun _ _ => 0)
    hwithin fun _ _ adversary _ => ?_).mono (fun _ _ => by simp)
  simpa only [one_mul, add_zero] using
    (advantage_distinguishingGame_eq seedBits outputBits commonBits generator adversary
      hfits hexpands).le

/-- **Family-level conditional `Game.IndistinguishableWithin` transfer (`#4088`, `#5285`,
`#5293`)**: given `∀ n, seedBits n ≤ commonBits n`, `∀ n, seedBits n < outputBits n`, and
caller-supplied `mapRes` + `hwithin`, lifts concrete `(RawWithin, ε)` security of `generator` to
`generate`. Subject to `#5285`, computational callers must encode description bounds in `Within`.
-/
theorem indistinguishableWithin_generate_of_reduction {RawResource TargetResource : Type*}
    {seedBits outputBits commonBits : ℕ → ℕ} {generator : ℕ → List Bool → List Bool}
    (hfits : ∀ n, seedBits n ≤ commonBits n) (hexpands : ∀ n, seedBits n < outputBits n)
    {RawWithin : ℕ → RawResource → Distinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → RawResource → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (seedBits n)).map (generator n)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      RawWithin ε)
    (mapRes : ℕ → TargetResource → RawResource)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      RawWithin n (mapRes n r)
        (fun m word => test (seedBits m) (commonBits m) (adversary m) word)) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (commonBits n)).map
          (generate (seedBits n) (commonBits n) (generator n))) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (commonBits n + 1)) (adversary n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  refine (hraw.of_reduction
    (fun adversary m word => test (seedBits m) (commonBits m) (adversary m) word)
    mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ adversary _ => ?_).mono
      (fun _ _ => by simp)
  simpa only [one_mul, add_zero] using
    (advantage_distinguishingGame_eq (seedBits n) (outputBits n) (commonBits n) (generator n)
      (adversary n) (hfits n) (hexpands n)).le

/-- **Concrete coin-cost `Game.IndistinguishableWithin` transfer**: if raw `generator` is
`(WithinCoinCost cost, ε)`-indistinguishable from uniform, then padded `generate` is
`(WithinCoinCost cost, fun n q => ε n ((commonBits n - seedBits n) * cost 1 + q))`-secure. -/
theorem indistinguishableWithin_withinCoinCost (cost : ℕ → ℕ)
    {seedBits outputBits commonBits : ℕ → ℕ} {generator : ℕ → List Bool → List Bool}
    (hfits : ∀ n, seedBits n ≤ commonBits n) (hexpands : ∀ n, seedBits n < outputBits n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (seedBits n)).map (generator n)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      (WithinCoinCost cost) ε) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (commonBits n)).map
          (generate (seedBits n) (commonBits n) (generator n))) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (commonBits n + 1)) (adversary n))
      (WithinCoinCost cost) (fun n q => ε n ((commonBits n - seedBits n) * cost 1 + q)) :=
  indistinguishableWithin_generate_of_reduction hfits hexpands hraw
    (fun n q => (commonBits n - seedBits n) * cost 1 + q)
    fun _ _ _ hadv => withinCoinCost_test cost seedBits commonBits hadv

/-- **Concrete fair-coin query `Game.IndistinguishableWithin` transfer**: if raw `generator` is
`(WithinCoinQueries, ε)`-indistinguishable from uniform, then padded `generate` is
`(WithinCoinQueries, fun n q => ε n (commonBits n - seedBits n + q))`-indistinguishable from
`uniformList (commonBits n + 1)`. -/
theorem indistinguishableWithin_withinCoinQueries
    {seedBits outputBits commonBits : ℕ → ℕ} {generator : ℕ → List Bool → List Bool}
    (hfits : ∀ n, seedBits n ≤ commonBits n) (hexpands : ∀ n, seedBits n < outputBits n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (seedBits n)).map (generator n)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      WithinCoinQueries ε) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (commonBits n)).map
          (generate (seedBits n) (commonBits n) (generator n))) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (commonBits n + 1)) (adversary n))
      WithinCoinQueries (fun n q => ε n (commonBits n - seedBits n + q)) := by
  simpa only [WithinCoinQueries, mul_one] using
    indistinguishableWithin_withinCoinCost (fun _ => 1) hfits hexpands hraw

/-- **Advised uniform strict-PPT asymptotic bridge**: padding a raw generator secure relative to
`advice` preserves `IndistinguishableWithAdvice advice` whenever `seedBits` and `commonBits` are
unary polynomial-time computable and eventually satisfy `seedBits n ≤ commonBits n` and
`seedBits n < outputBits n`, using `GeneratorPadding.isPPTOn_test`. -/
theorem indistinguishableWithAdvice {seedBits outputBits commonBits : ℕ → ℕ}
    {generator : ℕ → List Bool → List Bool} {advice : ℕ → List Bool}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary)
    (hfits : ∀ᶠ n in Filter.atTop, seedBits n ≤ commonBits n)
    (hexpands : ∀ᶠ n in Filter.atTop, seedBits n < outputBits n)
    (hraw : IndistinguishableWithAdvice advice
      (fun n => (uniformList (seedBits n)).map (generator n))
      (fun n => uniformList (outputBits n))) :
    IndistinguishableWithAdvice advice
      (fun n => (uniformList (commonBits n)).map
        (generate (seedBits n) (commonBits n) (generator n)))
      (fun n => uniformList (commonBits n + 1)) := by
  intro adversary hadversary
  have h1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      encAdvisedInput encUnary := by polytime
  have hprep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => (p.1.1, p.2))
      (encProd encAdvisedInput encBits) encAdvisedInput := by polytime
  have hreduce : IsPPTOn encAdvisedInput encBool
      (fun input => test (seedBits input.1.1) (commonBits input.1.1)
        (fun padded => adversary (input.1, padded)) input.2) :=
    isPPTOn_test (hseedBits.comp h1) (hcommon.comp h1) (hadversary.preprocess hprep) (by polytime)
  refine (hraw _ hreduce).congr' ?_
  filter_upwards [hfits, hexpands] with n hfn hen
  exact (advantage_distinguishingGame_eq (seedBits n) (outputBits n) (commonBits n) (generator n)
    (fun word => adversary ((n, advice n), word)) hfn hen).symm

/-- **Uniform strict-PPT asymptotic bridge**: padding a computationally indistinguishable raw
generator preserves `ComputationallyIndistinguishable` whenever `seedBits` and `commonBits` are
unary polynomial-time computable and eventually satisfy `seedBits n ≤ commonBits n` and
`seedBits n < outputBits n`. -/
theorem indistinguishable {seedBits outputBits commonBits : ℕ → ℕ}
    {generator : ℕ → List Bool → List Bool}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary)
    (hfits : ∀ᶠ n in Filter.atTop, seedBits n ≤ commonBits n)
    (hexpands : ∀ᶠ n in Filter.atTop, seedBits n < outputBits n)
    (hraw : ComputationallyIndistinguishable
      (fun n => (uniformList (seedBits n)).map (generator n))
      (fun n => uniformList (outputBits n))) :
    ComputationallyIndistinguishable
      (fun n => (uniformList (commonBits n)).map
        (generate (seedBits n) (commonBits n) (generator n)))
      (fun n => uniformList (commonBits n + 1)) :=
  computationallyIndistinguishable_iff_indistinguishableWithAdvice_nil.mpr
    (indistinguishableWithAdvice hseedBits hcommon hfits hexpands
      (computationallyIndistinguishable_iff_indistinguishableWithAdvice_nil.mp hraw))

/-- **Nonuniform PPT asymptotic bridge**: padding a nonuniformly indistinguishable raw generator
preserves `NonuniformlyIndistinguishable`. -/
theorem nonuniformlyIndistinguishable {seedBits outputBits commonBits : ℕ → ℕ}
    {generator : ℕ → List Bool → List Bool}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary)
    (hfits : ∀ᶠ n in Filter.atTop, seedBits n ≤ commonBits n)
    (hexpands : ∀ᶠ n in Filter.atTop, seedBits n < outputBits n)
    (hraw : NonuniformlyIndistinguishable
      (fun n => (uniformList (seedBits n)).map (generator n))
      (fun n => uniformList (outputBits n))) :
    NonuniformlyIndistinguishable
      (fun n => (uniformList (commonBits n)).map
        (generate (seedBits n) (commonBits n) (generator n)))
      (fun n => uniformList (commonBits n + 1)) :=
  fun advice _ =>
    indistinguishableWithAdvice hseedBits hcommon hfits hexpands (hraw advice ‹_›)

/-- **Uniform PRG padding corollary**: padding a `PseudorandomGenerator rawGen rawLen` from `n`
seed bits to any unary polynomial-time length `commonBits n ≥ n` yields a padded ensemble
computationally indistinguishable from `uniformList (commonBits n + 1)`. -/
theorem indistinguishable_prg_padding {rawGen : List Bool → List Bool}
    {rawLen commonBits : ℕ → ℕ}
    (hprg : PseudorandomGenerator rawGen rawLen)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary)
    (hfits : ∀ᶠ n in Filter.atTop, n ≤ commonBits n) :
    ComputationallyIndistinguishable
      (fun n => (uniformList (commonBits n)).map (generate n (commonBits n) rawGen))
      (fun n => uniformList (commonBits n + 1)) :=
  indistinguishable (by polytime) hcommon hfits (Filter.Eventually.of_forall hprg.stretch)
    hprg.indistinguishable

/-! ### Sharp hypothesis separations (`= 1` & `< 1`) and non-vacuity witnesses -/

/-- Deterministic `0`-coin test checking whether a word has exact length `targetLen`. -/
@[expose] def lengthCheckTest (targetLen : ℕ) : List Bool → ProbComp Bool :=
  fun word => pure (decide (word.length = targetLen))

/-- Deterministic `0`-coin distinguisher checking exact word length `targetLen n`. -/
@[expose] def lengthCheckDistinguisher (targetLen : ℕ → ℕ) : Distinguisher :=
  fun n => lengthCheckTest (targetLen n)

/-- Deterministic `0`-coin test checking whether the first bit of a word is `false`
(`word.headD true` defaults to `true` on `[]`, so `headFalseTest []` returns `false`). -/
@[expose] def headFalseTest : List Bool → ProbComp Bool :=
  fun word => pure (decide (word.headD true = false))

/-- Deterministic `0`-coin distinguisher checking whether the first bit of a word is `false`. -/
@[expose] def headFalseDistinguisher : Distinguisher :=
  fun _ => headFalseTest

/-- Deterministic `0`-coin test accepting exactly a fixed `target` word. -/
@[expose] def eqWordTest (target : List Bool) : List Bool → ProbComp Bool :=
  fun word => pure (decide (word = target))

/-- Deterministic `0`-coin distinguisher accepting `target n` at security parameter `n`. -/
@[expose] def eqDistinguisher (target : ℕ → List Bool) : Distinguisher :=
  fun n => eqWordTest (target n)

/-- Length-guarded raw generator returning `rawGen seed` on inputs of length `seedBits` and `[]`
otherwise; identical to `rawGen` on `uniformList seedBits`. -/
@[expose] def exactLengthOrEmpty (seedBits : ℕ) (rawGen : List Bool → List Bool)
    (seed : List Bool) : List Bool :=
  if seed.length = seedBits then rawGen seed else []

/-- Simple insecure stretching generator prepending `false` to its seed (`length = seed.length + 1`
always satisfies `seedBits < (headFalseGenerator seed).length`). -/
@[expose] def headFalseGenerator : List Bool → List Bool :=
  fun seed => false :: seed

/-- Constant all-`false` generator emitting `len` `false` bits regardless of seed. -/
@[expose] def constFalseGenerator (len : ℕ) : List Bool → List Bool :=
  fun _ => List.replicate len false

/-- `lengthCheckDistinguisher` uses `0` coin queries and fits every `WithinCoinCost` budget. -/
theorem withinCoinCost_lengthCheckDistinguisher (cost : ℕ → ℕ) (targetLen : ℕ → ℕ)
    (n budget : ℕ) :
    WithinCoinCost cost n budget (lengthCheckDistinguisher targetLen) :=
  fun _ => (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- `headFalseDistinguisher` uses `0` coin queries and fits every `WithinCoinCost` budget. -/
theorem withinCoinCost_headFalseDistinguisher (cost : ℕ → ℕ) (n budget : ℕ) :
    WithinCoinCost cost n budget headFalseDistinguisher :=
  fun _ => (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- `eqDistinguisher` uses `0` coin queries and fits every `WithinCoinCost` budget. -/
theorem withinCoinCost_eqDistinguisher (cost : ℕ → ℕ) (target : ℕ → List Bool) (n budget : ℕ) :
    WithinCoinCost cost n budget (eqDistinguisher target) :=
  fun _ => (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- `headFalseGenerator` on a uniform `seedBits`-bit seed is within statistical distance `1 / 2`
of `uniformList (seedBits + 1)` (injecting uniformly onto the `false`-prefixed half). -/
theorem closeTo_headFalseGenerator (seedBits : ℕ) :
    CloseTo ((uniformList seedBits).map headFalseGenerator) (uniformList (seedBits + 1))
      (1 / 2 : ℝ≥0) := by
  refine (CloseTo.of_one_sub_mul_le fun b => ?_).symm
  have hhalf : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
      rw [one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, one_div]
    rw [hcoe, ENNReal.sub_half ENNReal.one_ne_top, one_div]
  rw [hhalf, uniformList_succ, PMF.bind_apply]
  have hf : (PMF.uniformOfFintype Bool) false = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  calc
    (2 : ℝ≥0∞)⁻¹ * ((uniformList seedBits).map headFalseGenerator) b =
        (PMF.uniformOfFintype Bool) false * ((uniformList seedBits).map (List.cons false)) b := by
      rw [hf]; rfl
    _ ≤ ∑' bit : Bool, (PMF.uniformOfFintype Bool) bit *
        ((uniformList seedBits).map (List.cons bit)) b :=
      le_tsum (f := fun bit : Bool => (PMF.uniformOfFintype Bool) bit *
        ((uniformList seedBits).map (List.cons bit)) b) false

/-- `exactLengthOrEmpty seedBits rawGen` agrees identically with `rawGen` on `uniformList seedBits`.
-/
theorem map_exactLengthOrEmpty_eq (seedBits : ℕ) (rawGen : List Bool → List Bool) :
    (uniformList seedBits).map (exactLengthOrEmpty seedBits rawGen) =
      (uniformList seedBits).map rawGen :=
  Probability.PMF.map_congr_on_support _ _ _ fun seed hseed => by
    simp [exactLengthOrEmpty, length_of_mem_support_uniformList hseed]

/-- Any concrete `(RawWithin, ε)` security of `rawGen` at `seedBits` transfers with `0` overhead
to `exactLengthOrEmpty (seedBits n) (rawGen n)`. -/
theorem indistinguishableWithin_raw_exactLengthOrEmpty {RawResource : Type*}
    {seedBits outputBits : ℕ → ℕ} {rawGen : ℕ → List Bool → List Bool}
    {RawWithin : ℕ → RawResource → Distinguisher → Prop} {ε : ℕ → RawResource → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame ((uniformList (seedBits n)).map (rawGen n))
        (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      RawWithin ε) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (seedBits n)).map (exactLengthOrEmpty (seedBits n) (rawGen n)))
        (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      RawWithin ε := by
  simpa only [map_exactLengthOrEmpty_eq] using hraw

private theorem distinguishingGame_uniformList_lengthCheckTest (m : ℕ) :
    distinguishingGame (uniformList m) (lengthCheckTest m) = PMF.pure true := by
  simp only [distinguishingGame_eq_bind, lengthCheckTest, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind]
  have hconst : (uniformList m).map (fun w => decide (w.length = m)) =
      (uniformList m).map (Function.const _ true) :=
    Probability.PMF.map_congr_on_support _ _ _ fun w hw => by
      simp [length_of_mem_support_uniformList hw]
  change (uniformList m).map (fun w => decide (w.length = m)) = _
  rw [hconst, PMF.map_const]

/-- **Exact `= 1` break when `commonBits < seedBits` (`¬ seedBits ≤ commonBits`)**: when
`commonBits < seedBits`, every `seed ∈ (uniformList commonBits).support` has length
`commonBits < seedBits`, so `generate seedBits commonBits (exactLengthOrEmpty seedBits rawGen)`
always produces `[]`, giving `lengthCheckTest (commonBits + 1)` exact advantage `= 1`. -/
theorem advantage_generate_exactLengthOrEmpty_of_lt {seedBits commonBits : ℕ}
    (rawGen : List Bool → List Bool) (hshort : commonBits < seedBits) :
    Game.advantage
      (distinguishingGame
        ((uniformList commonBits).map
          (generate seedBits commonBits (exactLengthOrEmpty seedBits rawGen)))
        (lengthCheckTest (commonBits + 1)))
      (distinguishingGame (uniformList (commonBits + 1)) (lengthCheckTest (commonBits + 1))) =
      1 := by
  have hmap : (uniformList commonBits).map
      (generate seedBits commonBits (exactLengthOrEmpty seedBits rawGen)) = PMF.pure [] := by
    have hconst : (uniformList commonBits).map
        (generate seedBits commonBits (exactLengthOrEmpty seedBits rawGen)) =
        (uniformList commonBits).map (Function.const _ []) :=
      Probability.PMF.map_congr_on_support _ _ _ fun seed hseed => by
        have hlen := length_of_mem_support_uniformList hseed
        have hne : (seed.take seedBits).length ≠ seedBits := by rw [List.length_take]; omega
        have hdrop : seed.drop seedBits = [] := List.drop_eq_nil_of_le (by omega)
        rw [generate, exactLengthOrEmpty, ite_eq_right (fun h => absurd h hne), hdrop,
          List.nil_append, List.take_nil]
        rfl
    rw [hconst, PMF.map_const]
  have hreal : distinguishingGame
      ((uniformList commonBits).map
        (generate seedBits commonBits (exactLengthOrEmpty seedBits rawGen)))
      (lengthCheckTest (commonBits + 1)) = PMF.pure false := by
    simp [distinguishingGame_eq_bind, lengthCheckTest, hmap]
  rw [hreal, distinguishingGame_uniformList_lengthCheckTest (commonBits + 1),
    Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- **Necessity of `seedBits ≤ commonBits` over arbitrary `{Within}` (`= 1` refutation)**: for any
`rawGen`, if `commonBits n < seedBits n` and `Within` admits
`lengthCheckDistinguisher (fun m => commonBits m + 1)` at `(n, r)`, then
`generate ... (exactLengthOrEmpty ...)` fails `Game.IndistinguishableWithin` for every `ε n r < 1`
(even while `exactLengthOrEmpty` has identical raw security as `rawGen`). -/
theorem not_indistinguishableWithin_of_common_lt_seed {Resource : Type*}
    {seedBits commonBits : ℕ → ℕ} (rawGen : ℕ → List Bool → List Bool)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (hshort : commonBits n < seedBits n)
    (hw : Within n r (lengthCheckDistinguisher (fun m => commonBits m + 1))) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => distinguishingGame
        ((uniformList (commonBits m)).map
          (generate (seedBits m) (commonBits m) (exactLengthOrEmpty (seedBits m) (rawGen m))))
        (adversary m))
      (fun adversary m => distinguishingGame (uniformList (commonBits m + 1)) (adversary m))
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r _ hw ?_
  dsimp only [lengthCheckDistinguisher]
  rwa [advantage_generate_exactLengthOrEmpty_of_lt (rawGen n) hshort]

/-- **`WithinCoinCost` separation for `commonBits n < seedBits n`**: `generate` fails
`(WithinCoinCost cost, ε)`-indistinguishability for every `ε n q < 1` whenever
`commonBits n < seedBits n`. -/
theorem not_indistinguishableWithin_withinCoinCost_of_common_lt_seed (cost : ℕ → ℕ)
    {seedBits commonBits : ℕ → ℕ} (rawGen : ℕ → List Bool → List Bool)
    {ε : ℕ → ℕ → ℝ≥0} (n q : ℕ) (hshort : commonBits n < seedBits n) (hε : ε n q < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => distinguishingGame
        ((uniformList (commonBits m)).map
          (generate (seedBits m) (commonBits m) (exactLengthOrEmpty (seedBits m) (rawGen m))))
        (adversary m))
      (fun adversary m => distinguishingGame (uniformList (commonBits m + 1)) (adversary m))
      (WithinCoinCost cost) ε :=
  not_indistinguishableWithin_of_common_lt_seed rawGen n q hshort
    (withinCoinCost_lengthCheckDistinguisher cost (fun m => commonBits m + 1) n q) hε

/-- **`ideal_distribution` requires `seedBits < outputBits`**: whenever `outputBits ≤ seedBits` and
`seedBits ≤ commonBits`, every padded output word has length at most `commonBits < commonBits + 1`,
so the ideal padding law never equals `uniformList (commonBits + 1)`. -/
theorem ne_ideal_distribution_of_le {seedBits outputBits commonBits : ℕ}
    (hle : outputBits ≤ seedBits) (hfits : seedBits ≤ commonBits) :
    (do
      let word ← uniformList outputBits
      (uniformList (commonBits - seedBits)).map (fun padding => (word ++ padding).take
        (commonBits + 1))) ≠ uniformList (commonBits + 1) := by
  intro heq
  have hmem : List.replicate (commonBits + 1) false ∈ (uniformList (commonBits + 1)).support :=
    mem_support_uniformList_iff.mpr List.length_replicate
  rw [← heq] at hmem
  supp_cases hmem with ⟨word, hword, padding, hpad, htake⟩
  have hlen1 : (List.replicate (commonBits + 1) false).length = commonBits + 1 :=
    List.length_replicate
  have hlen2 : ((word ++ padding).take (commonBits + 1)).length ≤ commonBits := by
    have hw := length_of_mem_support_uniformList hword
    have hp := length_of_mem_support_uniformList hpad
    rw [List.length_take, List.length_append, hw, hp]
    omega
  rw [← htake] at hlen1
  omega

/-- **Exact `= 1` break when `seedBits < outputBits` fails (`generator = id`)**: even though
`(uniformList seedBits).map id = uniformList seedBits` is `0`-indistinguishable from
`uniformList seedBits`, `generate seedBits commonBits id` maps every `commonBits`-bit seed to
length `commonBits < commonBits + 1`, giving `lengthCheckTest` exact advantage `= 1`. -/
theorem advantage_generate_id (seedBits commonBits : ℕ) :
    Game.advantage
      (distinguishingGame ((uniformList commonBits).map (generate seedBits commonBits id))
        (lengthCheckTest (commonBits + 1)))
      (distinguishingGame (uniformList (commonBits + 1)) (lengthCheckTest (commonBits + 1))) =
      1 := by
  have hreal : distinguishingGame ((uniformList commonBits).map (generate seedBits commonBits id))
      (lengthCheckTest (commonBits + 1)) = PMF.pure false := by
    simp only [distinguishingGame_eq_bind, lengthCheckTest, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    have hconst : (uniformList commonBits).map
        (fun seed => decide ((generate seedBits commonBits id seed).length = commonBits + 1)) =
        (uniformList commonBits).map (Function.const _ false) :=
      Probability.PMF.map_congr_on_support _ _ _ fun seed hseed => by
        have hlen := length_of_mem_support_uniformList hseed
        have htake : (generate seedBits commonBits id seed).length = commonBits := by
          simp [generate, List.take_append_drop, hlen]
        simp [htake]
    change (uniformList commonBits).map
      (fun seed => decide ((generate seedBits commonBits id seed).length = commonBits + 1)) = _
    rw [hconst, PMF.map_const]
  rw [hreal, distinguishingGame_uniformList_lengthCheckTest (commonBits + 1),
    Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- **Necessity of `seedBits < outputBits` over arbitrary `{Within}` (`= 1` refutation)**: for
`generator := id` (whose raw output at `outputBits := seedBits` is `0`-indistinguishable from
uniform), whenever `Within` admits `lengthCheckDistinguisher`, `generate` fails
`Game.IndistinguishableWithin` for every `ε n r < 1` (even when `seedBits n ≤ commonBits n`). -/
theorem not_indistinguishableWithin_id_of_lt {Resource : Type*}
    (seedBits commonBits : ℕ → ℕ)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hw : Within n r (lengthCheckDistinguisher (fun m => commonBits m + 1))) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => distinguishingGame
        ((uniformList (commonBits m)).map (generate (seedBits m) (commonBits m) id))
        (adversary m))
      (fun adversary m => distinguishingGame (uniformList (commonBits m + 1)) (adversary m))
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r _ hw ?_
  dsimp only [lengthCheckDistinguisher]
  rwa [advantage_generate_id (seedBits n) (commonBits n)]

/-- **`WithinCoinCost` separation when `seedBits < outputBits` fails (`generator := id`)**: even
while `(uniformList (seedBits n)).map id = uniformList (seedBits n)` is `0`-indistinguishable,
`generate` fails `(WithinCoinCost cost, ε)`-indistinguishability for every `ε n q < 1`. -/
theorem not_indistinguishableWithin_withinCoinCost_id_of_lt (cost : ℕ → ℕ)
    (seedBits commonBits : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0} (n q : ℕ) (hε : ε n q < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => distinguishingGame
        ((uniformList (commonBits m)).map (generate (seedBits m) (commonBits m) id))
        (adversary m))
      (fun adversary m => distinguishingGame (uniformList (commonBits m + 1)) (adversary m))
      (WithinCoinCost cost) ε :=
  not_indistinguishableWithin_id_of_lt seedBits commonBits n q
    (withinCoinCost_lengthCheckDistinguisher cost (fun m => commonBits m + 1) n q) hε

/-- **Exact `1 / 2` distinguishing break for `headFalseGenerator`**: even when `seedBits ≤
commonBits` and `headFalseGenerator` expands (`seedBits < (headFalseGenerator seed).length`),
`headFalseTest` achieves exact advantage `1 / 2`. -/
theorem advantage_generate_headFalseGenerator {seedBits commonBits : ℕ} :
    Game.advantage
      (distinguishingGame
        ((uniformList commonBits).map (generate seedBits commonBits headFalseGenerator))
        headFalseTest)
      (distinguishingGame (uniformList (commonBits + 1)) headFalseTest) = (1 / 2 : ℝ≥0) := by
  have hreal : distinguishingGame
      ((uniformList commonBits).map (generate seedBits commonBits headFalseGenerator))
      headFalseTest = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, headFalseTest, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    have hconst : (uniformList commonBits).map (fun seed =>
        decide ((generate seedBits commonBits headFalseGenerator seed).headD true = false)) =
        (uniformList commonBits).map (Function.const _ true) :=
      Probability.PMF.map_congr_on_support _ _ _ fun seed _ => by
        simp [generate, headFalseGenerator]
    change (uniformList commonBits).map (fun seed =>
      decide ((generate seedBits commonBits headFalseGenerator seed).headD true = false)) = _
    rw [hconst, PMF.map_const]
  have hideal : distinguishingGame (uniformList (commonBits + 1)) headFalseTest =
      PMF.uniformOfFintype Bool := by
    have hdec : ∀ (bit : Bool) (tail : List Bool),
        decide ((bit :: tail).headD true = false) = !bit := fun bit _ => by
      cases bit <;> rfl
    rw [uniformList_succ]
    simp only [pmf_norm, distinguishingGame_eq_bind, headFalseTest, hdec, PMF.bind_const]
    exact PMF.uniformOfFintype_map_equiv ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
  rw [hreal, hideal, Game.advantage_pure_true_left, Game.failProbability_eq]
  apply NNReal.eq
  have htrue : (PMF.uniformOfFintype Bool true).toReal = 1 / 2 := by
    rw [PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  rw [NNReal.coe_sub (Game.succProbability_le_one _), Game.coe_succProbability, htrue]
  norm_num

/-- **Non-vacuity refutation for `headFalseGenerator` (`< 1 / 2`)** over arbitrary `{Within}`: even
when `seedBits ≤ commonBits` and `seedBits < outputBits` hold, any `Within` admitting
`headFalseDistinguisher` cannot achieve concrete error `< 1 / 2`. -/
theorem not_indistinguishableWithin_headFalse_of_lt {Resource : Type*}
    (seedBits commonBits : ℕ → ℕ)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (hw : Within n r headFalseDistinguisher) (hε : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => distinguishingGame
        ((uniformList (commonBits m)).map
          (generate (seedBits m) (commonBits m) headFalseGenerator)) (adversary m))
      (fun adversary m => distinguishingGame (uniformList (commonBits m + 1)) (adversary m))
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r headFalseDistinguisher hw ?_
  dsimp only [headFalseDistinguisher]
  rwa [advantage_generate_headFalseGenerator]

/-- **`WithinCoinCost` separation for `headFalseGenerator` (`< 1 / 2`)**. -/
theorem not_indistinguishableWithin_withinCoinCost_headFalse_of_lt (cost : ℕ → ℕ)
    (seedBits commonBits : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0} (n q : ℕ) (hε : ε n q < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => distinguishingGame
        ((uniformList (commonBits m)).map
          (generate (seedBits m) (commonBits m) headFalseGenerator)) (adversary m))
      (fun adversary m => distinguishingGame (uniformList (commonBits m + 1)) (adversary m))
      (WithinCoinCost cost) ε :=
  not_indistinguishableWithin_headFalse_of_lt seedBits commonBits n q
    (withinCoinCost_headFalseDistinguisher cost n q) hε

/-- When `target.length = m`, `eqWordTest target` accepts `uniformList m` with exact probability
`((2 : ℝ≥0) ^ m)⁻¹`. -/
theorem succProbability_uniformList_eqWordTest {target : List Bool} {m : ℕ}
    (hlen : target.length = m) :
    Game.succProbability (distinguishingGame (uniformList m) (eqWordTest target)) =
      ((2 : ℝ≥0) ^ m)⁻¹ := by
  have hmem : target = List.ofFn (BitString.ofList m target) := (BitString.ofFn_ofList hlen).symm
  have htrue : distinguishingGame (uniformList m) (eqWordTest target) true =
      ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    simp only [distinguishingGame_eq_bind, eqWordTest, ProbComp.eval_pure, uniformList,
      PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_apply, PMF.pure_apply,
      PMF.uniformOfFintype_apply, Function.comp_def, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [tsum_eq_single (BitString.ofList m target)]
    · simp [← hmem]
    · intro x hx
      have hne : List.ofFn x ≠ target := fun heq => hx (by rw [← heq, BitString.ofList_ofFn])
      simp [hne]
  apply NNReal.eq
  rw [Game.coe_succProbability, htrue]
  ennreal_to_real
  push_cast
  rfl

/-- **Exact `1 - 2 ^ (-(commonBits + 1))` break for `constFalseGenerator`**: for any `seedBits` and
`commonBits`, `eqWordTest (List.replicate (commonBits + 1) false)` achieves exact advantage
`1 - ((2 : ℝ≥0) ^ (commonBits + 1))⁻¹`. -/
theorem advantage_generate_constFalseGenerator (seedBits commonBits : ℕ) :
    Game.advantage
      (distinguishingGame
        ((uniformList commonBits).map
          (generate seedBits commonBits (constFalseGenerator (commonBits + 1))))
        (eqWordTest (List.replicate (commonBits + 1) false)))
      (distinguishingGame (uniformList (commonBits + 1))
        (eqWordTest (List.replicate (commonBits + 1) false))) =
      1 - ((2 : ℝ≥0) ^ (commonBits + 1))⁻¹ := by
  have hgen : ∀ seed,
      generate seedBits commonBits (constFalseGenerator (commonBits + 1)) seed =
        List.replicate (commonBits + 1) false := fun seed => by
    simp [generate, constFalseGenerator]
  have hmap : (uniformList commonBits).map
      (generate seedBits commonBits (constFalseGenerator (commonBits + 1))) =
      PMF.pure (List.replicate (commonBits + 1) false) := by
    have hconst : (uniformList commonBits).map
        (generate seedBits commonBits (constFalseGenerator (commonBits + 1))) =
        (uniformList commonBits).map
          (Function.const _ (List.replicate (commonBits + 1) false)) :=
      Probability.PMF.map_congr_on_support _ _ _ fun s _ => hgen s
    rw [hconst, PMF.map_const]
  have hreal : distinguishingGame
      ((uniformList commonBits).map
        (generate seedBits commonBits (constFalseGenerator (commonBits + 1))))
      (eqWordTest (List.replicate (commonBits + 1) false)) = PMF.pure true := by
    simp [distinguishingGame_eq_bind, eqWordTest, hmap]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    succProbability_uniformList_eqWordTest List.length_replicate]

/-- **Non-vacuity refutation for `constFalseGenerator` (`< 1 - 2 ^ (-(commonBits + 1))`)** over
arbitrary `{Within}`: any `Within` admitting `eqDistinguisher (fun m => List.replicate
(commonBits m + 1) false)` at `(n, r)` cannot achieve error
`ε n r < 1 - ((2 : ℝ≥0) ^ (commonBits n + 1))⁻¹`. -/
theorem not_indistinguishableWithin_constFalse_of_lt {Resource : Type*}
    (seedBits commonBits : ℕ → ℕ)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hw : Within n r (eqDistinguisher (fun m => List.replicate (commonBits m + 1) false)))
    (hε : ε n r < 1 - ((2 : ℝ≥0) ^ (commonBits n + 1))⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => distinguishingGame
        ((uniformList (commonBits m)).map
          (generate (seedBits m) (commonBits m) (constFalseGenerator (commonBits m + 1))))
        (adversary m))
      (fun adversary m => distinguishingGame (uniformList (commonBits m + 1)) (adversary m))
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r _ hw ?_
  dsimp only [eqDistinguisher]
  rwa [advantage_generate_constFalseGenerator]

/-- **`WithinCoinCost` separation for `constFalseGenerator` (`< 1 - 2 ^ (-(commonBits + 1))`)**. -/
theorem not_indistinguishableWithin_withinCoinCost_constFalse_of_lt (cost : ℕ → ℕ)
    (seedBits commonBits : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0} (n q : ℕ)
    (hε : ε n q < 1 - ((2 : ℝ≥0) ^ (commonBits n + 1))⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => distinguishingGame
        ((uniformList (commonBits m)).map
          (generate (seedBits m) (commonBits m) (constFalseGenerator (commonBits m + 1))))
        (adversary m))
      (fun adversary m => distinguishingGame (uniformList (commonBits m + 1)) (adversary m))
      (WithinCoinCost cost) ε :=
  not_indistinguishableWithin_constFalse_of_lt seedBits commonBits n q
    (withinCoinCost_eqDistinguisher cost (fun m => List.replicate (commonBits m + 1) false) n q) hε

end Cslib.Crypto.GeneratorPadding
