/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.GeneratorPadding
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security and finite-control reductions for padded generators

Provides statistical `CloseTo` lifts, exact coin-cost/query-count bounds for
`Cslib.Crypto.GeneratorPadding.test`, and finite-control concrete `Game.IndistinguishableWithin`
transfers (`WithinDistinguisherControl`, `#4088`, `#5285`) together with asymptotic recovery of
`ComputationallyIndistinguishable` for `Cslib.Crypto.GeneratorPadding.generate`:

* **Statistical `CloseTo` lifts** (`closeTo_ideal_padding`, `closeTo_generate_of_closeTo`,
  `indistinguishableWithin_level_of_closeTo`, `indistinguishableWithin_of_closeTo`,
  `ne_ideal_distribution_of_le`): whenever `seedBits ≤ commonBits` and `seedBits < outputBits`,
  `ε`-closeness of a raw distribution (or `(uniformList seedBits).map generator`) to
  `uniformList outputBits` lifts directly to `Game.IndistinguishableWithin` over arbitrary
  `{Resource} {Within}`; conversely `ideal_distribution` fails whenever `outputBits ≤ seedBits ≤
  commonBits`.
* **Exact coin-sampling & query bounds** (`isCostBounded_test_iff`, `isQueryBounded_test_iff`,
  `isCostBounded_test`, `isQueryBounded_test`, `queriesSatisfy_test_binary`): `test` consumes
  `commonBits - seedBits` uniform coins for padding and passes the padded word to `adversary`.
* **Finite-control concrete reductions and recovery** (`WithinDistinguisherControl`,
  `testControlSteps`, `testControlProfile`, `polynomiallyBounded_testControlSteps`,
  `advantage_distinguishingGame_eq`, `exists_withinControlProfile_test`,
  `indistinguishableWithin_of_control`, `indistinguishable_of_controlWithin`): tracks fixed
  work-tape, control-state, and encoded-length step overheads for `GeneratorPadding.test`
  (`ComputesInControlTimeOn`, `#5285`) without reduction-admission or coin-only hypotheses,
  and recovers `ComputationallyIndistinguishable` when the concrete error surface is negligible
  on every polynomially bounded step profile.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Chapter 3.
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006][Holenstein2006], Section 5, final proof of Theorem 1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023].
-/

public section

namespace Cslib.Crypto.GeneratorPadding

open Probability Probability.ControlTime BitString Turing.MultiTapeTM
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

/-- `ideal_distribution` genuinely requires `seedBits < outputBits`: whenever
`outputBits ≤ seedBits` and `seedBits ≤ commonBits`, every padded output word has length at most
`commonBits < commonBits + 1`, so the ideal padding law never equals `uniformList (commonBits + 1)`.
-/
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

/-! ### Exact coin-sampling cost bounds for `GeneratorPadding.test` -/

/-- Exact coin-cost characterization for `GeneratorPadding.test`: `test seedBits commonBits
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

/-- Exact fair-coin query count characterization for `GeneratorPadding.test`. -/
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

/-! ### Finite-control concrete reductions and asymptotic recovery (`#5285`) -/

/-- A `Distinguisher` runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encProd encUnary encBits (n, word)`. -/
abbrev WithinDistinguisherControl (_n : ℕ) (B : ControlProfile)
    (adversary : Distinguisher) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBool _n B fun x => adversary x.1 x.2

/-- Step schedule achieved by `GeneratorPadding.test` with reduction constants `(c, d)` and target
distinguisher step schedule `t`. -/
@[expose] def testControlSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 2 * gluePoly c d m)
    fun m => 2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Finite-control profile mapped by `GeneratorPadding.test` with reduction overheads
`(kGlue, sGlue, c, d)`. -/
@[expose] def testControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := testControlSteps c d B.profile

private theorem testControlStep2_mono (c d : ℕ) (t : ℕ → ℕ) :
    Monotone (fun m => 2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono t h₁
    dsimp only
    omega

/-- Polynomial closure of `testControlSteps`. -/
theorem polynomiallyBounded_testControlSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (testControlSteps c d t) :=
  polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d))
    ((((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d)).add
      ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add
        (.const 4))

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

/-- Explicit finite-control bound for `GeneratorPadding.test`: whenever `seedBits` and `commonBits`
are unary polynomial-time computable, fixed reduction overheads `(kGlue, sGlue, c, d)`
independent of `adversary` and `n` lift any `WithinDistinguisherControl` adversary through
`test`. -/
theorem exists_withinControlProfile_test {seedBits commonBits : ℕ → ℕ}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (testControlProfile kGlue sGlue c d B)
          fun m word => test (seedBits m) (commonBits m) (adversary m) word := by
  have hsampPPT :
      IsPPTOn (encProd encUnary encBits) encBits
        fun x : ℕ × List Bool => BitString.sampleList (commonBits x.1 - seedBits x.1) := by
    realize_ppt
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hfirst₀⟩ := exists_keep_ppt_controlTime hsampPPT
  let prep : (ℕ × List Bool) × List Bool → ℕ × List Bool :=
    fun z => (z.1.1, (z.1.2 ++ z.2).take (commonBits z.1.1 + 1))
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    realize_ppt [prep]
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h₂⟩ := exists_prepare_controlTime hprep
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 4, s₁ + s₂ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B adversary hD => ?_⟩
  have hfirst : ComputesInControlTimeOn (encProd encUnary encBits)
      (encProd (encProd encUnary encBits) encBits) t₁ s₁
      (fun x => 2 * gluePoly c d (encProd encUnary encBits x).length)
      (fun x => (fun padding => (x, padding)) <$>
        BitString.sampleList (commonBits x.1 - seedBits x.1)) :=
    hfirst₀.mono le_rfl le_rfl fun _ =>
      Nat.mul_le_mul_left 2
        (gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂) le_rfl)
  have hsecond : ComputesInControlTimeOn (encProd (encProd encUnary encBits) encBits) encBool
      (B.tapes + t₂ + 2) (s₂ + B.states + compOverheadStates)
      (fun z => 2 * gluePoly c d (encProd (encProd encUnary encBits) encBits z).length +
        stepEnvelope B.profile
          (gluePoly c d (encProd (encProd encUnary encBits) encBits z).length) + 4)
      (fun z => adversary z.1.1 ((z.1.2 ++ z.2).take (commonBits z.1.1 + 1))) :=
    (h₂ hD).mono le_rfl le_rfl fun z => by
      have ha := gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁)
        (le_refl (encProd (encProd encUnary encBits) encBits z).length)
      have hb := stepEnvelope_mono B.profile ha
      dsimp only [c, d]
      omega
  have hcomb := hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (testControlStep2_mono c d B.profile) hsecond
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [testControlProfile]; omega
  · dsimp only [testControlProfile]; omega
  simp only [test, ProbComp.eval_map, ProbComp.eval_bind, PMF.bind_map, Function.comp_def]

/-- **Concrete finite-control transfer for `GeneratorPadding.generate`**: whenever `seedBits` and
`commonBits` are unary polynomial-time computable with `seedBits n ≤ commonBits n` and
`seedBits n < outputBits n`, fixed reduction overheads `(kGlue, sGlue, c, d)` lift any
`WithinDistinguisherControl` bound `ε` on raw `generator` to `generate` at profile
`testControlProfile kGlue sGlue c d B`. -/
theorem indistinguishableWithin_of_control
    {seedBits outputBits commonBits : ℕ → ℕ} {generator : ℕ → List Bool → List Bool}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary)
    (hfits : ∀ n, seedBits n ≤ commonBits n) (hexpands : ∀ n, seedBits n < outputBits n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (seedBits n)).map (generator n)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (commonBits n)).map
          (generate (seedBits n) (commonBits n) (generator n))) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (commonBits n + 1)) (adversary n))
      WithinDistinguisherControl
      (fun n B => ε n (testControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_test hseedBits hcommon
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hadv => ?_⟩
  rw [advantage_distinguishingGame_eq (seedBits n) (outputBits n) (commonBits n)
    (generator n) (adversary n) (hfits n) (hexpands n)]
  exact hraw n (testControlProfile kGlue sGlue c d B)
    (fun m word => test (seedBits m) (commonBits m) (adversary m) word) (hmap n B adversary hadv)

/-- Recover uniform strict-PPT `ComputationallyIndistinguishable` from finite-control concrete
`WithinDistinguisherControl` bounds whose error surface is negligible for every polynomially
bounded step profile (`#11120`). -/
theorem indistinguishable_of_controlWithin {left right : ℕ → PMF (List Bool)}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (left n) (adversary n))
      (fun adversary n => distinguishingGame (right n) (adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ComputationallyIndistinguishable left right := by
  intro adversary hadversary
  obtain ⟨B, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hadversary
  exact negligible_of_le (hneg B hb) fun n => hconc n B adversary (hw n)

end Cslib.Crypto.GeneratorPadding
