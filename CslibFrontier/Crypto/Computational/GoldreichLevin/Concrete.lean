/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordListDecoder
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete security for Goldreich–Levin hard-core predicates and list decoding

Resource-indexed concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` transfers,
concrete-to-asymptotic recovery bridges, closed-form oracle query budgets, and adversary-executing
concrete tightness and boundary separations for Goldreich–Levin:

1. **Concrete hard-core ideal hybrid and PRG transfers:**
   * `indistinguishableWithin_hardCoreIdeal_of_prediction`: transfer concrete unpredictability
     against `{SourceWithin}` (when `TargetWithin` preserves both fixed-trial predictors
     `hardCorePredictor`) to `Game.IndistinguishableWithin` against `hardCoreIdeal`.
   * `indistinguishableWithin_uniform_of_prediction`: specialization to uniform-preserving `f`
     against `BitString.uniformList (n + 1)`.
   * `hardCore_of_predictionWithin`, `pseudorandomGenerator_of_indistinguishableWithin`:
     concrete-to-asymptotic bridges via `Game.IndistinguishableWithin.indistinguishable`.
2. **Concrete uniform seeded Goldreich–Levin reductions:**
   * `parityPrediction_indistinguishableWithin_of_inversion`: transfer concrete `Game.SuccWithin`
     inversion bounds to parity prediction error `8 * ε + 1 / precision`, via explicit seeded
     realizations of `wordInverter`.
   * `paddedPrediction_indistinguishableWithin_of_inversion`,
     `generator_indistinguishableWithin_of_inversion`: end-to-end concrete bounds for
     `paddedFunction f` / `paddedPredicate` and one-bit stretch `generator f` across both even and
     odd seed lengths, plus `oneWay_of_succWithin` / `padded_hardCore_of_succWithin`.
3. **Closed-form oracle list-decoding budgets and simultaneous `Game.SuccWithin` failure bounds:**
   * `oracleListDecode_isQueryBounded`, `oracleListDecode_queriesSatisfy`,
     `oracleListDecodePruned_isQueryBounded`, `oracleListDecodePruned_queriesSatisfy`: explicit
     polynomial query-count and query-length budgets for `oracleListDecode` and
     `oracleListDecodePruned`.
   * `listDecodeFailureGame`, `listDecodePrunedFailureGame`: failure games against
     arbitrary Boolean oracles `B`, proving `1 / 4` (`listDecodeFailure_succWithin`) and
     `1 / 2` (`listDecodePrunedFailure_succWithin`) concrete `Game.SuccWithin` bounds.
4. **Sharpness, concrete attacks, and essential boundary witnesses:**
   * `trivialInverter`, `idParityPredictor`, `paddedIdDistinguisher`: certified `IsPPT`
     adversaries achieving `= 1` inversion success and `= 1 / 2` prediction / distinguishing
     advantage against `id` and `generator id`.
   * `decode_parity_zero_masks_failure`,
     `succProbability_listDecodePrunedFailureGame_precision_zero`: concrete witnesses showing
     `0 < k` in `decode_failure_le` and `0 < precision n` in pruned simultaneous list decoding
     are non-removable.

All concrete bounds restrict to query-count, seeded-evaluator, and `ComputableInPolyTime` / `IsPPT`
certificates; no wall-clock or unproved runtime claims are made.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2008], Theorem 7.8
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, March 2007 draft
  `r4.pdf`][Goldreich2007DraftR4], Theorem 7.7 and Proposition 8.9
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 9.
-/

@[expose] public section

namespace Cslib.Crypto.GoldreichLevin

open Probability BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Concrete hard-core ideal hybrid and PRG transfers -/

/-- **Concrete hard-core ideal-hybrid transfer:** `(SourceWithin, ε)` unpredictability of
`predictionGame f predicate` yields `(TargetWithin, n r ↦ ε n (mapRes n r))` distinguishability
against `hardCoreIdeal f` whenever `TargetWithin n r D` admits both fixed-trial predictors
`hardCorePredictor D false` and `hardCorePredictor D true` under `SourceWithin n (mapRes n r)`. -/
theorem indistinguishableWithin_hardCoreIdeal_of_prediction
    {SourceResource TargetResource : Type*}
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → Distinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r (D : Distinguisher), TargetWithin n r D →
      SourceWithin n (mapRes n r) (hardCorePredictor D false) ∧
      SourceWithin n (mapRes n r) (hardCorePredictor D true)) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
      (fun D n => distinguishingGame (hardCoreIdeal f n) (D n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r D hD
  obtain ⟨h0, h1⟩ := hmap n r D hD
  have hadv0 : predictionAdvantage f predicate (hardCorePredictor D false) n ≤ ε n (mapRes n r) :=
    by simpa only [predictionAdvantage, Game.guessingAdvantage] using hpred n (mapRes n r) _ h0
  have hadv1 : predictionAdvantage f predicate (hardCorePredictor D true) n ≤ ε n (mapRes n r) :=
    by simpa only [predictionAdvantage, Game.guessingAdvantage] using hpred n (mapRes n r) _ h1
  refine (hardCore_advantage_le f predicate D n).trans ?_
  calc
    (predictionAdvantage f predicate (hardCorePredictor D false) n +
        predictionAdvantage f predicate (hardCorePredictor D true) n) / 2
      ≤ (ε n (mapRes n r) + ε n (mapRes n r)) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hadv0 hadv1) (by positivity)
    _ = ε n (mapRes n r) := by
        apply NNReal.coe_injective
        push_cast
        ring

/-- For uniform-preserving `f`, `hardCoreIdeal f n` equals `BitString.uniformList (n + 1)`. -/
private theorem hardCoreIdeal_eq_uniformList {f : List Bool → List Bool}
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n) (n : ℕ) :
    hardCoreIdeal f n = BitString.uniformList (n + 1) := by
  change (BitString.uniformList n).bind
    ((fun word => (PMF.uniformOfFintype Bool).map (fun bit => word ++ [bit])) ∘ f) = _
  rw [← PMF.bind_map, huniform]
  exact (BitString.uniformList_snoc n).symm

/-- **Concrete PRG transfer from unpredictability:** when `f` preserves the uniform distribution at
every seed length, concrete `(SourceWithin, ε)` unpredictability of `predicate` gives concrete
indistinguishability of `fun seed => f seed ++ [predicate seed]` from `BitString.uniformList`. -/
theorem indistinguishableWithin_uniform_of_prediction
    {SourceResource TargetResource : Type*}
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {SourceWithin : ℕ → SourceResource → Distinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r (D : Distinguisher), TargetWithin n r D →
      SourceWithin n (mapRes n r) (hardCorePredictor D false) ∧
      SourceWithin n (mapRes n r) (hardCorePredictor D true)) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
      (fun D n => distinguishingGame (BitString.uniformList (n + 1)) (D n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  have h := indistinguishableWithin_hardCoreIdeal_of_prediction hpred mapRes hmap
  simpa only [hardCoreIdeal_eq_uniformList huniform] using h

/-- **Concrete-to-asymptotic `HardCore` bridge:** concrete `(Within, ε)` unpredictability whose
error is negligible along `PolyResource` schedules admitting all `IsPPT encBool` predictors
recovers `HardCore f predicate`. -/
theorem hardCore_of_predictionWithin {Resource : Type*}
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (hp : ComputableInPolyTime predicate encBits encBool)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) Within ε)
    (hsched : ∀ P : Distinguisher, IsPPT encBool P →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) P)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    HardCore f predicate :=
  ⟨hp, hpred.indistinguishable PolyResource hsched hneg⟩

/-- **Concrete-to-asymptotic PRG bridge:** concrete `(Within, ε)` distinguishability of
`fun seed => f seed ++ [predicate seed]` from `BitString.uniformList (n + 1)` recovers a
`PseudorandomGenerator` with one-bit stretch. -/
theorem pseudorandomGenerator_of_indistinguishableWithin {Resource : Type*}
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hp : ComputableInPolyTime predicate encBits encBool)
    (hlen : ∀ word, (f word).length = word.length)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hind : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
      (fun D n => distinguishingGame (BitString.uniformList (n + 1)) (D n)) Within ε)
    (hsched : ∀ D : Distinguisher, IsPPT encBool D →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) D)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    PseudorandomGenerator (fun seed => f seed ++ [predicate seed]) (fun n => n + 1) := by
  refine PseudorandomGenerator.of_indistinguishable (by fun_prop) (by simp [hlen])
    Nat.lt_succ_self fun D hD => ?_
  have hasym := (hind.indistinguishable PolyResource hsched hneg) D hD
  simpa only [eval_prgRealGame] using hasym

/-! ### 2. Concrete uniform seeded Goldreich–Levin reductions -/

/-- Exact nonnegative `Game.advantage` formulation of `word_prediction_advantage_le`. -/
theorem parityPrediction_advantage_le_of_seeded (f : List Bool → List Bool)
    (adversary : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    (degree n : ℕ) :
    Game.advantage (ProbComp.eval (parityPredictionGame f adversary n))
        (PMF.uniformOfFintype Bool) ≤
      8 * Game.succProbability
          (ProbComp.eval (inversionGame f (wordInverter f evaluate c d degree) n)) +
        1 / (precision degree n : ℝ≥0) := by
  apply NNReal.coe_le_coe.mp
  have hword := word_prediction_advantage_le f adversary evaluate c d hrealize degree n
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_natCast, Game.coe_succProbability]
  change (Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary n)) : ℝ) ≤ _
  rw [Game.coe_guessingAdvantage]
  exact hword.trans (by linarith)

/-- **Concrete Goldreich–Levin parity-prediction bound:** if every inverter in `SourceWithin` has
inversion probability at most `ε n s`, and every predictor `A` in `TargetWithin n r` admits a
seeded polynomial evaluator `evaluate` whose `wordInverter f evaluate c d (deg n r)` satisfies
`SourceWithin n (mapRes n r)`, then `parityPredictionGame f` has advantage at most
`8 * ε n (mapRes n r) + 1 / precision (deg n r) n`. -/
theorem parityPrediction_indistinguishableWithin_of_inversion
    {SourceResource TargetResource : Type*} {f : List Bool → List Bool}
    {SourceWithin : ℕ → SourceResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (deg : ℕ → TargetResource → ℕ)
    (hrealize : ∀ n r (A : Distinguisher), TargetWithin n r A →
      ∃ (c d : ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
        (∀ n' input, ProbComp.eval (A n' input) =
          (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
            (evaluate (n', input))) ∧
        SourceWithin n (mapRes n r) (wordInverter f evaluate c d (deg n r))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (parityPredictionGame f A n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      TargetWithin (fun n r => 8 * ε n (mapRes n r) + 1 / (precision (deg n r) n : ℝ≥0)) := by
  intro n r A hA
  obtain ⟨c, d, evaluate, hseed, hw⟩ := hrealize n r A hA
  have hle := hinv n (mapRes n r) (wordInverter f evaluate c d (deg n r)) hw
  exact (parityPrediction_advantage_le_of_seeded f A evaluate c d hseed (deg n r) n).trans
    (add_le_add (mul_le_mul_of_nonneg_left hle zero_le) le_rfl)

/-- Helper connecting `predictionGame (paddedFunction f) paddedPredicate` at parameter `n` to
`wordInverter` at `n / 2` along a seeded realization of `paddedPredictor A (n % 2)`. -/
private theorem paddedPrediction_advantage_le_of_seeded (f : List Bool → List Bool)
    (A : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d n : ℕ)
    (hseed : ∀ n' input, ProbComp.eval (paddedPredictor A (n % 2) n' input) =
      (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
        (evaluate (n', input)))
    (degree : ℕ) :
    Game.advantage (ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate A n))
        (PMF.uniformOfFintype Bool) ≤
      8 * Game.succProbability
          (ProbComp.eval (inversionGame f (wordInverter f evaluate c d degree) (n / 2))) +
        1 / (precision degree (n / 2) : ℝ≥0) := by
  have hgame := eval_paddedPrediction f A (n / 2) (n % 2) (by omega)
  rw [show 2 * (n / 2) + n % 2 = n by omega] at hgame
  rw [hgame]
  exact parityPrediction_advantage_le_of_seeded f (paddedPredictor A (n % 2)) evaluate c d
    hseed degree (n / 2)

/-- **End-to-end concrete Goldreich–Levin hard-core predicate bound:** concrete `(SourceWithin, ε)`
inversion security of `f` bounds concrete prediction advantage of `paddedPredicate` on
`paddedFunction f` at all seed lengths `n` (even and odd) via `wordInverter` at `n / 2`. -/
theorem paddedPrediction_indistinguishableWithin_of_inversion
    {SourceResource TargetResource : Type*} {f : List Bool → List Bool}
    {SourceWithin : ℕ → SourceResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hinv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (deg : ℕ → TargetResource → ℕ)
    (hrealize : ∀ n r (A : Distinguisher), TargetWithin n r A →
      ∃ (c d : ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
        (∀ n' input, ProbComp.eval (paddedPredictor A (n % 2) n' input) =
          (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
            (evaluate (n', input))) ∧
        SourceWithin (n / 2) (mapRes n r) (wordInverter f evaluate c d (deg n r))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate A n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      TargetWithin
      (fun n r => 8 * ε (n / 2) (mapRes n r) + 1 / (precision (deg n r) (n / 2) : ℝ≥0)) := by
  intro n r A hA
  obtain ⟨c, d, evaluate, hseed, hw⟩ := hrealize n r A hA
  have hle := hinv (n / 2) (mapRes n r) (wordInverter f evaluate c d (deg n r)) hw
  exact (paddedPrediction_advantage_le_of_seeded f A evaluate c d n hseed (deg n r)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hle zero_le) le_rfl)

/-- **End-to-end concrete one-bit PRG bound from inversion security:** when `f` preserves uniform
distributions (for instance any length-preserving permutation via
`BitString.uniformList_map_of_bijective`), concrete `(SourceWithin, ε)` inversion security of `f`
bounds distinguishing advantage against `generator f` vs `BitString.uniformList (n + 1)`. -/
theorem generator_indistinguishableWithin_of_inversion
    {SourceResource TargetResource : Type*} {f : List Bool → List Bool}
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {SourceWithin : ℕ → SourceResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hinv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (deg : ℕ → TargetResource → ℕ)
    (hrealize : ∀ n r (D : Distinguisher) (trial : Bool), TargetWithin n r D →
      ∃ (c d : ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
        (∀ n' input, ProbComp.eval (paddedPredictor (hardCorePredictor D trial) (n % 2) n' input) =
          (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
            (evaluate (n', input))) ∧
        SourceWithin (n / 2) (mapRes n r) (wordInverter f evaluate c d (deg n r))) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (generator f) D n))
      (fun D n => distinguishingGame (BitString.uniformList (n + 1)) (D n))
      TargetWithin
      (fun n r => 8 * ε (n / 2) (mapRes n r) + 1 / (precision (deg n r) (n / 2) : ℝ≥0)) := by
  have hunif : ∀ n, (BitString.uniformList n).map (paddedFunction f) = BitString.uniformList n :=
    paddedFunction_uniform huniform
  let PredWithin : ℕ → TargetResource → Distinguisher → Prop :=
    fun n r P => ∃ D : Distinguisher, TargetWithin n r D ∧
      (P = hardCorePredictor D false ∨ P = hardCorePredictor D true)
  have hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      PredWithin
      (fun n r => 8 * ε (n / 2) (mapRes n r) + 1 / (precision (deg n r) (n / 2) : ℝ≥0)) := by
    refine paddedPrediction_indistinguishableWithin_of_inversion hinv mapRes deg ?_
    rintro n r P ⟨D, hD, rfl | rfl⟩
    · exact hrealize n r D false hD
    · exact hrealize n r D true hD
  refine indistinguishableWithin_uniform_of_prediction hunif hpred (fun _ r => r) ?_
  intro n r D hD
  exact ⟨⟨D, hD, Or.inl rfl⟩, ⟨D, hD, Or.inr rfl⟩⟩

/-- **Concrete-to-asymptotic OWF recovery:** concrete `(Within, ε)` inversion security with
negligible error along polynomial `PolyResource` schedules admitting all `IsPPT encBits` inverters
recovers `OneWay f` (and thus `HardCore (paddedFunction f) paddedPredicate`). -/
theorem oneWay_of_succWithin {Resource : Type*} {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Inverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n)) Within ε)
    (hsched : ∀ I : Inverter, IsPPT encBits I →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) I)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    OneWay f :=
  ⟨hf, hinv.indistinguishable_pure_false PolyResource hsched hneg⟩

/-- Recover `HardCore (paddedFunction f) paddedPredicate` directly from concrete `(Within, ε)`
inversion security of `f`. -/
theorem padded_hardCore_of_succWithin {Resource : Type*} {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Inverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n)) Within ε)
    (hsched : ∀ I : Inverter, IsPPT encBits I →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) I)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    HardCore (paddedFunction f) paddedPredicate :=
  padded_hardCore (oneWay_of_succWithin hf PolyResource hinv hsched hneg)

/-! ### 3. Closed-form oracle list-decoding budgets and simultaneous `Game.SuccWithin` bounds -/

private theorem length_listSingles (dimension : ℕ) :
    (listSingles dimension).length = dimension := by
  simp [listSingles_eq_ofFn]

private theorem length_of_mem_listSingles {dimension : ℕ} {c : List Bool}
    (hc : c ∈ listSingles dimension) : c.length = dimension := by
  rw [listSingles_eq_ofFn] at hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  simp

private theorem length_zipWith_xor_le_left (a b : List Bool) :
    (a.zipWith Bool.xor b).length ≤ a.length := by
  simp

private theorem length_nonzeroSelectors_le (k : ℕ) : (nonzeroSelectors k).length ≤ 2 ^ k := by
  unfold nonzeroSelectors
  exact (List.length_filter_le _ _).trans_eq (length_enumList k)

private theorem length_candidateQueries_eq (dimension : ℕ) (rows selectors : List (List Bool)) :
    (candidateQueries dimension rows selectors).length = dimension * selectors.length := by
  have hconst : (listSingles dimension).map (fun c =>
      (selectors.map fun s => c.zipWith Bool.xor (listXorSelected dimension s rows)).length) =
      List.replicate dimension selectors.length := by
    refine List.ext_getElem (by rw [List.length_map, length_listSingles, List.length_replicate])
      fun i hi _ => ?_
    rw [List.getElem_map, List.length_map, List.getElem_replicate]
  rw [candidateQueries, List.length_flatMap, hconst, List.sum_replicate, smul_eq_mul]

private theorem length_listDecodeQueries_le (dimension precision : ℕ) (masks : List Bool) :
    (listDecodeQueries dimension precision masks).length ≤
      dimension * (16 * dimension * precision ^ 4 + 2) := by
  rw [listDecodeQueries, length_candidateQueries_eq]
  exact Nat.mul_le_mul_left dimension
    ((length_nonzeroSelectors_le _).trans (guessCount_listMaskCount_le dimension precision))

private theorem length_listDecodePrunedQueries_le (dimension precision : ℕ)
    (masks samples : List Bool) :
    (listDecodePrunedQueries dimension precision masks samples).length ≤
      dimension * (16 * dimension * precision ^ 4 + 2) +
        256 * dimension * precision ^ 6 + 128 * precision ^ 2 := by
  rw [listDecodePrunedQueries, List.length_append, length_listRows]
  have h1 := length_listDecodeQueries_le dimension precision masks
  have h2 := pruneSampleCount_le dimension precision
  omega

private theorem mem_candidateQueries_length_le {dimension : ℕ}
    {rows selectors : List (List Bool)} {q : List Bool}
    (hq : q ∈ candidateQueries dimension rows selectors) :
    q.length ≤ dimension := by
  rw [candidateQueries, List.mem_flatMap] at hq
  rcases hq with ⟨c, hc, hmem⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨s, _, rfl⟩
  exact (length_zipWith_xor_le_left c _).trans_eq (length_of_mem_listSingles hc)

private theorem mem_listDecodeQueries_length_le {dimension precision : ℕ} {masks q : List Bool}
    (hq : q ∈ listDecodeQueries dimension precision masks) :
    q.length ≤ dimension :=
  mem_candidateQueries_length_le hq

private theorem mem_listDecodePrunedQueries_length_le {dimension precision : ℕ}
    {masks samples q : List Bool}
    (hq : q ∈ listDecodePrunedQueries dimension precision masks samples) :
    q.length ≤ dimension := by
  rw [listDecodePrunedQueries, List.mem_append] at hq
  rcases hq with hq | hq
  · exact mem_listDecodeQueries_length_le hq
  · exact (length_of_mem_listRows hq).le

private theorem isQueryBounded_queryBatch (queries : List (List Bool)) :
    (queryBatch queries).IsQueryBounded queries.length := by
  unfold queryBatch
  have hstep : ∀ replies : List Bool, (queryBatchStep queries replies).IsQueryBounded 1 := by
    intro replies
    unfold queryBatchStep
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
      (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
        ProbOracleComp.IsQueryBounded.query ((), queries.getD replies.length [])
  simpa only [mul_one] using OracleComp.IsCostBounded.iterate hstep queries.length []

private theorem queriesSatisfy_queryBatch_length_le (queries : List (List Bool)) (dimension : ℕ)
    (hlen : ∀ q ∈ queries, q.length ≤ dimension) :
    (queryBatch queries).QueriesSatisfy (fun req => req.2.length ≤ dimension) := by
  have hget : ∀ i : ℕ, (queries.getD i []).length ≤ dimension := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases h : queries[i]? with
    | none => simp
    | some q => exact hlen q (List.mem_of_getElem? h)
  have h1 : ∀ replies : List Bool,
      ProbOracleComp.QueriesSatisfy (fun req => req.2.length ≤ dimension)
        (queryBatchStep queries replies) := by
    intro replies
    unfold queryBatchStep
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr <|
      (OracleComp.queriesSatisfy_map_iff _ _).mpr <|
        ProbOracleComp.QueriesSatisfy.query (hget replies.length)
  have hstep : ∀ (t : ℕ) (replies : List Bool),
      ProbOracleComp.QueriesSatisfy (fun req => req.2.length ≤ dimension)
        (OracleComp.iterate t (queryBatchStep queries) replies) := by
    intro t
    induction t with
    | zero => intro replies; exact OracleComp.QueriesSatisfy.pure replies
    | succ t ih =>
      intro replies
      rw [OracleComp.iterate_succ]
      exact OracleComp.QueriesSatisfy.bind (ih replies) h1
  unfold queryBatch
  exact hstep queries.length []

/-- Closed-form polynomial query-count budget for the unpruned oracle list decoder
`oracleListDecode`. This bounds external oracle calls structurally without claiming a machine-time
bound. -/
theorem oracleListDecode_isQueryBounded (p : ListDecodeParams) :
    (oracleListDecode p).IsQueryBounded
      (p.dimension * (16 * p.dimension * p.precision ^ 4 + 2)) := by
  unfold oracleListDecode
  rw [show p.dimension * (16 * p.dimension * p.precision ^ 4 + 2) =
      0 + p.dimension * (16 * p.dimension * p.precision ^ 4 + 2) by omega]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun masks => ?_
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((isQueryBounded_queryBatch _).mono
      (length_listDecodeQueries_le p.dimension p.precision masks))

/-- Every external query issued by `oracleListDecode p` has bit-length at most `p.dimension`. -/
theorem oracleListDecode_queriesSatisfy (p : ListDecodeParams) :
    (oracleListDecode p).QueriesSatisfy (fun req => req.2.length ≤ p.dimension) := by
  unfold oracleListDecode
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun masks => ?_
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
    (queriesSatisfy_queryBatch_length_le _ p.dimension
      fun _ hq => mem_listDecodeQueries_length_le hq)

/-- Closed-form polynomial query-count budget for the pruned oracle list decoder
`oracleListDecodePruned`. This is a structural query budget, not a machine-time claim. -/
theorem oracleListDecodePruned_isQueryBounded (p : ListDecodeParams) :
    (oracleListDecodePruned p).IsQueryBounded
      (p.dimension * (16 * p.dimension * p.precision ^ 4 + 2) +
        256 * p.dimension * p.precision ^ 6 + 128 * p.precision ^ 2) := by
  unfold oracleListDecodePruned
  set budget := p.dimension * (16 * p.dimension * p.precision ^ 4 + 2) +
    256 * p.dimension * p.precision ^ 6 + 128 * p.precision ^ 2
  rw [show budget = 0 + (0 + budget) by omega]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun masks => ?_
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun samples => ?_
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((isQueryBounded_queryBatch _).mono
      (length_listDecodePrunedQueries_le p.dimension p.precision masks samples))

/-- Every external query issued by `oracleListDecodePruned p` has bit-length at most
`p.dimension`. -/
theorem oracleListDecodePruned_queriesSatisfy (p : ListDecodeParams) :
    (oracleListDecodePruned p).QueriesSatisfy (fun req => req.2.length ≤ p.dimension) := by
  unfold oracleListDecodePruned
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun masks => ?_
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun samples => ?_
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
    (queriesSatisfy_queryBatch_length_le _ p.dimension
      fun _ hq => mem_listDecodePrunedQueries_length_le hq)

/-- Unpruned simultaneous list-decoding failure `Game` for `oracleListDecode` against Boolean
oracle `B`: succeeds (`true`) when the output list fails completeness at correlation
`1 / 2 + 1 / precision n`, `Nodup`, or size `≤ 16 * n * (precision n) ^ 4 + 2`. -/
noncomputable def listDecodeFailureGame (precision : ℕ → ℕ) (B : ∀ n, BitString n → Bool)
    (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (ProbOracleComp.runWith (bitStringOracle (B n)) (oracleListDecode ⟨n, precision n⟩) ()).map
    fun res => decide (¬ ((∀ x : BitString n,
      1 / 2 + 1 / (precision n : ℝ) ≤ agreement (B n) x → List.ofFn x ∈ res.1) ∧
      res.1.Nodup ∧ res.1.length ≤ 16 * n * (precision n) ^ 4 + 2))

/-- Pruned simultaneous list-decoding failure `Game` for `oracleListDecodePruned` against Boolean
oracle `B`: succeeds (`true`) when the output list fails Goldreich Theorem 7.8 completeness,
soundness (`1 / 2 + 1 / (2 * precision n)`), `Nodup`, or size `≤ (precision n) ^ 2`. -/
noncomputable def listDecodePrunedFailureGame (precision : ℕ → ℕ)
    (B : ∀ n, BitString n → Bool) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (ProbOracleComp.runWith (bitStringOracle (B n))
      (oracleListDecodePruned ⟨n, precision n⟩) ()).map
    fun res => decide (¬ ((∀ x : BitString n,
      1 / 2 + 1 / (precision n : ℝ) ≤ agreement (B n) x → List.ofFn x ∈ res.1) ∧
      (∀ x : BitString n, List.ofFn x ∈ res.1 →
        1 / 2 + 1 / (2 * (precision n : ℝ)) ≤ agreement (B n) x) ∧
      res.1.Nodup ∧ res.1.length ≤ (precision n) ^ 2))

private theorem succProbability_map_decide_not_le {α : Type*} (p : PMF α) (P : α → Prop)
    (d : DecidablePred fun a => ¬ P a) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (h : p.toOuterMeasure {a | ¬ P a} ≤ q) :
    Game.succProbability (p.map fun a => @decide (¬ P a) (d a)) ≤ q.toNNReal := by
  have hsing : (p.map fun a => @decide (¬ P a) (d a)) true = p.toOuterMeasure {a | ¬ P a} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext a
    simp
  rw [Game.succProbability, hsing]
  exact ENNReal.toNNReal_mono hq h

/-- Helper: `oracleListDecode` fails the unpruned simultaneous specification against
`bitStringOracle` with probability at most `1 / 4` whenever `0 < precision`. -/
private theorem oracleListDecode_bitStringOracle_failure_le_quarter
    (p : ListDecodeParams) (hprec : 0 < p.precision) (B : BitString p.dimension → Bool) :
    ((ProbOracleComp.runWith (bitStringOracle B) (oracleListDecode p) ()).map
        Prod.fst).toOuterMeasure
      {L : List (List Bool) |
        ¬ ((∀ x : BitString p.dimension,
            1 / 2 + 1 / (p.precision : ℝ) ≤ agreement B x → List.ofFn x ∈ L) ∧
          L.Nodup ∧ L.length ≤ 16 * p.dimension * p.precision ^ 4 + 2)} ≤
      (1 / 4 : ℝ≥0∞) := by
  rw [bitStringOracle, runWith_oracleListDecode_predictorOracle, PMF.map_comp]
  have hbase := decode_listMaskCount_simultaneous_failure_le_quarter
    (fun q : BitString p.dimension => bitStringPredictor B (List.ofFn q)) hprec
  rw [decode, ← uniformList_blocks, PMF.map_comp, PMF.toOuterMeasure_map_apply] at hbase
  rw [PMF.map_comp, PMF.toOuterMeasure_map_apply]
  refine le_trans ((uniformList _).toOuterMeasure.mono ?_) hbase
  intro masks hbad
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_def] at hbad ⊢
  intro hgood
  apply hbad
  refine ⟨fun x hx => (mem_wordListDecode_ofFn_iff _ masks x).mpr (hgood x (by
      simpa only [bitStringPredictor_ofFn] using hx)),
    nodup_wordListDecode _ _ _ masks, length_wordListDecode_le _ _ _ masks⟩

/-- Pointwise `1 / 4` failure bound for `listDecodeFailureGame` against any Boolean oracle `B`. -/
theorem succProbability_listDecodeFailureGame_le_quarter (precision : ℕ → ℕ)
    (hprec : ∀ n, 0 < precision n) (B : ∀ n, BitString n → Bool) (n : ℕ) :
    Game.succProbability (listDecodeFailureGame precision B n) ≤ 1 / 4 := by
  classical
  have hq := oracleListDecode_bitStringOracle_failure_le_quarter ⟨n, precision n⟩ (hprec n) (B n)
  rw [PMF.toOuterMeasure_map_apply] at hq
  simp only [Set.preimage_ofPred_eq] at hq
  refine (succProbability_map_decide_not_le _ _ _ (by norm_num) hq).trans_eq ?_
  rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, ← one_div]

/-- Concrete `Game.SuccWithin` `1 / 4` bound for `listDecodeFailureGame` over any oracle class
`Within` whenever `0 < precision n` for all `n`. -/
theorem listDecodeFailure_succWithin {Resource : Type*} (precision : ℕ → ℕ)
    (hprec : ∀ n, 0 < precision n)
    (Within : ℕ → Resource → (∀ n, BitString n → Bool) → Prop) :
    Game.SuccWithin (listDecodeFailureGame precision) Within (fun _ _ => 1 / 4) :=
  fun n _ B _ => succProbability_listDecodeFailureGame_le_quarter precision hprec B n

/-- Pointwise `1 / 2` failure bound for `listDecodePrunedFailureGame` against any Boolean oracle
`B`. -/
theorem succProbability_listDecodePrunedFailureGame_le_half (precision : ℕ → ℕ)
    (hprec : ∀ n, 0 < precision n) (B : ∀ n, BitString n → Bool) (n : ℕ) :
    Game.succProbability (listDecodePrunedFailureGame precision B n) ≤ 1 / 2 := by
  classical
  let p := (ProbOracleComp.runWith (bitStringOracle (B n))
    (oracleListDecodePruned ⟨n, precision n⟩) ()).map Prod.fst
  let Good : Set (List (List Bool)) := {L : List (List Bool) |
    (∀ x : BitString n, 1 / 2 + 1 / (precision n : ℝ) ≤ agreement (B n) x → List.ofFn x ∈ L) ∧
    (∀ x : BitString n, List.ofFn x ∈ L →
      1 / 2 + 1 / (2 * (precision n : ℝ)) ≤ agreement (B n) x) ∧
    L.Nodup ∧ L.length ≤ (precision n) ^ 2}
  have hgood := oracleListDecodePruned_bitStringOracle_simultaneous_success_ge_half
    ⟨n, precision n⟩ (hprec n) (B n)
  have hcompl : p.toOuterMeasure Goodᶜ ≤ (1 / 2 : ℝ≥0∞) := by
    have hsum : p.toOuterMeasure Good + p.toOuterMeasure Goodᶜ = 1 :=
      Probability.PMF.toOuterMeasure_add_compl_ennreal p Good
    have hle : (1 / 2 : ℝ≥0∞) + p.toOuterMeasure Goodᶜ ≤ (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := by
      calc (1 / 2 : ℝ≥0∞) + p.toOuterMeasure Goodᶜ
          ≤ p.toOuterMeasure Good + p.toOuterMeasure Goodᶜ := add_le_add hgood le_rfl
        _ = 1 := hsum
        _ = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := (ENNReal.add_halves 1).symm
    exact (ENNReal.add_le_add_iff_left (by simp)).mp hle
  rw [PMF.toOuterMeasure_map_apply] at hcompl
  simp only [Good, Set.compl_ofPred, Set.preimage_ofPred_eq] at hcompl
  refine (succProbability_map_decide_not_le _ _ _ (by norm_num) hcompl).trans_eq ?_
  rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, ← one_div]

/-- Concrete `Game.SuccWithin` `1 / 2` bound for `listDecodePrunedFailureGame` over any oracle
class `Within` whenever `0 < precision n` for all `n`. -/
theorem listDecodePrunedFailure_succWithin {Resource : Type*} (precision : ℕ → ℕ)
    (hprec : ∀ n, 0 < precision n)
    (Within : ℕ → Resource → (∀ n, BitString n → Bool) → Prop) :
    Game.SuccWithin (listDecodePrunedFailureGame precision) Within (fun _ _ => 1 / 2) :=
  fun n _ B _ => succProbability_listDecodePrunedFailureGame_le_half precision hprec B n

/-! ### 4. Sharpness, concrete attacks, and essential boundary witnesses -/

/-- Certified trivial identity inverter returning its image word unchanged. -/
def trivialInverter : Inverter := fun _ y => pure y

/-- `trivialInverter` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_trivialInverter : IsPPT encBits trivialInverter := by
  unfold trivialInverter
  ppt

/-- Against `id`, `trivialInverter` wins `inversionGame` with probability `1` at every `n`. -/
theorem succProbability_inversionGame_id_trivialInverter (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame id trivialInverter n)) = 1 := by
  have heval := eval_inversionGame_of_rightInverse id (fun _ y => y) (fun _ => rfl) n
  unfold trivialInverter
  rw [heval]
  simp [Game.succProbability]

/-- Concrete security break: `inversionGame id` cannot satisfy `Game.SuccWithin` below `1` for
any resource predicate admitting `trivialInverter`. -/
theorem not_succWithin_inversionGame_id {Resource : Type*}
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r trivialInverter) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun I m => ProbComp.eval (inversionGame id I m)) Within ε := by
  intro h
  have hle := h n r trivialInverter hadm
  rw [succProbability_inversionGame_id_trivialInverter] at hle
  exact hlt.not_ge hle

/-- Explicit parity predictor for the identity function `id`: take the inner product of the first
`n` bits (the image `id x`) with the remaining bits (`query`). -/
def idParityPredictor : Distinguisher :=
  fun n y => pure (listDot (y.take n) (y.drop n))

/-- `idParityPredictor` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_idParityPredictor : IsPPT encBool idParityPredictor := by
  unfold idParityPredictor
  ppt

/-- Against `id`, `idParityPredictor` guesses `listDot x query` correctly with probability `1`. -/
theorem eval_parityPredictionGame_id_idParityPredictor (n : ℕ) :
    ProbComp.eval (parityPredictionGame id idParityPredictor n) = PMF.pure true := by
  simp only [parityPredictionGame, idParityPredictor, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
    (PMF.bind_const _ _)
  have hlen : x.length = n := BitString.length_of_mem_support_uniformList hx
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun q _ => ?_).trans
    (PMF.bind_const _ _)
  simp [hlen]

/-- `idParityPredictor` achieves exact advantage `1 / 2` in `parityPredictionGame id`. -/
theorem advantage_parityPredictionGame_id_idParityPredictor (n : ℕ) :
    Game.advantage (ProbComp.eval (parityPredictionGame id idParityPredictor n))
      (PMF.uniformOfFintype Bool) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [eval_parityPredictionGame_id_idParityPredictor, Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability, PMF.pure_apply_self,
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

/-- Concrete parity-unpredictability break: `parityPredictionGame id` cannot satisfy
`Game.IndistinguishableWithin` below `1 / 2` for any resource predicate admitting
`idParityPredictor`. -/
theorem not_indistinguishableWithin_parityPrediction_id {Resource : Type*}
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r idParityPredictor) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (parityPredictionGame id P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  intro h
  have hle := h n r idParityPredictor hadm
  rw [advantage_parityPredictionGame_id_idParityPredictor] at hle
  exact hlt.not_ge hle

/-- Explicit distinguisher for `generator id`: verify that the trailing bit matches
`paddedPredicate` evaluated on the `n`-bit prefix. -/
def paddedIdDistinguisher : Distinguisher :=
  fun n y => pure (decide (y.drop n == [paddedPredicate (y.take n)]))

/-- `paddedIdDistinguisher` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_paddedIdDistinguisher : IsPPT encBool paddedIdDistinguisher := by
  unfold paddedIdDistinguisher paddedPredicate
  ppt

private theorem paddedFunction_id (seed : List Bool) : paddedFunction id seed = seed := by
  simp [paddedFunction]

/-- `paddedIdDistinguisher` accepts `generator id` with probability `1` and uniform `(n + 1)`-bit
words with probability `1 / 2`, achieving exact distinguishing advantage `1 / 2`. -/
theorem advantage_generator_id_paddedIdDistinguisher (n : ℕ) :
    Game.advantage (ProbComp.eval (prgRealGame (generator id) paddedIdDistinguisher n))
      (distinguishingGame (BitString.uniformList (n + 1)) (paddedIdDistinguisher n)) = 1 / 2 := by
  have hreal :
      ProbComp.eval (prgRealGame (generator id) paddedIdDistinguisher n) = PMF.pure true := by
    rw [eval_prgRealGame, distinguishingGame_eq_bind, generatorEnsemble,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_map]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s hs => ?_).trans
      (PMF.bind_const _ _)
    have hlen : s.length = n := BitString.length_of_mem_support_uniformList hs
    simp [generator, paddedFunction_id, paddedIdDistinguisher, ProbComp.eval_pure, hlen]
  have hideal : Game.succProbability
      (distinguishingGame (BitString.uniformList (n + 1)) (paddedIdDistinguisher n)) = 1 / 2 := by
    rw [distinguishingGame_eq_bind, BitString.uniformList_snoc n,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
    have hstep : ∀ s ∈ (BitString.uniformList n).support,
        ((PMF.map (fun bit => s ++ [bit]) (PMF.uniformOfFintype Bool)).bind fun word =>
          ProbComp.eval (paddedIdDistinguisher n word)) = PMF.uniformOfFintype Bool := by
      intro s hs
      have hlen : s.length = n := BitString.length_of_mem_support_uniformList hs
      rw [PMF.bind_map]
      ext c
      simp only [Function.comp_def, paddedIdDistinguisher, ProbComp.eval_pure, PMF.bind_apply,
        PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
      rw [← hlen, List.take_left, List.drop_left]
      rcases hp : paddedPredicate s with _ | _ <;> cases c <;> simp [hp]
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool) hstep,
      PMF.bind_const]
    apply NNReal.coe_injective
    rw [Game.coe_succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  apply NNReal.coe_injective
  rw [Game.coe_advantage, hreal, hideal, Game.coe_succProbability, PMF.pure_apply_self]
  simp
  norm_num

/-- Concrete PRG separation: `generator id` cannot satisfy `Game.IndistinguishableWithin` below
`1 / 2` for any resource predicate admitting `paddedIdDistinguisher`. -/
theorem not_indistinguishableWithin_generator_id {Resource : Type*}
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r paddedIdDistinguisher) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame (generator id) D m))
        (fun D m => distinguishingGame (BitString.uniformList (m + 1)) (D m)) Within ε := by
  intro h
  have hle := h n r paddedIdDistinguisher hadm
  rw [advantage_generator_id_paddedIdDistinguisher] at hle
  exact hlt.not_ge hle

/-- **Essential `0 < k` boundary witness for finite decoding:** for `n > 0` and the all-ones
string `x = fun _ => true`, a perfect parity predictor `fun r => x ⬝ᵥ r` has agreement `1`, yet
with `k = 0` base masks `decode (fun r => x ⬝ᵥ r) 0` misses `x` with probability `1` (proving
`hk : 0 < k` in `decode_failure_le` cannot be removed). -/
theorem decode_parity_zero_masks_failure {n : ℕ} (hn : 0 < n) :
    let x : BitString n := fun _ => true
    agreement (fun r => x ⬝ᵥ r) x = 1 ∧
      (decode (fun r => x ⬝ᵥ r) 0).toOuterMeasure
        {list : Finset (BitString n) | x ∉ list} = 1 := by
  intro x
  refine ⟨?_, ?_⟩
  · rw [agreement_eq_probability]
    have hmap : (PMF.uniformOfFintype (BitString n)).map (fun r => (x ⬝ᵥ r) == (x ⬝ᵥ r)) =
        PMF.pure true := by
      rw [show (fun r : BitString n => (x ⬝ᵥ r) == (x ⬝ᵥ r)) = Function.const _ true from
        funext fun _ => by simp]
      exact PMF.map_const (PMF.uniformOfFintype (BitString n)) true
    rw [hmap, PMF.pure_apply_self, ENNReal.toReal_one]
  · rw [decode, PMF.toOuterMeasure_map_apply]
    have hsub : ∀ masks : Fin 0 → BitString n,
        x ∉ candidates (fun r => x ⬝ᵥ r) masks := by
      intro masks hmem
      rw [candidates, Finset.mem_image] at hmem
      rcases hmem with ⟨g, _, hg⟩
      have hcoord : candidate (fun r => x ⬝ᵥ r) masks g ⟨0, hn⟩ = x ⟨0, hn⟩ :=
        congrFun hg ⟨0, hn⟩
      have hempty : nonemptySubsets 0 = ∅ := by
        ext s
        simp [nonemptySubsets, Subsingleton.elim s ∅]
      have hfalse : candidate (fun r => x ⬝ᵥ r) masks g ⟨0, hn⟩ = false := by
        simp [candidate, hempty, strictMajorityOn]
      rw [hfalse] at hcoord
      simp [x] at hcoord
    have heq : (candidates fun r => x ⬝ᵥ r) ⁻¹' {list : Finset (BitString n) | x ∉ list} =
        Set.univ := Set.eq_univ_of_forall hsub
    rw [heq, PMF.toOuterMeasure_apply]
    simp

/-- **Essential `0 < precision` boundary witness for pruned list decoding:** at `precision = 0`
and `n = 1` against the constant-`false` oracle, `listDecodePrunedFailureGame` fails with
probability `1` (refuting `Game.SuccWithin` below `1`, showing `0 < precision n` in
`listDecodePrunedFailure_succWithin` is non-removable). -/
theorem succProbability_listDecodePrunedFailureGame_precision_zero :
    Game.succProbability
      (listDecodePrunedFailureGame (fun _ => 0) (fun _ _ => false) 1) = 1 := by
  classical
  let B : ∀ n, BitString n → Bool := fun _ _ => false
  have hagree : agreement (B 1) (fun _ => false) = 1 := by
    rw [agreement_eq_probability]
    have hconst : (fun r : BitString 1 => (B 1 r) == ((fun _ => false) ⬝ᵥ r)) =
        Function.const _ true := by
      ext r
      simp only [B, dotProduct]
      cases r 0 <;> rfl
    have hmap : (PMF.uniformOfFintype (BitString 1)).map
        (fun r => (B 1 r) == ((fun _ => false) ⬝ᵥ r)) = PMF.pure true := by
      rw [hconst]
      exact PMF.map_const (PMF.uniformOfFintype (BitString 1)) true
    rw [hmap, PMF.pure_apply_self, ENNReal.toReal_one]
  have hfail : ∀ res : List (List Bool) × Unit,
      ¬ ((∀ x : BitString 1,
          1 / 2 + 1 / ((0 : ℕ) : ℝ) ≤ agreement (B 1) x → List.ofFn x ∈ res.1) ∧
        (∀ x : BitString 1, List.ofFn x ∈ res.1 →
          1 / 2 + 1 / (2 * ((0 : ℕ) : ℝ)) ≤ agreement (B 1) x) ∧
        res.1.Nodup ∧ res.1.length ≤ (0 : ℕ) ^ 2) := by
    rintro res ⟨hcomp, _, _, hlen⟩
    have hmem : List.ofFn (fun _ : Fin 1 => false) ∈ res.1 :=
      hcomp (fun _ => false) (by rw [hagree]; norm_num)
    have hnil : res.1 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using hlen))
    rw [hnil] at hmem
    simp at hmem
  have hmap : listDecodePrunedFailureGame (fun _ => 0) B 1 = PMF.pure true := by
    refine Eq.trans ?_ (PMF.map_const
      (ProbOracleComp.runWith (bitStringOracle (B 1)) (oracleListDecodePruned ⟨1, 0⟩) ()) true)
    unfold listDecodePrunedFailureGame
    dsimp only
    congr 1
    exact funext fun res => @decide_eq_true _ (Classical.propDecidable _) (hfail res)
  change Game.succProbability (listDecodePrunedFailureGame (fun _ => 0) B 1) = 1
  rw [hmap]
  simp [Game.succProbability]

end Cslib.Crypto.GoldreichLevin
