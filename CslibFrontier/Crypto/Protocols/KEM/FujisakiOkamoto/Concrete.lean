/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NoCheck
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.SpreadNecessity

/-!
# Concrete ROM Game Hops and Refutations for Fujisaki–Okamoto KEM Transforms

This module lifts the unconditional Random Oracle Model (ROM) Fujisaki–Okamoto (FO) game hops of
[HofheinzHoevelmannsKiltz2017] and [GlabushHoevelmannsStebila2025] into resource-indexed
`Game.IndistinguishableWithin` bounds, query-budget predicates on growing families, a growing-family
asymptotic recovery theorem, and concrete non-vacuity refutations.

Computational `(t, q, ε)` reduction wrappers on top of `WordPKE` or opaque reduction schedules are
intentionally omitted here pending a general concrete time/query tracking mechanism (tracking issue
`#5285`); for uniform strict-PPT asymptotic headlines on `WordPKE`, see
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordSecurity`.

## Main definitions

* `saltedCorrBound`: concrete salted-FO correctness-hop bound `(qRO + qD) * δ`.
* `WithinROQueries`, `WithinROFullQueries`: deterministic ROM query-budget predicates on `n`-indexed
  adversary families.
* `WithinSaltedQueries`: salted-FO joint-oracle and decapsulation query-budget predicate on
  `n`-indexed randomized adversary families.

## Main results

* `negligible_saltedCorrBound`: negligibility of `saltedCorrBound` along polynomially bounded
  `(qRO, qD)` schedules when `δ` is negligible.
* `indistinguishableWithin_eagerIndCcaBotGame_simBotGame`: concrete `FO^⊥` CVO + correctness hop
  (`(qG + qH + 1) * δ n + qD * 2 ^ (-γ n)`) under `WithinROFullQueries`.
* `indistinguishableWithin_salted_realHandler_simHandler` and
  `indistinguishable_salted_realHandler_simHandler_of_negligible`: concrete salted-FO `CORR` hop
  (`saltedCorrBound (δ n) qRO qD`) and growing-family asymptotic recovery.
* `not_indistinguishableWithin_unspreadScheme_bot`: concrete refutation of the `FO^⊥`
  real-vs-simulator hop without `γ`-spreadness via `probeDecapsAdv` at `(0, 0, 1)`.
* `not_indistinguishableWithin_leakyPKE_noCheck`: concrete refutation of `FO-notbot` without the
  `T` re-encryption check via `leakAdv` at `(0, k n + 1)`.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, 2 November 2021),
  Theorems 3.2, 3.3, 3.4 and §3.3.
* [L. Glabush, K. Hövelmanns, D. Stebila, *Tight Multi-challenge Security Reductions for Key
  Encapsulation Mechanisms*][GlabushHoevelmannsStebila2025], Theorem 11 and Figure 11.
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto

open Probability
open scoped NNReal

/-! ### Section 1: Salted-FO Correctness Bound and Query-Budget Predicates -/

/-- Concrete salted-FO `CORR` hop bound `(qRO + qD) * δ`. -/
@[expose] def saltedCorrBound (δ : ℝ≥0) (qRO qD : ℕ) : ℝ≥0 :=
  ((qRO + qD : ℕ) : ℝ≥0) * δ

/-- Negligibility of `saltedCorrBound` along polynomially bounded `(qRO, qD)` schedules when `δ`
is negligible. -/
theorem negligible_saltedCorrBound {qRO qD : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    (hqRO : PolynomiallyBounded qRO) (hqD : PolynomiallyBounded qD) (hδ : Negligible δ) :
    Negligible fun n => saltedCorrBound (δ n) (qRO n) (qD n) :=
  hδ.polynomiallyBounded_mul (hqRO.add hqD)

/-- Query budget `(qG, qH)` on `G` and `H` at security parameter `n` for an `n`-indexed family of
deterministic ROM adversaries. -/
@[expose] def WithinROQueries {PK M R CT K : ℕ → Type} (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) : Prop :=
  ROQueryBounds (A n) r.1 r.2

/-- Full query budget `(qG, qH, qD)` on `G`, `H`, and decapsulation at security parameter `n` for
an `n`-indexed family of deterministic ROM adversaries. -/
@[expose] def WithinROFullQueries {PK M R CT K : ℕ → Type} (n : ℕ) :
    ℕ × ℕ × ℕ → (∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) → Prop
  | (qG, qH, qD), A => ROFullQueryBounds (A n) qG qH qD

/-- Separate joint-oracle and decapsulation query budgets `(qRO, qD)` at security parameter `n` for
an `n`-indexed family of salted-FO randomized adversaries. -/
@[expose] def WithinSaltedQueries
    {PK JointPrefix M Salt RejectPrefix Sigma CT K R : ℕ → Type}
    (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ k, Salted.RandomizedAdversary (PK k) (JointPrefix k) (M k) (Salt k)
      (RejectPrefix k) (Sigma k) (CT k) (K k) (R k)) : Prop :=
  (A n).QueryBounded r.1 r.2

/-! ### Section 2: Unconditional Concrete ROM Game Hops (`FO^⊥` and Salted FO) -/

section ConcreteHops

variable {PK SK M R CT K : ℕ → Type}
variable [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (CT n)]

/-- **Concrete `FO^⊥` CVO + correctness hop (`Game.IndistinguishableWithin`)**: for any
`δ`-correct and `γ`-spread growing family of FO schemes, `eagerIndCcaBotGame` and `simBotGame`
are within `(qG + qH + 1) * δ n + qD * 2 ^ (-γ n)` under `WithinROFullQueries`. -/
theorem indistinguishableWithin_eagerIndCcaBotGame_simBotGame
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Fintype (CT n)] [∀ n, Finite (K n)]
    (S : ∀ n, Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n))
    {δ : ℕ → ℝ≥0} {γ : ℕ → ℝ}
    (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n)) (hγ : ∀ n, (S n).pke.GammaSpread (γ n))
    (b : Bool) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        (S n).eagerIndCcaBotGame (A n) b)
      (fun A n => ProbComp.eval ((S n).simBotGame (A n) b))
      WithinROFullQueries
      (fun n (qG, qH, qD) =>
        ((qG + qH + 1 : ℕ) : ℝ≥0) * δ n + (qD : ℝ≥0) * (2 : ℝ≥0) ^ (-γ n)) := by
  intro n ⟨qG, qH, qD⟩ A hq
  rw [← NNReal.coe_le_coe]
  simpa [NNReal.coe_rpow] using
    (S n).advantage_eagerIndCcaBotGame_simBotGame_le (A n) hq (hδ n) (hγ n) b

end ConcreteHops

section SaltedConcrete

variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : ℕ → Type}

/-- **Concrete salted-FO `CORR` hop (`Game.IndistinguishableWithin`)**: for any growing `δ`-correct
family of salted FO schemes ([GlabushHoevelmannsStebila2025], Theorem 11 / Fig. 11), the real and
keyless randomized handlers are within `(qRO + qD) * δ n` under `WithinSaltedQueries`. -/
theorem indistinguishableWithin_salted_realHandler_simHandler
    [∀ n, Finite (JointPrefix n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    [∀ n, Finite (Salt n)] [∀ n, Finite (RejectPrefix n)] [∀ n, Finite (Sigma n)]
    [∀ n, Finite (CT n)] [∀ n, Finite (K n)] [∀ n, Finite (R n)]
    [∀ n, DecidableEq (Salted.JointInput (JointPrefix n) (M n) (Salt n))]
    [∀ n, DecidableEq (Salted.RejectionInput (RejectPrefix n) (Sigma n) (CT n) (Salt n))]
    [∀ n, DecidableEq (Salted.Ciphertext (CT n) (Salt n))]
    (S : ∀ n, Salted.Scheme (PK n) (SK n) (M n) (R n) (CT n)
      (JointPrefix n) (Salt n) (RejectPrefix n) (Sigma n) (K n))
    (challengeSetup : ∀ n, PK n → ProbComp (Salted.Ciphertext (CT n) (Salt n) × K n))
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n)) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, Salted.RandomizedAdversary (PK k) (JointPrefix k) (M k) (Salt k)
        (RejectPrefix k) (Sigma k) (CT k) (K k) (R k)) n =>
        (S n).randomizedRealHandlerGame (challengeSetup n) (A n))
      (fun A n => (S n).randomizedSimHandlerGame (challengeSetup n) (A n))
      WithinSaltedQueries
      (fun n (qRO, qD) => saltedCorrBound (δ n) qRO qD) := by
  intro n ⟨qRO, qD⟩ A hq
  rw [← NNReal.coe_le_coe]
  simpa [saltedCorrBound] using
    (S n).advantage_randomizedRealHandler_simHandler_le (challengeSetup n) (A n) hq (hδ n)

/-- **Growing-family asymptotic recovery for the salted-FO `CORR` hop**: when `δ` is negligible,
any family of salted-FO adversaries with eventually polynomially bounded `(qRO, qD)` query
schedules has negligible distinguishing advantage between `randomizedRealHandlerGame` and
`randomizedSimHandlerGame`. -/
theorem indistinguishable_salted_realHandler_simHandler_of_negligible
    [∀ n, Finite (JointPrefix n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    [∀ n, Finite (Salt n)] [∀ n, Finite (RejectPrefix n)] [∀ n, Finite (Sigma n)]
    [∀ n, Finite (CT n)] [∀ n, Finite (K n)] [∀ n, Finite (R n)]
    [∀ n, DecidableEq (Salted.JointInput (JointPrefix n) (M n) (Salt n))]
    [∀ n, DecidableEq (Salted.RejectionInput (RejectPrefix n) (Sigma n) (CT n) (Salt n))]
    [∀ n, DecidableEq (Salted.Ciphertext (CT n) (Salt n))]
    (S : ∀ n, Salted.Scheme (PK n) (SK n) (M n) (R n) (CT n)
      (JointPrefix n) (Salt n) (RejectPrefix n) (Sigma n) (K n))
    (challengeSetup : ∀ n, PK n → ProbComp (Salted.Ciphertext (CT n) (Salt n) × K n))
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n)) (hδneg : Negligible δ) :
    Game.Indistinguishable
      (fun (A : ∀ k, Salted.RandomizedAdversary (PK k) (JointPrefix k) (M k) (Salt k)
        (RejectPrefix k) (Sigma k) (CT k) (K k) (R k)) n =>
        (S n).randomizedRealHandlerGame (challengeSetup n) (A n))
      (fun A n => (S n).randomizedSimHandlerGame (challengeSetup n) (A n))
      (fun A => ∃ qRO qD : ℕ → ℕ, PolynomiallyBounded qRO ∧ PolynomiallyBounded qD ∧
        ∀ᶠ n in Filter.atTop, (A n).QueryBounded (qRO n) (qD n)) := by
  refine (indistinguishableWithin_salted_realHandler_simHandler
      S challengeSetup hδ).indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (fun A ⟨qRO, qD, hqRO, hqD, hbounds⟩ =>
      ⟨fun n => (qRO n, qD n), ⟨hqRO, hqD⟩, hbounds⟩)
    (fun r ⟨hqRO, hqD⟩ => negligible_saltedCorrBound hqRO hqD hδneg)

end SaltedConcrete

/-! ### Section 3: Concrete Non-Vacuity Refutations (`SpreadNecessity` and `NoCheck`) -/

section Refutations

/-- **Concrete spread-necessity refutation (`¬ Game.IndistinguishableWithin`)**: for any
`unspreadScheme` family over uniform message spaces `M n`, the 1-decapsulation-query adversary
`probeDecapsAdv` (`(qG, qH, qD) = (0, 0, 1)`) refutes any concrete real-vs-simulator bound
strictly smaller than `1 - 1 / |M n|`. -/
theorem not_indistinguishableWithin_unspreadScheme_bot
    {PK SK M R CT K : ℕ → Type}
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (CT n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Fintype (CT n)] [∀ n, Finite (K n)]
    (P : ∀ n, ExplicitCoinPKE (PK n) (SK n) (M n) (R n) (CT n))
    (m₀ : ∀ n, M n) (sampleMsg : ∀ n, ProbComp (M n)) (sampleKey : ∀ n, ProbComp (K n))
    (hmsg : ∀ n, ProbComp.eval (sampleMsg n) = PMF.uniformOfFintype (M n))
    (b : Bool) {ε : ℕ → ℕ × ℕ × ℕ → ℝ≥0} {n : ℕ}
    (hlt : (ε n (0, 0, 1) : ℝ) < 1 - 1 / Fintype.card (M n)) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (Option (CT k)) (K k)) k =>
        (unspreadScheme (P k) (m₀ k) (sampleMsg k) (sampleKey k)).eagerIndCcaBotGame (A k) b)
      (fun A k =>
        ProbComp.eval
          ((unspreadScheme (P k) (m₀ k) (sampleMsg k) (sampleKey k)).simBotGame (A k) b))
      WithinROFullQueries ε := by
  intro hind
  have hle : (Game.advantage
      ((unspreadScheme (P n) (m₀ n) (sampleMsg n) (sampleKey n)).eagerIndCcaBotGame
        probeDecapsAdv b)
      (ProbComp.eval
        ((unspreadScheme (P n) (m₀ n) (sampleMsg n) (sampleKey n)).simBotGame
          probeDecapsAdv b)) : ℝ) ≤ (ε n (0, 0, 1) : ℝ) := by
    exact_mod_cast hind n (0, 0, 1) (fun _ => probeDecapsAdv) roFullQueryBounds_probeDecapsAdv
  rw [advantage_eagerIndCcaBotGame_simBotGame_probeDecapsAdv
    (P n) (m₀ n) (sampleMsg n) (sampleKey n) (hmsg n) b] at hle
  linarith

/-- **Concrete re-encryption-check necessity refutation (`¬ Game.IndistinguishableWithin`)**:
without the `T` re-encryption check (`Scheme.eagerNoCheckGame`), `leakAdv` (`(qG, qH) =
(0, k n + 1)`) refutes any concrete IND-CCA bound strictly smaller than
`1 - (k n + 1) / |K n|` over `leakyPKE (P n)`. -/
theorem not_indistinguishableWithin_leakyPKE_noCheck
    {PK SK R CT K : ℕ → Type} (k : ℕ → ℕ)
    [∀ n, DecidableEq (CT n)]
    [∀ n, Finite (R n)] [∀ n, Fintype (CT n)] [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (P : ∀ n, ExplicitCoinPKE (PK n) (SK n) (Fin (k n) → Bool) (R n) (CT n))
    (sampleMsg : ∀ n, ProbComp (Fin (k n) → Bool)) (sampleKey : ∀ n, ProbComp (K n))
    (hkey : ∀ n, ProbComp.eval (sampleKey n) = PMF.uniformOfFintype (K n))
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (P n).keyGen).support → ∀ m,
      ∀ r ∈ (ProbComp.eval (P n).sampleCoins).support, (P n).dec sk ((P n).encDet pk m r) = some m)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} {n : ℕ}
    (hlt : (ε n (0, k n + 1) : ℝ) < 1 - ((k n : ℝ) + 1) / Fintype.card (K n)) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ j, ROAdversary (PK j) (Fin (k j) → Bool) (R j)
        (CT j × Option (Fin (k j))) (K j)) j =>
        (⟨leakyPKE (P j), sampleMsg j, sampleKey j⟩ :
          Scheme (PK j) (SK j) (Fin (k j) → Bool) (R j)
            (CT j × Option (Fin (k j))) (K j)).eagerNoCheckGame (A j) false)
      (fun A j =>
        (⟨leakyPKE (P j), sampleMsg j, sampleKey j⟩ :
          Scheme (PK j) (SK j) (Fin (k j) → Bool) (R j)
            (CT j × Option (Fin (k j))) (K j)).eagerNoCheckGame (A j) true)
      WithinROQueries ε := by
  classical
  intro hind
  have hle : (Game.advantage
      ((⟨leakyPKE (P n), sampleMsg n, sampleKey n⟩ :
        Scheme (PK n) (SK n) (Fin (k n) → Bool) (R n)
          (CT n × Option (Fin (k n))) (K n)).eagerNoCheckGame leakAdv false)
      ((⟨leakyPKE (P n), sampleMsg n, sampleKey n⟩ :
        Scheme (PK n) (SK n) (Fin (k n) → Bool) (R n)
          (CT n × Option (Fin (k n))) (K n)).eagerNoCheckGame leakAdv true) : ℝ) ≤
      (ε n (0, k n + 1) : ℝ) := by
    exact_mod_cast hind n (0, k n + 1) (fun _ => leakAdv) roQueryBounds_leakAdv
  have hlb := advantage_eagerNoCheckGame_leakAdv (P n) (sampleMsg n) (sampleKey n)
    (hkey n) (hcorr n)
  linarith

end Refutations

end Cslib.Crypto.Protocols.FujisakiOkamoto
