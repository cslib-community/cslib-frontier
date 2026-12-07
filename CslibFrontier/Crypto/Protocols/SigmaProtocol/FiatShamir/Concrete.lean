/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo

/-!
# Query-bounded concrete bounds for Fiat–Shamir NIZK and parallel repetition

Query-bounded `Game.IndistinguishableWithin` and universal `Game.Indistinguishable` bounds,
parallel-repetition commitment unpredictability tightening, approximate-simulator zero-knowledge
transfer, and parameter-selection bounds for Fiat–Shamir NIZK (`fiatShamirNIZKRealGame`,
`fiatShamirNIZKSimGame`, `fiatShamirNIZKPokGame`, `fiatShamirNIZKRealExtGameOn`).

All bounds in this module are strictly **query-bounded** (`(Qp, Qro)` or `Qro` over abstract
`OracleComp` specifications): no Turing-machine or Word-RAM running-time model (`ComputesInTime`,
`ComputesOracleInTime`) is included, and nothing here certifies efficiency of the simulator
`nizkSimProve` or the rewinding extractors. The zero-knowledge and soundness bounds are query-only
steps toward [BonehShoup2023], Sections 19.6.1 and 20.3.4–20.3.5 (Theorems 20.2 and 20.3, not the
cited results themselves); `#4088` machine-time bounds, `#11047` runtime-aware UC composition, and
`#5293` simulator/extractor efficiency remain open.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.WithinNIZKCalls`,
  `Cslib.Crypto.Protocols.SigmaProtocol.WithinNIZKPlainQueries`,
  `Cslib.Crypto.Protocols.SigmaProtocol.WithinNIZKSimProverCalls`: concrete prover/hash query
  budget predicates for NIZK distinguishers and cheating provers.
* `Cslib.Crypto.Protocols.SigmaProtocol.nizkZKError`,
  `Cslib.Crypto.Protocols.SigmaProtocol.nizkAdaptiveSoundnessError`: explicit non-asymptotic
  Fiat–Shamir NIZK zero-knowledge and false-statement adaptive soundness errors.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.UnpredictableCommitments.parallelRepetition`: `k`-fold
  parallel repetition exponentially tightens `δ`-unpredictable commitments to `δ ^ k` (a step
  toward [BonehShoup2023], Exercise 19.6).
* `Cslib.Crypto.Protocols.SigmaProtocol.closeTo_fiatShamirNIZKSimGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.advantage_fiatShamirNIZKRealGame_simGame_closeTo_le`:
  approximate-simulator statistical distance transfer `(Qp * δsim)` for `fiatShamirNIZKSimGame`.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_zk_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_zk_closeTo_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_zk_parallelRepetition_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_zk_indistinguishable`: query-bounded
  concrete zero-knowledge steps toward [BonehShoup2023], Section 20.3.5 (Theorem 20.3; no
  simulator efficiency claim, `#5293`) and universal `Game.Indistinguishable` recovery.
* `Cslib.Crypto.Protocols.SigmaProtocol.nizkAdaptiveSoundnessError_le_target`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_pokSoundness_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_pokSoundness_parallelRepetition_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_adaptiveSoundness_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_pokSoundness_indistinguishable`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_adaptiveSoundness_indistinguishable`:
  query-bounded false-statement soundness steps toward [BonehShoup2023], Section 20.3.4 (Theorem
  20.2; no extractor efficiency claim, `#5293`), parallel-repetition bounds without `[Inhabited W]`,
  and universal `Game.Indistinguishable` recovery.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.6.1, 20.3.4, and 20.3.5.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability OracleComp
open scoped ENNReal NNReal

section ParallelRepetition

/-- `k`-fold parallel repetition (`SigmaProtocol.parallelRepetition`) tightens commitment
unpredictability from `δ` to `δ ^ k` (step toward [BonehShoup2023], Exercise 19.6). -/
theorem UnpredictableCommitments.parallelRepetition {X Y T C Z : Type}
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop} {δ : ℝ≥0}
    (h : P.UnpredictableCommitments R δ) (k : ℕ) :
    (P.parallelRepetition k).UnpredictableCommitments R (δ ^ k) := by
  intro x y hxy t
  have hmap : ((P.parallelRepetition k).commit x y).map Prod.fst =
      PMF.iid ((P.commit x y).map Prod.fst) k := by
    simp only [SigmaProtocol.parallelRepetition, PMF.map_comp, Function.comp_def, PMF.iid_map]
  rw [hmap, PMF.iid_apply, ENNReal.coe_pow]
  calc (∏ i : Fin k, ((P.commit x y).map Prod.fst) (t i))
      ≤ ∏ _i : Fin k, (δ : ℝ≥0∞) :=
        Finset.prod_le_prod fun i _ => h x y hxy (t i)
    _ = (δ : ℝ≥0∞) ^ k := by simp

end ParallelRepetition

section ResourceBudgets

/-- Concrete `(Qp, Qro)` query-budget predicate for adaptive multi-theorem NIZK distinguishers. -/
@[expose] def WithinNIZKCalls (X Y T C Z : ℕ → Type) (n : ℕ) (r : ℕ × ℕ)
    (D : ∀ m, OracleComp (NIZKDistinguisherSpec (X m) (Y m) (T m) (C m) (Z m)) Bool) : Prop :=
  NIZKCallBounded (D n) r.1 r.2

/-- Concrete `Qro` query-budget predicate for plain NIZK cheating provers on statement `y n`. -/
@[expose] def WithinNIZKPlainQueries (Y T C Z : ℕ → Type) (y : ∀ n, Y n) (n Qro : ℕ)
    (A : ∀ m, NIZKProver (Y m) (T m) (C m) (Z m)) : Prop :=
  ∀ s, IsQueryBounded ((A n).prove (y n) s) Qro

/-- Concrete `(Qp, Qro)` query-budget predicate for adaptive NIZK cheating provers. -/
@[expose] def WithinNIZKSimProverCalls (X Y T C Z : ℕ → Type) (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ m, NIZKSimProver (X m) (Y m) (T m) (C m) (Z m)) : Prop :=
  (A n).CallBounded r.1 r.2

end ResourceBudgets

section NIZKZeroKnowledge

/-- Explicit concrete NIZK zero-knowledge distinguishing error `Qp * (Qp + Qro) * δ`. -/
@[expose] def nizkZKError (Qp Qro : ℕ) (δ : ℝ≥0) : ℝ≥0 :=
  ((Qp * (Qp + Qro) : ℕ) : ℝ≥0) * δ

theorem nizkZKError_mono {Qp₁ Qp₂ Qro₁ Qro₂ : ℕ} {δ₁ δ₂ : ℝ≥0}
    (hQp : Qp₁ ≤ Qp₂) (hQro : Qro₁ ≤ Qro₂) (hδ : δ₁ ≤ δ₂) :
    nizkZKError Qp₁ Qro₁ δ₁ ≤ nizkZKError Qp₂ Qro₂ δ₂ := by
  unfold nizkZKError
  refine mul_le_mul ?_ hδ (by positivity) (by positivity)
  exact_mod_cast Nat.mul_le_mul hQp (Nat.add_le_add hQp hQro)

private theorem closeTo_nizkSimProve {Y T C Z : Type} [Fintype C] [Nonempty C]
    {simulate simulate' : Y → C → PMF (T × Z)} {δsim : ℝ≥0}
    (y : Y)
    (hclose : CloseTo (simulateConversation simulate y) (simulateConversation simulate' y)
      (δsim : ℝ≥0∞))
    (cache : List ((Y × T) × C)) :
    CloseTo (nizkSimProve simulate y cache) (nizkSimProve simulate' y cache) (δsim : ℝ≥0∞) := by
  have h : ∀ sim : Y → C → PMF (T × Z),
      nizkSimProve sim y cache =
        (simulateConversation sim y).map fun v => ((v.1, v.2.2), ((y, v.1), v.2.1) :: cache) := by
    intro sim
    simp [nizkSimProve, simulateConversation, PMF.map_bind]
  rw [h simulate, h simulate']
  exact hclose.map _

/-- Statistical closeness between two `fiatShamirNIZKSimGame` instances whose simulators have
conversations within `δsim` pays at most `Qp * δsim` across `Qp` prove queries. -/
theorem closeTo_fiatShamirNIZKSimGame {X Y T C Z : Type} [DecidableEq Y] [DecidableEq T]
    [Fintype C] [Nonempty C]
    (simulate simulate' : Y → C → PMF (T × Z)) (valid : X → Y → Bool) {δsim : ℝ≥0}
    (hclose : ∀ x y, valid x y = true →
      CloseTo (simulateConversation simulate y) (simulateConversation simulate' y)
        (δsim : ℝ≥0∞))
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp : ℕ}
    (hD : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) D Qp) :
    CloseTo (fiatShamirNIZKSimGame simulate valid D) (fiatShamirNIZKSimGame simulate' valid D)
      ((Qp : ℝ≥0∞) * (δsim : ℝ≥0∞)) := by
  have hstep : ∀ (q : (X × Y) ⊕ (Y × T)) (s : List ((Y × T) × C)),
      CloseTo
        ((nizkSimHandler simulate valid q s).bind fun x => (PMF.pure x.2).map (x.1, ·))
        ((PMF.pure s).bind (nizkSimHandler simulate' valid q))
        (((Sum.elim (fun _ => 1) (fun _ => 0) q : ℕ) : ℝ≥0∞) * (δsim : ℝ≥0∞)) := by
    intro q s
    rcases q with ⟨x, y⟩ | yt
    · by_cases hv : valid x y = true
      · simp only [Sum.elim_inl, Nat.cast_one, one_mul, nizkSimHandler, hv, ↓reduceIte,
          PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_pure,
          PMF.pure_bind, Function.comp_def, Prod.mk.eta]
        exact (closeTo_nizkSimProve y (hclose x y hv) s).bind_left fun r =>
          PMF.pure (some r.1, r.2)
      · simp only [Sum.elim_inl, Nat.cast_one, one_mul, nizkSimHandler, hv, Bool.false_eq_true,
          ↓reduceIte, PMF.map, PMF.pure_bind, Function.comp_def]
        exact (CloseTo.refl _).mono zero_le
    · simp only [Sum.elim_inr, Nat.cast_zero, zero_mul, nizkSimHandler,
        PMF.map, PMF.pure_bind, Function.comp_def, Prod.mk.eta, PMF.bind_pure]
      exact (CloseTo.refl _).mono (le_refl 0)
  have hsim := closeTo_run_interpret_simulation (Sum.elim (fun _ => 1) (fun _ => 0))
    (nizkSimHandler simulate valid) (nizkSimHandler simulate' valid) PMF.pure
    (δsim : ℝ≥0∞) hstep D hD []
  simp only [PMF.pure_bind] at hsim
  have hfin : (fiatShamirNIZKSimGame simulate valid D) =
      ((interpret (nizkSimHandler simulate valid) D).run []).map Prod.fst := rfl
  have hfin' : (fiatShamirNIZKSimGame simulate' valid D) =
      ((interpret (nizkSimHandler simulate' valid) D).run []).map Prod.fst := rfl
  rw [hfin, hfin']
  have hleft :
      (((interpret (nizkSimHandler simulate valid) D).run []).bind fun x =>
          (PMF.pure x.2).map (x.1, ·)).map Prod.fst =
        ((interpret (nizkSimHandler simulate valid) D).run []).map Prod.fst := by
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  have hbind := hsim.map Prod.fst
  rwa [hleft] at hbind

/-- Concrete query-only NIZK zero-knowledge step toward [BonehShoup2023], Section 20.3.5 (Theorem
20.3, not the cited result; no simulator efficiency claim, `#5293`) against any approximate
simulator `simulate'` within `δsim` of the exact `SpecialHVZK` simulator `simulate`. -/
theorem advantage_fiatShamirNIZKRealGame_simGame_closeTo_le {X Y T C Z : Type}
    [DecidableEq Y] [DecidableEq T] [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop}
    {simulate simulate' : Y → C → PMF (T × Z)} {valid : X → Y → Bool} {δ δsim : ℝ≥0}
    (hvalid : ∀ x y, valid x y = true → R x y)
    (hHVZK : P.SpecialHVZK R simulate)
    (hUnpred : P.UnpredictableCommitments R δ)
    (hclose : ∀ x y, valid x y = true →
      CloseTo (simulateConversation simulate y) (simulateConversation simulate' y)
        (δsim : ℝ≥0∞))
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro) :
    Game.advantage (fiatShamirNIZKRealGame P valid D)
        (fiatShamirNIZKSimGame simulate' valid D) ≤
      nizkZKError Qp Qro δ + (Qp : ℝ≥0) * δsim := by
  have h₁ := advantage_fiatShamirNIZKRealGame_simGame_le hvalid hHVZK hUnpred hD
  have h₂ : Game.advantage (fiatShamirNIZKSimGame simulate valid D)
      (fiatShamirNIZKSimGame simulate' valid D) ≤ (Qp : ℝ≥0) * δsim :=
    Game.closeTo_iff_advantage_le.mp (by
      simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
        closeTo_fiatShamirNIZKSimGame simulate simulate' valid hclose hD.1)
  have htri := Game.advantage_triangle (fiatShamirNIZKRealGame P valid D)
    (fiatShamirNIZKSimGame simulate valid D) (fiatShamirNIZKSimGame simulate' valid D)
  have hadd : nizkZKError Qp Qro δ + (Qp : ℝ≥0) * δsim =
      ((Qp : ℝ≥0) * ((Qp : ℝ≥0) + (Qro : ℝ≥0)) * δ) + (Qp : ℝ≥0) * δsim := by
    simp [nizkZKError]
  rw [hadd]
  exact htri.trans (add_le_add h₁ h₂)

/-- Concrete `(Qp, Qro)` `Game.IndistinguishableWithin` zero-knowledge step toward [BonehShoup2023],
Section 20.3.5 (Theorem 20.3, not the cited result; query-only with no simulator efficiency claim,
`#5293`) for `fiatShamirNIZKRealGame` vs `fiatShamirNIZKSimGame`. -/
theorem fiatShamirNIZK_zk_within {X Y T C Z : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R : ∀ n, X n → Y n → Prop)
    (simulate : ∀ n, Y n → C n → PMF (T n × Z n))
    (valid : ∀ n, X n → Y n → Bool) (δ : ℕ → ℝ≥0)
    (hvalid : ∀ n x y, valid n x y = true → R n x y)
    (hHVZK : ∀ n, (P n).SpecialHVZK (R n) (simulate n))
    (hUnpred : ∀ n, (P n).UnpredictableCommitments (R n) (δ n)) :
    Game.IndistinguishableWithin
      (fun D n => fiatShamirNIZKRealGame (P n) (valid n) (D n))
      (fun D n => fiatShamirNIZKSimGame (simulate n) (valid n) (D n))
      (WithinNIZKCalls X Y T C Z)
      (fun n r => nizkZKError r.1 r.2 (δ n)) := by
  intro n r D hD
  simpa only [nizkZKError, Nat.cast_mul, Nat.cast_add] using
    advantage_fiatShamirNIZKRealGame_simGame_le (hvalid n) (hHVZK n) (hUnpred n) hD

/-- Concrete `(Qp, Qro)` `Game.IndistinguishableWithin` zero-knowledge step (query-only with no
simulator efficiency claim, `#5293`) against an approximate simulator family `simulate'`. -/
theorem fiatShamirNIZK_zk_closeTo_within {X Y T C Z : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R : ∀ n, X n → Y n → Prop)
    (simulate simulate' : ∀ n, Y n → C n → PMF (T n × Z n))
    (valid : ∀ n, X n → Y n → Bool) (δ δsim : ℕ → ℝ≥0)
    (hvalid : ∀ n x y, valid n x y = true → R n x y)
    (hHVZK : ∀ n, (P n).SpecialHVZK (R n) (simulate n))
    (hUnpred : ∀ n, (P n).UnpredictableCommitments (R n) (δ n))
    (hclose : ∀ n x y, valid n x y = true →
      CloseTo (simulateConversation (simulate n) y) (simulateConversation (simulate' n) y)
        (δsim n : ℝ≥0∞)) :
    Game.IndistinguishableWithin
      (fun D n => fiatShamirNIZKRealGame (P n) (valid n) (D n))
      (fun D n => fiatShamirNIZKSimGame (simulate' n) (valid n) (D n))
      (WithinNIZKCalls X Y T C Z)
      (fun n r => nizkZKError r.1 r.2 (δ n) + (r.1 : ℝ≥0) * δsim n) := by
  intro n r D hD
  exact advantage_fiatShamirNIZKRealGame_simGame_closeTo_le (hvalid n) (hHVZK n) (hUnpred n)
    (hclose n) hD

/-- `k`-fold parallel-repetition query-bounded Fiat–Shamir NIZK zero-knowledge step toward
[BonehShoup2023], Section 20.3.5 (Theorem 20.3, not the cited result; no simulator efficiency
claim, `#5293`), with exponentially tightened error `nizkZKError Qp Qro (δ n ^ k n)`. -/
theorem fiatShamirNIZK_zk_parallelRepetition_within {X Y T C Z : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R : ∀ n, X n → Y n → Prop)
    (simulate : ∀ n, Y n → C n → PMF (T n × Z n))
    (valid : ∀ n, X n → Y n → Bool) (δ : ℕ → ℝ≥0) (k : ℕ → ℕ)
    (hvalid : ∀ n x y, valid n x y = true → R n x y)
    (hHVZK : ∀ n, (P n).SpecialHVZK (R n) (simulate n))
    (hUnpred : ∀ n, (P n).UnpredictableCommitments (R n) (δ n)) :
    Game.IndistinguishableWithin
      (fun D n => fiatShamirNIZKRealGame ((P n).parallelRepetition (k n)) (valid n) (D n))
      (fun D n => fiatShamirNIZKSimGame (parallelSimulate (simulate n) (k n)) (valid n) (D n))
      (WithinNIZKCalls X Y (fun n => Fin (k n) → T n) (fun n => Fin (k n) → C n)
        (fun n => Fin (k n) → Z n))
      (fun n r => nizkZKError r.1 r.2 (δ n ^ k n)) :=
  fiatShamirNIZK_zk_within (fun n => (P n).parallelRepetition (k n)) R
    (fun n => parallelSimulate (simulate n) (k n)) valid (fun n => δ n ^ k n) hvalid
    (fun n => parallelRepetition_specialHVZK (hHVZK n))
    (fun n => (hUnpred n).parallelRepetition (k n))

/-- Universal asymptotic `Game.Indistinguishable` Fiat–Shamir NIZK zero-knowledge step toward
[BonehShoup2023], Theorem 20.3 (not the cited result; query-only across all polynomially
query-bounded distinguishers, no simulator efficiency claim, `#5293`) whenever `δ` is negligible.
-/
theorem fiatShamirNIZK_zk_indistinguishable {X Y T C Z : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R : ∀ n, X n → Y n → Prop)
    (simulate : ∀ n, Y n → C n → PMF (T n × Z n))
    (valid : ∀ n, X n → Y n → Bool) (δ : ℕ → ℝ≥0)
    (hvalid : ∀ n x y, valid n x y = true → R n x y)
    (hHVZK : ∀ n, (P n).SpecialHVZK (R n) (simulate n))
    (hUnpred : ∀ n, (P n).UnpredictableCommitments (R n) (δ n))
    (hδ : Negligible δ) :
    Game.Indistinguishable
      (fun D n => fiatShamirNIZKRealGame (P n) (valid n) (D n))
      (fun D n => fiatShamirNIZKSimGame (simulate n) (valid n) (D n))
      (fun D => ∃ Qp Qro : ℕ → ℕ, PolynomiallyBounded Qp ∧ PolynomiallyBounded Qro ∧
        ∀ n, WithinNIZKCalls X Y T C Z n (Qp n, Qro n) D) :=
  (fiatShamirNIZK_zk_within P R simulate valid δ hvalid hHVZK hUnpred).indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (fun _ ⟨Qp, Qro, hQp, hQro, hD⟩ =>
      ⟨fun n => (Qp n, Qro n), ⟨hQp, hQro⟩, Filter.Eventually.of_forall hD⟩)
    (fun _ ⟨h1, h2⟩ => by
      simpa only [nizkZKError, mul_comm] using hδ.polynomiallyBounded_mul (h1.mul (h1.add h2)))

end NIZKZeroKnowledge

section NIZKSoundness

/-- Explicit concrete adaptive Fiat–Shamir NIZK false-statement soundness error
`Qp * (Qp + Qro) * δ + (Qro + 1) / cardC`. -/
@[expose] noncomputable def nizkAdaptiveSoundnessError (Qp Qro cardC : ℕ) (δ : ℝ≥0) : ℝ≥0 :=
  nizkZKError Qp Qro δ + ((Qro + 1 : ℕ) : ℝ≥0) / (cardC : ℝ≥0)

/-- Division-free target-level sufficiency for `nizkAdaptiveSoundnessError` (for `0 < cardC`). -/
theorem nizkAdaptiveSoundnessError_le_target {Qp Qro cardC : ℕ} {δ target : ℝ≥0}
    (hC : 0 < cardC)
    (hzk : nizkZKError Qp Qro δ ≤ target / 2)
    (hsound : ((Qro + 1 : ℕ) : ℝ≥0) ≤ (target / 2) * (cardC : ℝ≥0)) :
    nizkAdaptiveSoundnessError Qp Qro cardC δ ≤ target := by
  have hc_pos : (0 : ℝ≥0) < (cardC : ℝ≥0) := Nat.cast_pos.mpr hC
  have hdiv : ((Qro + 1 : ℕ) : ℝ≥0) / (cardC : ℝ≥0) ≤ target / 2 := (div_le_iff₀ hc_pos).mpr hsound
  unfold nizkAdaptiveSoundnessError
  exact (add_le_add hzk hdiv).trans_eq (add_halves target)

/-- Concrete `Qro` `Game.IndistinguishableWithin` false-statement soundness step toward
[BonehShoup2023], Section 20.3.4 (Theorem 20.2, not the cited result; query-only with no
extractor efficiency claim, `#5293`) in the plain random-oracle model (`fiatShamirNIZKPokGame`). -/
theorem fiatShamirNIZK_pokSoundness_within {X Y T C Z W : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R : ∀ n, W n → Y n → Prop)
    (extract : ∀ n, Y n → T n → C n → Z n → C n → Z n → W n)
    (hsound : ∀ n, (P n).SpecialSoundness (R n) (extract n))
    (y : ∀ n, Y n) (hfalse : ∀ n w, ¬ R n w (y n)) :
    Game.IndistinguishableWithin
      (fun A n => fiatShamirNIZKPokGame (P n) (A n) (y n))
      (fun _ _ => PMF.pure false)
      (WithinNIZKPlainQueries Y T C Z y)
      (fun n Qro => ((Qro + 1 : ℕ) : ℝ≥0) / (Fintype.card (C n) : ℝ≥0)) := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  intro n Qro A hQro
  rw [← NNReal.coe_le_coe]
  push_cast
  exact succProbability_fiatShamirNIZKPokGame_le_of_false (hsound n) (hfalse n) (A n) hQro

/-- Concrete `Qro` `Game.IndistinguishableWithin` false-statement soundness step (query-only,
no extractor efficiency claim, `#5293`) for `k`-fold `parallelRepetition`, shrinking the soundness
error to `(Qro + 1) / |C n| ^ k n` without requiring `[Inhabited (W n)]`. -/
theorem fiatShamirNIZK_pokSoundness_parallelRepetition_within {X Y T C Z W : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R : ∀ n, W n → Y n → Prop)
    (extract : ∀ n, Y n → T n → C n → Z n → C n → Z n → W n) (k : ℕ → ℕ)
    (hsound : ∀ n, (P n).SpecialSoundness (R n) (extract n))
    (y : ∀ n, Y n) (hfalse : ∀ n w, ¬ R n w (y n)) :
    Game.IndistinguishableWithin
      (fun A n => fiatShamirNIZKPokGame ((P n).parallelRepetition (k n)) (A n) (y n))
      (fun _ _ => PMF.pure false)
      (WithinNIZKPlainQueries Y (fun n => Fin (k n) → T n) (fun n => Fin (k n) → C n)
        (fun n => Fin (k n) → Z n) y)
      (fun n Qro => ((Qro + 1 : ℕ) : ℝ≥0) / ((Fintype.card (C n) ^ k n : ℕ) : ℝ≥0)) := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  intro n Qro A hQro
  classical
  let R' : Option (W n) → Y n → Prop := fun ow st => ∃ w, ow = some w ∧ R n w st
  let extract' : Y n → T n → C n → Z n → C n → Z n → Option (W n) :=
    fun st t c z c' z' => some (extract n st t c z c' z')
  have hsound' : (P n).SpecialSoundness R' extract' :=
    fun st t c z c' z' hne ha ha' => ⟨_, rfl, hsound n st t c z c' z' hne ha ha'⟩
  have hfalse' : ∀ ow, ¬ R' ow (y n) := by
    rintro ow ⟨w, _, hw⟩
    exact hfalse n w hw
  rw [← NNReal.coe_le_coe]
  have h := succProbability_fiatShamirNIZKPokGame_le_of_false
    (parallelRepetition_specialSoundness (k := k n) hsound') hfalse' (A n) hQro
  rw [Fintype.card_fun, Fintype.card_fin] at h
  push_cast at h ⊢
  exact h

/-- Concrete `(Qp, Qro)` `Game.IndistinguishableWithin` adaptive false-statement soundness step
(derived query-only bound with no extractor efficiency claim, `#5293`) on `admissible` false
statements after `Qp` adaptive prove queries and `Qro` direct hash queries. -/
theorem fiatShamirNIZK_adaptiveSoundness_within {X Y T C Z W : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R_honest : ∀ n, X n → Y n → Prop) (R : ∀ n, W n → Y n → Prop)
    (simulate : ∀ n, Y n → C n → PMF (T n × Z n))
    (extract : ∀ n, Y n → T n → C n → Z n → C n → Z n → W n)
    (valid : ∀ n, X n → Y n → Bool) (δ : ℕ → ℝ≥0)
    (hvalid : ∀ n x y, valid n x y = true → R_honest n x y)
    (hsound : ∀ n, (P n).SpecialSoundness (R n) (extract n))
    (hHVZK : ∀ n, (P n).SpecialHVZK (R_honest n) (simulate n))
    (hUnpred : ∀ n, (P n).UnpredictableCommitments (R_honest n) (δ n))
    (src : ∀ n, SimCoinSource (Y n) (T n) (C n) (Z n) (simulate n))
    (admissible : ∀ n, Y n → Bool)
    (hfalse : ∀ n y, admissible n y = true → ∀ w, ¬ R n w y) :
    Game.IndistinguishableWithin
      (fun A n => fiatShamirNIZKRealExtGameOn (admissible n) (P n) (valid n) (A n))
      (fun _ _ => PMF.pure false)
      (WithinNIZKSimProverCalls X Y T C Z)
      (fun n r => nizkAdaptiveSoundnessError r.1 r.2 (Fintype.card (C n)) (δ n)) := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  intro n r A hA
  rw [← NNReal.coe_le_coe]
  have h := succProbability_fiatShamirNIZKRealExtGameOn_le_of_false (hvalid n) (hsound n)
    (hHVZK n) (hUnpred n) (src n) (hfalse n) hA
  unfold nizkAdaptiveSoundnessError nizkZKError
  push_cast
  exact h

/-- Universal asymptotic `Game.Indistinguishable` plain Fiat–Shamir NIZK soundness step toward
[BonehShoup2023], Theorem 20.2 (not the cited result; query-only across all polynomially
query-bounded provers, no extractor efficiency claim, `#5293`). -/
theorem fiatShamirNIZK_pokSoundness_indistinguishable {X Y T C Z W : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R : ∀ n, W n → Y n → Prop)
    (extract : ∀ n, Y n → T n → C n → Z n → C n → Z n → W n)
    (hsound : ∀ n, (P n).SpecialSoundness (R n) (extract n))
    (y : ∀ n, Y n) (hfalse : ∀ n w, ¬ R n w (y n))
    (hC : Negligible fun n => ((Fintype.card (C n) : ℝ≥0)⁻¹)) :
    Game.Indistinguishable
      (fun A n => fiatShamirNIZKPokGame (P n) (A n) (y n))
      (fun _ _ => PMF.pure false)
      (fun A => ∃ Qro : ℕ → ℕ, PolynomiallyBounded Qro ∧
        ∀ n, WithinNIZKPlainQueries Y T C Z y n (Qro n) A) :=
  (fiatShamirNIZK_pokSoundness_within P R extract hsound y hfalse).indistinguishable
    PolynomiallyBounded
    (fun _ ⟨Qro, hQ, hA⟩ => ⟨Qro, hQ, Filter.Eventually.of_forall hA⟩)
    (fun Q hQ' => by
      simpa only [div_eq_mul_inv, mul_comm] using hC.polynomiallyBounded_mul (hQ'.add (.const 1)))

/-- Universal asymptotic `Game.Indistinguishable` adaptive Fiat–Shamir NIZK false-statement
soundness step (derived query-only bound across all polynomially `(Qp, Qro)`-bounded adaptive
provers, no extractor efficiency claim, `#5293`). -/
theorem fiatShamirNIZK_adaptiveSoundness_indistinguishable {X Y T C Z W : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    (P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n))
    (R_honest : ∀ n, X n → Y n → Prop) (R : ∀ n, W n → Y n → Prop)
    (simulate : ∀ n, Y n → C n → PMF (T n × Z n))
    (extract : ∀ n, Y n → T n → C n → Z n → C n → Z n → W n)
    (valid : ∀ n, X n → Y n → Bool) (δ : ℕ → ℝ≥0)
    (hvalid : ∀ n x y, valid n x y = true → R_honest n x y)
    (hsound : ∀ n, (P n).SpecialSoundness (R n) (extract n))
    (hHVZK : ∀ n, (P n).SpecialHVZK (R_honest n) (simulate n))
    (hUnpred : ∀ n, (P n).UnpredictableCommitments (R_honest n) (δ n))
    (src : ∀ n, SimCoinSource (Y n) (T n) (C n) (Z n) (simulate n))
    (admissible : ∀ n, Y n → Bool)
    (hfalse : ∀ n y, admissible n y = true → ∀ w, ¬ R n w y)
    (hδ : Negligible δ) (hC : Negligible fun n => ((Fintype.card (C n) : ℝ≥0)⁻¹)) :
    Game.Indistinguishable
      (fun A n => fiatShamirNIZKRealExtGameOn (admissible n) (P n) (valid n) (A n))
      (fun _ _ => PMF.pure false)
      (fun A => ∃ Qp Qro : ℕ → ℕ, PolynomiallyBounded Qp ∧ PolynomiallyBounded Qro ∧
        ∀ n, WithinNIZKSimProverCalls X Y T C Z n (Qp n, Qro n) A) :=
  (fiatShamirNIZK_adaptiveSoundness_within P R_honest R simulate extract valid δ hvalid hsound
      hHVZK hUnpred src admissible hfalse).indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (fun _ ⟨Qp, Qro, hQp, hQro, hA⟩ =>
      ⟨fun n => (Qp n, Qro n), ⟨hQp, hQro⟩, Filter.Eventually.of_forall hA⟩)
    (fun r ⟨h1, h2⟩ => by
      have hzk : Negligible fun n => nizkZKError (r n).1 (r n).2 (δ n) := by
        simpa only [nizkZKError, mul_comm] using hδ.polynomiallyBounded_mul (h1.mul (h1.add h2))
      have hch : Negligible fun n =>
          (((r n).2 + 1 : ℕ) : ℝ≥0) / (Fintype.card (C n) : ℝ≥0) := by
        simpa only [div_eq_mul_inv, mul_comm] using hC.polynomiallyBounded_mul (h2.add (.const 1))
      exact hzk.add hch)

end NIZKSoundness

end Cslib.Crypto.Protocols.SigmaProtocol
