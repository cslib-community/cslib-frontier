/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security bounds for Fiat–Shamir NIZK and parallel repetition

Concrete `(q, ε)` and `(t, q, ε)` `Game.IndistinguishableWithin` security bounds, parallel
repetition commitment unpredictability tightening, concrete parameter-selection rules, and
asymptotic recoveries for Fiat–Shamir NIZK zero-knowledge and soundness (`fiatShamirNIZKRealGame`,
`fiatShamirNIZKSimGame`, `fiatShamirNIZKPokGame`, `fiatShamirNIZKRealExtGameOn`) and concrete
two-channel/forking resource bounds ([BonehShoup2023], Sections 19.6.1 and 20.3.4–20.3.5).

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.nizkZKError`,
  `Cslib.Crypto.Protocols.SigmaProtocol.nizkAdaptiveSoundnessError`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirConcreteError`: explicit non-asymptotic
  Fiat–Shamir NIZK and signature errors.
* `Cslib.Crypto.Protocols.SigmaProtocol.WithinNIZKCalls`,
  `Cslib.Crypto.Protocols.SigmaProtocol.WithinNIZKPlainQueries`,
  `Cslib.Crypto.Protocols.SigmaProtocol.WithinNIZKSimProverCalls`: concrete prover/hash call
  budget predicates for NIZK distinguishers and cheating provers.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirTimeOverhead`: concrete runtime overhead for
  evaluating `Qp` proving and `Qro` random-oracle queries alongside an adversary of runtime `T`.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.UnpredictableCommitments.parallelRepetition`: `k`-fold
  parallel repetition exponentially tightens `δ`-unpredictable commitments to `δ ^ k`.
* `Cslib.Crypto.Protocols.SigmaProtocol.closeTo_fiatShamirNIZKSimGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.advantage_fiatShamirNIZKRealGame_simGame_closeTo_le`:
  approximate-simulator statistical distance transfer `(Qp * δsim)` for `fiatShamirNIZKSimGame`.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_zk_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_zk_closeTo_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_zk_parallelRepetition_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_zk_of_within`: concrete
  `Game.IndistinguishableWithin` zero-knowledge bounds and asymptotic recovery.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_pokSoundness_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_pokSoundness_parallelRepetition_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_adaptiveSoundness_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_adaptiveSoundness_le_target`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_pokSoundness_of_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_adaptiveSoundness_of_within`: concrete
  `Game.IndistinguishableWithin` false-statement soundness bounds (`(Qro + 1) / |C|`, parallel
  repetition `(Qro + 1) / |C| ^ k`, adaptive `Qp * (Qp + Qro) * δ + (Qro + 1) / |C|`), parameter
  selection sufficiency, and asymptotic recovery.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirConcreteError_le_of_split`,
  `Cslib.Crypto.Protocols.SigmaProtocol.negligible_fiatShamirConcreteError`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir_eufCma_le_of_fork`: concrete Fiat–Shamir
  signature error budget splitting, `Negligible` recovery, and fork-bound instantiation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.6.1, 20.3.4, and 20.3.5.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability OracleComp
open scoped ENNReal NNReal

section ParallelRepetition

/-- `k`-fold parallel repetition (`SigmaProtocol.parallelRepetition`) tightens commitment
unpredictability from `δ` to `δ ^ k` ([BonehShoup2023], Exercise 19.6). -/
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

/-- Concrete runtime overhead `T + Qp * t_prove + Qro * t_hash + c₀` for executing a
Fiat–Shamir adversary of runtime `T` with `Qp` prove/sign calls and `Qro` hash calls. -/
def fiatShamirTimeOverhead (T Qp Qro t_prove t_hash c₀ : ℕ) : ℕ :=
  T + Qp * t_prove + Qro * t_hash + c₀

theorem fiatShamirTimeOverhead_mono {T₁ T₂ Qp₁ Qp₂ Qro₁ Qro₂ t_prove t_hash c₀ : ℕ}
    (hT : T₁ ≤ T₂) (hQp : Qp₁ ≤ Qp₂) (hQro : Qro₁ ≤ Qro₂) :
    fiatShamirTimeOverhead T₁ Qp₁ Qro₁ t_prove t_hash c₀ ≤
      fiatShamirTimeOverhead T₂ Qp₂ Qro₂ t_prove t_hash c₀ := by
  unfold fiatShamirTimeOverhead
  have hp : Qp₁ * t_prove ≤ Qp₂ * t_prove := Nat.mul_le_mul_right t_prove hQp
  have hr : Qro₁ * t_hash ≤ Qro₂ * t_hash := Nat.mul_le_mul_right t_hash hQro
  omega

theorem polynomiallyBounded_fiatShamirTimeOverhead {T Qp Qro : ℕ → ℕ}
    (hT : PolynomiallyBounded T) (hQp : PolynomiallyBounded Qp) (hQro : PolynomiallyBounded Qro)
    (t_prove t_hash c₀ : ℕ) :
    PolynomiallyBounded fun n => fiatShamirTimeOverhead (T n) (Qp n) (Qro n) t_prove t_hash c₀ := by
  unfold fiatShamirTimeOverhead
  exact ((hT.add (hQp.mul (.const t_prove))).add (hQro.mul (.const t_hash))).add (.const c₀)

/-- Concrete `(Qp, Qro)` query-budget predicate for adaptive multi-theorem NIZK distinguishers. -/
def WithinNIZKCalls (X Y T C Z : ℕ → Type) (n : ℕ) (r : ℕ × ℕ)
    (D : ∀ m, OracleComp (NIZKDistinguisherSpec (X m) (Y m) (T m) (C m) (Z m)) Bool) : Prop :=
  NIZKCallBounded (D n) r.1 r.2

/-- Concrete `Qro` query-budget predicate for plain NIZK cheating provers on statement `y n`. -/
def WithinNIZKPlainQueries (Y T C Z : ℕ → Type) (y : ∀ n, Y n) (n Qro : ℕ)
    (A : ∀ m, NIZKProver (Y m) (T m) (C m) (Z m)) : Prop :=
  ∀ s, IsQueryBounded ((A n).prove (y n) s) Qro

/-- Concrete `(Qp, Qro)` query-budget predicate for adaptive NIZK cheating provers. -/
def WithinNIZKSimProverCalls (X Y T C Z : ℕ → Type) (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ m, NIZKSimProver (X m) (Y m) (T m) (C m) (Z m)) : Prop :=
  (A n).CallBounded r.1 r.2

end ResourceBudgets

section NIZKZeroKnowledge

/-- Explicit concrete NIZK zero-knowledge distinguishing error `Qp * (Qp + Qro) * δ`. -/
def nizkZKError (Qp Qro : ℕ) (δ : ℝ≥0) : ℝ≥0 :=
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
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro) :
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
    (δsim : ℝ≥0∞) hstep D hD.1 []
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

/-- Concrete NIZK zero-knowledge bound against any approximate simulator `simulate'` within `δsim`
of the exact `SpecialHVZK` simulator `simulate`. -/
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
  have hc := closeTo_fiatShamirNIZKSimGame simulate simulate' valid hclose hD
  have h1c := hc {true}
  have h2c := (CloseTo.symm hc) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h1c h2c
  have h₂' : Game.advantage (fiatShamirNIZKSimGame simulate valid D)
      (fiatShamirNIZKSimGame simulate' valid D) ≤ (Qp : ℝ≥0) * δsim := by
    have hadv := Game.advantage_le_of_apply_le (B := (((Qp : ℝ≥0) * δsim : ℝ≥0) : ℝ≥0∞))
      ENNReal.coe_ne_top
      (by simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using h1c)
      (by simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using h2c)
    exact NNReal.coe_le_coe.mp (by simpa using hadv)
  have htri := Game.advantage_triangle (fiatShamirNIZKRealGame P valid D)
    (fiatShamirNIZKSimGame simulate valid D) (fiatShamirNIZKSimGame simulate' valid D)
  have hadd : nizkZKError Qp Qro δ + (Qp : ℝ≥0) * δsim =
      ((Qp : ℝ≥0) * ((Qp : ℝ≥0) + (Qro : ℝ≥0)) * δ) + (Qp : ℝ≥0) * δsim := by
    simp [nizkZKError]
  rw [hadd]
  exact htri.trans (add_le_add h₁ h₂')

/-- Concrete `(Qp, Qro)` `Game.IndistinguishableWithin` zero-knowledge bound for
`fiatShamirNIZKRealGame` vs `fiatShamirNIZKSimGame`. -/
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

/-- Concrete `(Qp, Qro)` `Game.IndistinguishableWithin` zero-knowledge bound against an
approximate simulator family `simulate'`. -/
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

/-- `k`-fold parallel-repetition concrete Fiat–Shamir NIZK zero-knowledge bound with exponentially
tightened error `nizkZKError Qp Qro (δ n ^ k n)`. -/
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

/-- Asymptotic `Negligible` Fiat–Shamir NIZK zero-knowledge recovery along every polynomially
bounded `(Qp, Qro)` query schedule whenever `δ` is negligible. -/
theorem fiatShamirNIZK_zk_of_within {X Y T C Z : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    {P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n)}
    {simulate : ∀ n, Y n → C n → PMF (T n × Z n)}
    {valid : ∀ n, X n → Y n → Bool} {δ : ℕ → ℝ≥0}
    (hwithin : Game.IndistinguishableWithin
      (fun D n => fiatShamirNIZKRealGame (P n) (valid n) (D n))
      (fun D n => fiatShamirNIZKSimGame (simulate n) (valid n) (D n))
      (WithinNIZKCalls X Y T C Z)
      (fun n r => nizkZKError r.1 r.2 (δ n)))
    (hδ : Negligible δ)
    {D : ∀ n, OracleComp (NIZKDistinguisherSpec (X n) (Y n) (T n) (C n) (Z n)) Bool}
    {Qp Qro : ℕ → ℕ}
    (hQp : PolynomiallyBounded Qp) (hQro : PolynomiallyBounded Qro)
    (hD : ∀ n, NIZKCallBounded (D n) (Qp n) (Qro n)) :
    Negligible fun n =>
      Game.advantage (fiatShamirNIZKRealGame (P n) (valid n) (D n))
        (fiatShamirNIZKSimGame (simulate n) (valid n) (D n)) := by
  have hind := hwithin.indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (fun _ h => h)
    (fun r ⟨h1, h2⟩ => by
      simpa only [nizkZKError, mul_comm] using hδ.polynomiallyBounded_mul (h1.mul (h1.add h2)))
  exact hind D ⟨fun n => (Qp n, Qro n), ⟨hQp, hQro⟩, fun n => hD n⟩

end NIZKZeroKnowledge

section NIZKSoundness

/-- Explicit concrete adaptive Fiat–Shamir NIZK false-statement soundness error
`Qp * (Qp + Qro) * δ + (Qro + 1) / cardC`. -/
noncomputable def nizkAdaptiveSoundnessError (Qp Qro cardC : ℕ) (δ : ℝ≥0) : ℝ≥0 :=
  nizkZKError Qp Qro δ + ((Qro + 1 : ℕ) : ℝ≥0) / (cardC : ℝ≥0)

theorem nizkAdaptiveSoundnessError_le_target {Qp Qro cardC : ℕ} {δ target : ℝ≥0}
    (hzk : (nizkZKError Qp Qro δ : ℝ) ≤ (target : ℝ) / 2)
    (hsound : ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) ≤ (target : ℝ) / 2) :
    nizkAdaptiveSoundnessError Qp Qro cardC δ ≤ target := by
  rw [← NNReal.coe_le_coe]
  unfold nizkAdaptiveSoundnessError
  push_cast at hsound ⊢
  linarith

/-- Concrete `Qro` `Game.IndistinguishableWithin` soundness bound on false statements in the plain
random-oracle model (`fiatShamirNIZKPokGame`). -/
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

/-- Concrete `Qro` `Game.IndistinguishableWithin` false-statement soundness bound for `k`-fold
`parallelRepetition`, shrinking the soundness error to `(Qro + 1) / |C n| ^ k n`. -/
theorem fiatShamirNIZK_pokSoundness_parallelRepetition_within {X Y T C Z W : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)] [∀ n, Inhabited (W n)]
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
  rw [← NNReal.coe_le_coe]
  have h := succProbability_fiatShamirNIZKPokGame_le_of_false
    (parallelRepetition_specialSoundness (k := k n) (hsound n)) (hfalse n) (A n) hQro
  rw [Fintype.card_fun, Fintype.card_fin] at h
  push_cast at h ⊢
  exact h

/-- Concrete `(Qp, Qro)` `Game.IndistinguishableWithin` adaptive soundness bound on `admissible`
false statements after `Qp` adaptive prove queries and `Qro` direct hash queries. -/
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

/-- Concrete target-level sufficiency for adaptive Fiat–Shamir NIZK soundness: if
`Qp * (Qp + Qro) * δ ≤ target / 2` and `(Qro + 1) / |C| ≤ target / 2`, then the adaptive prover
breaks soundness with probability at most `target`. -/
theorem fiatShamirNIZK_adaptiveSoundness_le_target {X Y T C Z W : Type}
    [DecidableEq Y] [DecidableEq T] [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R_honest : X → Y → Prop} {R : W → Y → Prop}
    {simulate : Y → C → PMF (T × Z)} {extract : Y → T → C → Z → C → Z → W}
    {valid : X → Y → Bool} {δ target : ℝ≥0}
    (hvalid : ∀ x y, valid x y = true → R_honest x y)
    (hsound : P.SpecialSoundness R extract) (hHVZK : P.SpecialHVZK R_honest simulate)
    (hUnpred : P.UnpredictableCommitments R_honest δ)
    (src : SimCoinSource Y T C Z simulate) {admissible : Y → Bool}
    (hfalse : ∀ y, admissible y = true → ∀ w, ¬ R w y)
    {A : NIZKSimProver X Y T C Z} {Qp Qro : ℕ} (hA : A.CallBounded Qp Qro)
    (hzk : (nizkZKError Qp Qro δ : ℝ) ≤ (target : ℝ) / 2)
    (hsound_card : ((Qro + 1 : ℕ) : ℝ) / (Fintype.card C : ℝ) ≤ (target : ℝ) / 2) :
    Game.succProbability (fiatShamirNIZKRealExtGameOn admissible P valid A) ≤ target := by
  have h := succProbability_fiatShamirNIZKRealExtGameOn_le_of_false hvalid hsound hHVZK hUnpred
    src hfalse hA
  have hle : Game.succProbability (fiatShamirNIZKRealExtGameOn admissible P valid A) ≤
      nizkAdaptiveSoundnessError Qp Qro (Fintype.card C) δ := by
    rw [← NNReal.coe_le_coe]
    unfold nizkAdaptiveSoundnessError nizkZKError
    push_cast
    exact h
  exact hle.trans (nizkAdaptiveSoundnessError_le_target hzk hsound_card)

/-- Asymptotic `Negligible` plain Fiat–Shamir NIZK soundness recovery from
`fiatShamirNIZK_pokSoundness_within`. -/
theorem fiatShamirNIZK_pokSoundness_of_within {X Y T C Z : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    {P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n)} {y : ∀ n, Y n}
    (hwithin : Game.IndistinguishableWithin
      (fun A n => fiatShamirNIZKPokGame (P n) (A n) (y n))
      (fun _ _ => PMF.pure false)
      (WithinNIZKPlainQueries Y T C Z y)
      (fun n Qro => ((Qro + 1 : ℕ) : ℝ≥0) / (Fintype.card (C n) : ℝ≥0)))
    (hC : Negligible fun n => ((Fintype.card (C n) : ℝ≥0)⁻¹))
    {A : ∀ n, NIZKProver (Y n) (T n) (C n) (Z n)} {Qro : ℕ → ℕ}
    (hQ : PolynomiallyBounded Qro)
    (hA : ∀ n, WithinNIZKPlainQueries Y T C Z y n (Qro n) A) :
    Negligible fun n => Game.succProbability (fiatShamirNIZKPokGame (P n) (A n) (y n)) := by
  have hind := hwithin.indistinguishable PolynomiallyBounded (fun _ h => h)
    (fun Q hQ' => by
      simpa only [div_eq_mul_inv, mul_comm] using hC.polynomiallyBounded_mul (hQ'.add (.const 1)))
  simpa using hind A ⟨Qro, hQ, hA⟩

/-- Asymptotic `Negligible` adaptive Fiat–Shamir NIZK soundness recovery from
`fiatShamirNIZK_adaptiveSoundness_within`. -/
theorem fiatShamirNIZK_adaptiveSoundness_of_within {X Y T C Z : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, DecidableEq (T n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (C n)]
    {P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n)}
    {valid : ∀ n, X n → Y n → Bool} {admissible : ∀ n, Y n → Bool} {δ : ℕ → ℝ≥0}
    (hwithin : Game.IndistinguishableWithin
      (fun A n => fiatShamirNIZKRealExtGameOn (admissible n) (P n) (valid n) (A n))
      (fun _ _ => PMF.pure false)
      (WithinNIZKSimProverCalls X Y T C Z)
      (fun n r => nizkAdaptiveSoundnessError r.1 r.2 (Fintype.card (C n)) (δ n)))
    (hδ : Negligible δ) (hC : Negligible fun n => ((Fintype.card (C n) : ℝ≥0)⁻¹))
    {A : ∀ n, NIZKSimProver (X n) (Y n) (T n) (C n) (Z n)} {Qp Qro : ℕ → ℕ}
    (hQp : PolynomiallyBounded Qp) (hQro : PolynomiallyBounded Qro)
    (hA : ∀ n, WithinNIZKSimProverCalls X Y T C Z n (Qp n, Qro n) A) :
    Negligible fun n =>
      Game.succProbability (fiatShamirNIZKRealExtGameOn (admissible n) (P n) (valid n) (A n)) := by
  have hind := hwithin.indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (fun _ h => h)
    (fun r ⟨h1, h2⟩ => by
      have hzk : Negligible fun n => nizkZKError (r n).1 (r n).2 (δ n) := by
        simpa only [nizkZKError, mul_comm] using hδ.polynomiallyBounded_mul (h1.mul (h1.add h2))
      have hch : Negligible fun n =>
          (((r n).2 + 1 : ℕ) : ℝ≥0) / (Fintype.card (C n) : ℝ≥0) := by
        simpa only [div_eq_mul_inv, mul_comm] using hC.polynomiallyBounded_mul (h2.add (.const 1))
      exact hzk.add hch)
  simpa using hind A ⟨fun n => (Qp n, Qro n), ⟨hQp, hQro⟩, fun n => hA n⟩

end NIZKSoundness

section Signatures

open ROMSignature

/-- Explicit concrete Fiat–Shamir signature unforgeability error
`Qs * (Qs + Qro) * δ + (Qs + Qro) * δsim + forkBound Qro cardC ε_fork`. -/
noncomputable def fiatShamirConcreteError (Qs Qro cardC : ℕ) (δ δsim ε_fork : ℝ≥0) : ℝ≥0 :=
  ((Qs * (Qs + Qro) : ℕ) : ℝ≥0) * δ + ((Qs + Qro : ℕ) : ℝ≥0) * δsim +
    ForkingReduction.forkBound Qro cardC ε_fork

theorem fiatShamirConcreteError_le_of_split {Qs Qro cardC : ℕ}
    {δ δsim ε_fork δ₁ δ₂ δ₃ δ₄ : ℝ≥0}
    (h₁ : ((Qs * (Qs + Qro) : ℕ) : ℝ≥0) * δ ≤ δ₁)
    (h₂ : ((Qs + Qro : ℕ) : ℝ≥0) * δsim ≤ δ₂)
    (h₃ : ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) ≤ (δ₃ : ℝ))
    (h₄ : (ε_fork : ℝ) ≤ (δ₄ : ℝ) ^ 2 / ((Qro + 1 : ℕ) : ℝ)) :
    fiatShamirConcreteError Qs Qro cardC δ δsim ε_fork ≤ δ₁ + δ₂ + δ₃ + δ₄ := by
  have hf := ForkingReduction.add_forkBound_le_of_split
    (ε_extra := ((Qs * (Qs + Qro) : ℕ) : ℝ≥0) * δ + ((Qs + Qro : ℕ) : ℝ≥0) * δsim)
    (add_le_add h₁ h₂) h₃ h₄
  simpa only [fiatShamirConcreteError, add_assoc] using hf

theorem negligible_fiatShamirConcreteError {Qs Qro cardC : ℕ → ℕ} {δ δsim ε_fork : ℕ → ℝ≥0}
    (hQs : PolynomiallyBounded Qs) (hQro : PolynomiallyBounded Qro)
    (hC : Negligible fun n => ((cardC n : ℝ≥0)⁻¹))
    (hδ : Negligible δ) (hsim : Negligible δsim) (hfork : Negligible ε_fork) :
    Negligible fun n =>
      fiatShamirConcreteError (Qs n) (Qro n) (cardC n) (δ n) (δsim n) (ε_fork n) := by
  have h1 : Negligible fun n => ((Qs n * (Qs n + Qro n) : ℕ) : ℝ≥0) * δ n := by
    simpa only [mul_comm] using hδ.polynomiallyBounded_mul (hQs.mul (hQs.add hQro))
  have h2 : Negligible fun n => ((Qs n + Qro n : ℕ) : ℝ≥0) * δsim n := by
    simpa only [mul_comm] using hsim.polynomiallyBounded_mul (hQs.add hQro)
  exact ForkingReduction.negligible_add_forkBound (h1.add h2) hQro hC hfork

/-- Combined equality rewriting `eufCmaGame (fiatShamir hashPoint P keyGen) A` in terms of
`RandomOracle.lazyProgramHandler` and `ForkingReduction.finishGame`. -/
private theorem eufCma_fiatShamir_eq_lazyProgramHandler {X Y T C Z M Query : Type}
    (hashPoint : (M × T) ↪ Query) [DecidableEq M] [DecidableEq Query] [Fintype C] [Nonempty C]
    (P : SigmaProtocol X Y T C Z) (keyGen : PMF (X × Y))
    (A : Forger Y M (T × Z) Query C) :
    eufCmaGame (fiatShamir hashPoint P keyGen) A = keyGen.bind fun key => A.coins.bind fun s =>
      ((interpret (RandomOracle.lazyProgramHandler (Reply := fun _ : M => T × Z)
        (PMF.uniformOfFintype C) (fun _ : M => true) (fun _ h _ => Bool.noConfusion h)
        (fun _ => P.commit key.1 key.2) (fun m ts => hashPoint (m, ts.1))
        (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed)))
        (A.forge key.2 s)).run ([], [])).bind
        (ForkingReduction.finishGame (FiatShamir.check hashPoint P key.2)) := by
  have hlhs_hnd : ∀ key : X × Y,
      ROMSignature.handler (fiatShamir hashPoint P keyGen) key =
        RandomOracle.lazyProgramHandler (Reply := fun _ : M => T × Z)
          (PMF.uniformOfFintype C) (fun _ : M => true) (fun _ h _ => Bool.noConfusion h)
          (fun _ => P.commit key.1 key.2) (fun m ts => hashPoint (m, ts.1))
          (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed)) := by
    intro key; funext q ⟨cache, signed⟩
    cases q with
    | inl _ =>
      simp only [pmf_norm, ROMSignature.handler, fiatShamir, RandomOracle.lazyProgramHandler,
        ↓reduceDIte, interpret_map, interpret_query, StateT.run_map, oracle]; rfl
    | inr _ =>
      simp only [pmf_norm, ROMSignature.handler, RandomOracle.lazyProgramHandler, oracle]
      exact (PMF.bind_pure_comp _ _).symm
  simp only [eufCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    show (fiatShamir hashPoint P keyGen).keyGen = keyGen.map fun key => (key.2, key) from rfl,
    PMF.bind_map]
  refine congrArg keyGen.bind (funext fun key => congrArg A.coins.bind (funext fun s => ?_))
  rw [hlhs_hnd key]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  simp only [fiatShamir, ForkingReduction.finishGame, FiatShamir.check, interpret_map,
    interpret_query, StateT.run_map, PMF.monad_map_eq_map, PMF.bind_map]
  rfl

/-- Per-key game-hop helper bridging `lazyProgramHandler` to `forkingProgramGame` with
approximate simulator `simulate'`. -/
private theorem eufCma_key_hop_le {X Y T C Z M Query : Type}
    (hashPoint : (M × T) ↪ Query) [DecidableEq M] [DecidableEq Query] [Fintype C] [Nonempty C]
    [Nonempty T] [Nonempty Z] {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop}
    {simulate simulate' : Y → C → PMF (T × Z)} {δ δsim : ℝ≥0}
    (hzk : P.SpecialHVZK R simulate) {key : X × Y} (hk : R key.1 key.2)
    (hclose : CloseTo (simulateConversation simulate key.2) (simulateConversation simulate' key.2)
      (δsim : ℝ≥0∞))
    (hcommit : ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (A : Forger Y M (T × Z) Query C) {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) (c : A.Coins) :
    ((interpret (RandomOracle.lazyProgramHandler (Reply := fun _ : M => T × Z)
      (PMF.uniformOfFintype C) (fun _ : M => true) (fun _ h _ => Bool.noConfusion h)
      (fun _ => P.commit key.1 key.2) (fun m ts => hashPoint (m, ts.1))
      (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed)))
      (A.forge key.2 c)).run ([], [])).bind
      (ForkingReduction.finishGame (FiatShamir.check hashPoint P key.2)) true ≤
      ((PMF.iid (simulateConversation simulate' key.2) (Qs + Qro)).map List.ofFn).bind (fun trs =>
        ((interpret countingUniform (ForkingReduction.program (FiatShamir.signer hashPoint)
          (FiatShamir.check hashPoint P key.2) (A.forge key.2 c) trs)).run 0).map
          fun ((_, outcome), _) => outcome.won) true +
        ((Qs * (Qs + Qro) : ℕ) * (δ : ℝ≥0∞) + (Qs + Qro : ℕ) * (δsim : ℝ≥0∞)) := by
  have hrhs_hnd :
      RandomOracle.overwriteProgramHandler (Reply := fun _ : M => T × Z)
        (PMF.uniformOfFintype C) (fun _ : M => true) (fun _ h _ => Bool.noConfusion h)
        (fun _ => P.commit key.1 key.2) (fun m ts => hashPoint (m, ts.1))
        (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed)) =
        fun q st => (simulateConversation simulate key.2).bind fun v =>
          ForkingReduction.gameHandler (FiatShamir.signer hashPoint) v q st := by
    funext q ⟨cache, signed⟩
    cases q with
    | inl _ =>
      simp only [pmf_norm, RandomOracle.overwriteProgramHandler, ↓reduceDIte,
        ForkingReduction.gameHandler, FiatShamir.signer, ForkingReduction.recordGame,
        simulateConversation, hzk.transcript_eq key.1 key.2 hk, SigmaProtocol.transcript]
      rw [PMF.bind_comm]
    | inr _ =>
      simp only [RandomOracle.overwriteProgramHandler, ForkingReduction.gameHandler,
        PMF.bind_const, oracle]
  have hclose1 :=
    RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded
      (Reply := fun _ : M => T × Z) (PMF.uniformOfFintype C) (fun _ : M => true)
      (fun _ h _ => Bool.noConfusion h) (fun _ => P.commit key.1 key.2)
      (fun m ts => hashPoint (m, ts.1))
      (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed))
      (fun _ _ => RandomOracle.map_comp_apply_le_of_injective
        (fun _ _ h => (Prod.mk.inj (hashPoint.injective h)).2) hcommit)
      ((hA key.2 c).1.of_le fun q => by cases q <;> rfl) (hA.isQueryBounded key.2 c) [] []
  have h1 := (hclose1.bind_left (ForkingReduction.finishGame (FiatShamir.check hashPoint P key.2)))
    {true}
  simp only [PMF.toOuterMeasure_apply_singleton, List.length_nil, zero_add] at h1
  rw [hrhs_hnd, ← (hA.isQueryBounded key.2 c).run_interpret_presample
    (simulateConversation simulate key.2) (FiatShamir.signer hashPoint).fallback
    (ForkingReduction.gameHandler (FiatShamir.signer hashPoint)) ([], []), PMF.bind_bind] at h1
  have hiid : CloseTo (PMF.iid (simulateConversation simulate key.2) (Qs + Qro))
      (PMF.iid (simulateConversation simulate' key.2) (Qs + Qro))
      ((Qs + Qro : ℕ) * (δsim : ℝ≥0∞)) := by
    rw [← PMF.piFin_const, ← PMF.piFin_const]
    exact CloseTo.piFin fun _ => hclose
  have hsim := (hiid.map List.ofFn).bind_left (fun trs =>
    ((interpret countingUniform (ForkingReduction.program (FiatShamir.signer hashPoint)
      (FiatShamir.check hashPoint P key.2) (A.forge key.2 c) trs)).run 0).map
      fun ((_, outcome), _) => outcome.won) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hsim
  calc _ ≤ _ := h1
    _ = ((PMF.iid (simulateConversation simulate key.2) (Qs + Qro)).map List.ofFn).bind (fun trs =>
          ((interpret countingUniform (ForkingReduction.program (FiatShamir.signer hashPoint)
            (FiatShamir.check hashPoint P key.2) (A.forge key.2 c) trs)).run 0).map
            fun ((_, outcome), _) => outcome.won) true + (Qs * (Qs + Qro) : ℕ) * (δ : ℝ≥0∞) := by
      refine congrArg (· + _) (congrArg (fun p : PMF Bool => p true)
        (congrArg (PMF.bind _) (funext fun trs => ?_)))
      simp only [PMF.bind_map, Function.comp_def]
      exact (ForkingReduction.map_run_program _ _ _ _).symm
    _ ≤ _ + (Qs + Qro : ℕ) * (δsim : ℝ≥0∞) + (Qs * (Qs + Qro) : ℕ) * (δ : ℝ≥0∞) :=
      add_le_add_left hsim _
    _ = _ := by
      rw [add_assoc, add_comm ((Qs + Qro : ℕ) * (δsim : ℝ≥0∞))]

/-- Helper bridging `eufCmaGame (fiatShamir hashPoint P keyGen) A` to `forkingProgramGame`
with approximate simulator `simulate'` without naming any uncertified one-way reduction. -/
private theorem eufCma_fiatShamir_le_forkingProgramGame {X Y T C Z M Query : Type}
    (hashPoint : (M × T) ↪ Query)
    [DecidableEq M] [DecidableEq Query] [Fintype C] [Nonempty C]
    [Nonempty T] [Nonempty Z]
    {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)} {R : X → Y → Prop}
    {simulate simulate' : Y → C → PMF (T × Z)} {δ δsim : ℝ≥0}
    (hkey : ∀ key ∈ keyGen.support, R key.1 key.2) (hzk : P.SpecialHVZK R simulate)
    (hclose : ∀ key ∈ keyGen.support,
      CloseTo (simulateConversation simulate key.2) (simulateConversation simulate' key.2)
        (δsim : ℝ≥0∞))
    (hcommit : ∀ key ∈ keyGen.support, ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (A : Forger Y M (T × Z) Query C) {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    eufCmaGame (fiatShamir hashPoint P keyGen) A true ≤
      ForkingReduction.forkingProgramGame
        (keyGen.bind fun key => FiatShamir.coins simulate' A (Qs + Qro) key.2)
        (FiatShamir.signer hashPoint) (fun s => FiatShamir.check hashPoint P s.1)
        (fun s => A.forge s.1 s.2.1) (fun s => s.2.2) true +
        (((Qs * (Qs + Qro) : ℕ) * (δ : ℝ≥0∞)) + ((Qs + Qro : ℕ) * (δsim : ℝ≥0∞))) := by
  rw [eufCma_fiatShamir_eq_lazyProgramHandler]
  simp only [ForkingReduction.forkingProgramGame, FiatShamir.coins, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_le_add_const_on_support _ _ fun key hk =>
    Probability.PMF.bind_apply_le_add_const_on_support _ _ fun c _ => ?_
  simpa only [PMF.bind_map] using
    eufCma_key_hop_le hashPoint hzk (hkey key hk) (hclose key hk) (hcommit key hk) A hA c

/-- Concrete `(Qs, Qro)` Fiat–Shamir EUF-CMA unforgeability bound via the general forking lemma
for any approximate simulator `simulate'` within `δsim` of `simulate` and any concrete fork
success bound `ε_fork`. -/
theorem fiatShamir_eufCma_le_of_fork {X Y T C Z M Query : Type}
    (hashPoint : (M × T) ↪ Query)
    [DecidableEq M] [DecidableEq Query] [Fintype C] [Nonempty C] [DecidableEq C]
    [Nonempty T] [Nonempty Z]
    {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)} {R : X → Y → Prop}
    {simulate simulate' : Y → C → PMF (T × Z)} {δ δsim ε_fork : ℝ≥0}
    (hkey : ∀ key ∈ keyGen.support, R key.1 key.2) (hzk : P.SpecialHVZK R simulate)
    (hclose : ∀ key ∈ keyGen.support,
      CloseTo (simulateConversation simulate key.2) (simulateConversation simulate' key.2)
        (δsim : ℝ≥0∞))
    (hcommit : ∀ key ∈ keyGen.support, ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (A : Forger Y M (T × Z) Query C) {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (hfork : (Forking.fork
      (keyGen.bind fun key => FiatShamir.coins simulate' A (Qs + Qro) key.2)
      (forkingAlgorithm (Classical.arbitrary C) (Qro + 1)
        (FiatShamir.forkingProgram hashPoint P A))).map Option.isSome true ≤ (ε_fork : ℝ≥0∞)) :
    Game.succProbability (eufCmaGame (fiatShamir hashPoint P keyGen) A) ≤
      fiatShamirConcreteError Qs Qro (Fintype.card C) δ δsim ε_fork := by
  have hp := eufCma_fiatShamir_le_forkingProgramGame hashPoint hkey hzk hclose hcommit A hA
  have herr : ((Qs * (Qs + Qro) : ℕ) * (δ : ℝ≥0∞)) + ((Qs + Qro : ℕ) * (δsim : ℝ≥0∞)) =
      (((Qs * (Qs + Qro) : ℕ) : ℝ≥0) * δ + ((Qs + Qro : ℕ) : ℝ≥0) * δsim : ℝ≥0) := by
    simp [ENNReal.coe_add, ENNReal.coe_mul]
  rw [herr] at hp
  have hle := ForkingReduction.succProbability_le_add_forkBound
    (keyGen.bind fun key => FiatShamir.coins simulate' A (Qs + Qro) key.2)
    (FiatShamir.signer hashPoint) (fun s => FiatShamir.check hashPoint P s.1)
    (fun s => FiatShamir.rejectsProgrammed hashPoint P s.1) (fun s => A.forge s.1 s.2.1)
    (fun s => s.2.2) (fun s => (hA s.1 s.2.1).2) hp hfork
  simpa only [fiatShamirConcreteError] using hle

end Signatures

end Cslib.Crypto.Protocols.SigmaProtocol
