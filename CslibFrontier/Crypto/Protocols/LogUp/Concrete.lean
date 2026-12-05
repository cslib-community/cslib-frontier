/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.LogUp
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.TotalProbability
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Event

/-!
# Concrete soundness, completeness, and boundary refutations for Grand-Product and LogUp

This module lifts the univariate algebraic and information-theoretic bounds in
`CslibFrontier/Crypto/Protocols/LogUp.lean` into concrete `Game.SuccWithin` and
`Game.IndistinguishableWithin` bounds over arbitrary concrete resource predicates `(Resource,
Within)`, together with non-vacuous asymptotic `Negligible` recovery and boundary refutations:

* **Grand-product multiset check** (`grandProdVerifyGame`):
  `indistinguishableWithin_grandProdVerifyGame_valid` establishes exact `0`-error completeness on
  equal multisets (`Multiset.ofList a = Multiset.ofList b`), and `succWithin_grandProdVerifyGame`
  proves concrete `k n`-challenge soundness `((D n r : ℝ≥0) / |F n|) ^ (k n)` on distinct
  multisets of length at most `D n r`.
* **LogUp logarithmic-derivative lookup argument** (`logUpVerifyGame`, `logUpEvalGame`):
  `indistinguishableWithin_logUpEvalGame_valid` proves exact `0`-error completeness without pole
  rejection, `indistinguishableWithin_logUpVerifyGame_valid` bounds pole-avoidance completeness
  error by `(k n : ℝ≥0) * ((D n r : ℝ≥0) / q n)`, and `succWithin_logUpVerifyGame` proves concrete
  `k n`-challenge soundness `((D n r : ℝ≥0) / q n) ^ (k n)` under the characteristic guards
  `f.length < q n` and `∀ j, m j < q n`.
* **Asymptotic recovery** (`indistinguishable_logUpVerifyGame`): derives asymptotic
  `Game.Indistinguishable` against `PMF.pure false` when `(D n (r n) : ℝ≥0) / q n ≤ c` (`c < 1`)
  and `k` grows at least linearly (`n ≤ k n`).
* **Non-vacuity boundary refutations**:
  - `not_succWithin_grandProdVerifyGame_of_card_le`: degree `≥ |F|` over `ZMod 2` yields acceptance
    probability `1` on distinct multisets.
  - `not_succWithin_logUpVerifyGame_of_charWraparound`: `f.length = q` over `ZMod q` violates the
    characteristic guard and achieves acceptance probability `((q - 1) / q) ^ k`.
  - `not_succWithin_logUpEvalGame_of_pole`: omitting the pole guard lets `f = [0], t = []` accept at
    `β = 0` (`0⁻¹ = 0`) with probability `1 / q` even though `|S| - 1 = 0`.
  - `not_succWithin_logUpVerifyGame_zero`: `k n₀ = 0` accepts any invalid witness with probability
    `1`.

## Main definitions

* `Cslib.Crypto.Protocols.LogUp.GrandProdProver`,
  `Cslib.Crypto.Protocols.LogUp.grandProdVerifyGame`: randomized grand-product prover and `k`-fold
  challenge check `Game`.
* `Cslib.Crypto.Protocols.LogUp.LogUpProver`,
  `Cslib.Crypto.Protocols.LogUp.logUpVerifyGame`,
  `Cslib.Crypto.Protocols.LogUp.logUpEvalGame`: randomized LogUp prover and `k`-fold challenge check
  games with and without pole-avoidance checks.

## Main results

* `Cslib.Crypto.Protocols.LogUp.indistinguishableWithin_grandProdVerifyGame_valid`,
  `Cslib.Crypto.Protocols.LogUp.succWithin_grandProdVerifyGame`: concrete completeness and `k`-fold
  Schwartz–Zippel soundness for grand-product checks.
* `Cslib.Crypto.Protocols.LogUp.indistinguishableWithin_logUpEvalGame_valid`,
  `Cslib.Crypto.Protocols.LogUp.indistinguishableWithin_logUpVerifyGame_valid`,
  `Cslib.Crypto.Protocols.LogUp.succWithin_logUpVerifyGame`,
  `Cslib.Crypto.Protocols.LogUp.indistinguishable_logUpVerifyGame`: concrete completeness,
  soundness, and non-vacuous asymptotic recovery for LogUp.
* `Cslib.Crypto.Protocols.LogUp.not_succWithin_grandProdVerifyGame_of_card_le`,
  `Cslib.Crypto.Protocols.LogUp.not_succWithin_logUpVerifyGame_of_charWraparound`,
  `Cslib.Crypto.Protocols.LogUp.not_succWithin_logUpEvalGame_of_pole`,
  `Cslib.Crypto.Protocols.LogUp.not_succWithin_logUpVerifyGame_zero`: tight boundary refutations.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.LogUp

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

private theorem map_decide_true {α : Type*} (p : PMF α) (P : α → Prop) [DecidablePred P] :
    (p.map fun x => decide (P x)) true = p.toOuterMeasure {x | P x} :=
  Cslib.Probability.PMF.bind_pure_decide_apply_true p P

private theorem map_decide_false {α : Type*} (p : PMF α) (P : α → Prop) [DecidablePred P] :
    (p.map fun x => decide (P x)) false = p.toOuterMeasure {x | ¬ P x} := by
  rw [← map_decide_true p (fun x => ¬ P x), PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : P x <;> simp [hx]

private theorem bind_true_le_of_support {α : Type*} (p : PMF α) (k : α → PMF Bool) (pre : Set α)
    {bound : ℝ≥0∞} (hpre : ∀ a ∈ p.support, a ∈ pre → (k a) true ≤ bound)
    (hnot : ∀ a ∈ p.support, a ∉ pre → (k a) true = 0) :
    (p.bind k) true ≤ bound := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_add_mul p k pre {true}
    (a₁ := bound) (a₂ := 0)
    (fun a ha hp => by simpa only [PMF.toOuterMeasure_apply_singleton] using hpre a ha hp)
    (fun a ha hn => by
      simpa only [PMF.toOuterMeasure_apply_singleton] using (hnot a ha hn).le)).trans ?_
  simpa only [mul_zero, add_zero, one_mul] using
    mul_le_mul_of_nonneg_right (Cslib.Probability.PMF.toOuterMeasure_le_one p pre)
      (zero_le (a := bound))

section GrandProduct

/-- Randomized prover outputting pairs of field lists `(a, b)` for the grand-product multiset
check. -/
structure GrandProdProver (F : ℕ → Type) where
  /-- Distribution over list pairs `(a, b)` at parameter `n`. -/
  chooseLists : ∀ n, PMF (List (F n) × List (F n))

/-- `k n`-fold independent random-challenge grand-product verification `Game`: sample `(a, b)`
from `P.chooseLists n` and `k n` uniform challenges `γs : Fin (k n) → F n`, accepting iff the
shifted products agree on every challenge. -/
noncomputable def grandProdVerifyGame {F : ℕ → Type} [∀ n, CommRing (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, Fintype (F n)] [∀ n, Nonempty (F n)] (k : ℕ → ℕ) (P : GrandProdProver F) (n : ℕ) :
    Game :=
  (P.chooseLists n).bind fun (a, b) =>
    (PMF.uniformOfFintype (Fin (k n) → F n)).map fun γs =>
      decide (∀ u : Fin (k n), (a.map (fun x => γs u + x)).prod = (b.map (fun x => γs u + x)).prod)

/-- **Grand-product completeness:** any prover supported on equal multisets satisfies
`Game.IndistinguishableWithin` against `PMF.pure true` with error `0`. -/
theorem indistinguishableWithin_grandProdVerifyGame_valid {F : ℕ → Type} {Resource : Type*}
    [∀ n, CommRing (F n)] [∀ n, DecidableEq (F n)] [∀ n, Fintype (F n)] [∀ n, Nonempty (F n)]
    (k : ℕ → ℕ) {Within : ℕ → Resource → GrandProdProver F → Prop}
    (hvalid : ∀ n r P, Within n r P → ∀ a b, (a, b) ∈ (P.chooseLists n).support →
      Multiset.ofList a = Multiset.ofList b) :
    Game.IndistinguishableWithin (grandProdVerifyGame k) (fun _ _ => PMF.pure true) Within
      (fun _ _ => 0) := by
  intro n r P hw
  rw [grandProdVerifyGame]
  have htrue : (P.chooseLists n).bind (fun (a, b) =>
      (PMF.uniformOfFintype (Fin (k n) → F n)).map fun γs =>
        decide (∀ u : Fin (k n), (a.map (fun x => γs u + x)).prod =
          (b.map (fun x => γs u + x)).prod)) = PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨a, b⟩ hab => ?_
    have hperm := Multiset.coe_eq_coe.mp (hvalid n r P hw a b hab)
    have hpred : (fun γs : Fin (k n) → F n => decide (∀ u,
        (a.map (fun x => γs u + x)).prod = (b.map (fun x => γs u + x)).prod)) =
        Function.const _ true := by
      funext γs
      exact decide_eq_true fun u => (hperm.map (fun x => γs u + x)).prod_eq
    dsimp only
    rw [hpred, PMF.map_const]
  rw [htrue, Game.advantage_self]

/-- **Grand-product concrete soundness:** any prover supported on distinct multisets of length at
most `D n r` over a finite integral domain `F n` satisfies `Game.SuccWithin` with bound
`((D n r : ℝ≥0) / Fintype.card (F n)) ^ (k n)`. -/
theorem succWithin_grandProdVerifyGame {F : ℕ → Type} {Resource : Type*}
    [∀ n, CommRing (F n)] [∀ n, IsDomain (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, Fintype (F n)] (k : ℕ → ℕ) {Within : ℕ → Resource → GrandProdProver F → Prop}
    (D : ℕ → Resource → ℕ)
    (hinvalid : ∀ n r P, Within n r P → ∀ a b, (a, b) ∈ (P.chooseLists n).support →
      Multiset.ofList a ≠ Multiset.ofList b ∧ max a.length b.length ≤ D n r) :
    Game.SuccWithin (grandProdVerifyGame k) Within
      (fun n r => ((D n r : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) ^ (k n)) := by
  intro n r P hw
  rw [Game.succProbability, grandProdVerifyGame]
  have hcard0 : (Fintype.card (F n) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfin : ((D n r : ℝ≥0∞) / (Fintype.card (F n) : ℝ≥0∞)) ^ (k n) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hcard0)
  have hle : ((P.chooseLists n).bind fun (a, b) =>
      (PMF.uniformOfFintype (Fin (k n) → F n)).map fun γs =>
        decide (∀ u : Fin (k n),
          (a.map (fun x => γs u + x)).prod = (b.map (fun x => γs u + x)).prod)) true ≤
      ((D n r : ℝ≥0∞) / (Fintype.card (F n) : ℝ≥0∞)) ^ (k n) := by
    refine bind_true_le_of_support _ _ (P.chooseLists n).support
      (fun ⟨a, b⟩ hab _ => ?_) (fun _ hab hn => absurd hab hn)
    obtain ⟨hne, hmax⟩ := hinvalid n r P hw a b hab
    dsimp only
    rw [map_decide_true, ← Cslib.Probability.PMF.pi_uniformOfFintype,
      show {x : Fin (k n) → F n |
        ∀ u, (a.map (fun y => x u + y)).prod = (b.map (fun y => x u + y)).prod} =
        {u : Fin (k n) → F n | ∀ i, u i ∈ {γ : F n |
          (a.map (fun y => γ + y)).prod = (b.map (fun y => γ + y)).prod}} from rfl,
      Cslib.Probability.PMF.toOuterMeasure_pi_forall, Finset.prod_const, Finset.card_fin]
    refine pow_le_pow_left' ((toOuterMeasure_grandProd_eval_eq_le hne).trans ?_) _
    gcongr
  have hnn := ENNReal.toNNReal_mono hfin hle
  simpa only [ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast] using hnn

end GrandProduct

section LogUpGames

/-- Randomized prover outputting `(t, f, m)` triples for LogUp over `ZMod (q n)`. -/
structure LogUpProver (q : ℕ → ℕ) where
  /-- Distribution over `(table, witness, multiplicities)` triples at parameter `n`. -/
  chooseWitness : ∀ n, PMF (Σ (t : List (ZMod (q n))), List (ZMod (q n)) × (Fin t.length → ℕ))

/-- `k n`-fold independent random-challenge LogUp verification `Game` with explicit pole-avoidance
checks `βs u + x ≠ 0` and `βs u + y ≠ 0` on every challenge coordinate `u : Fin (k n)`. -/
noncomputable def logUpVerifyGame (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (P : LogUpProver q) (n : ℕ) : Game :=
  (P.chooseWitness n).bind fun ⟨t, f, m⟩ =>
    (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).map fun βs =>
      decide (∀ u : Fin (k n),
        (∀ x ∈ f, βs u + x ≠ 0) ∧ (∀ y ∈ t, βs u + y ≠ 0) ∧
          logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))

/-- Pole-unconstrained LogUp evaluation `Game`, without excluding poles `βs u = -x` (`0⁻¹ = 0`).
Useful both for `0`-error completeness on valid lookups and for witnessing the `0⁻¹ = 0` pole
boundary when pole checks are omitted. -/
noncomputable def logUpEvalGame (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (P : LogUpProver q) (n : ℕ) : Game :=
  (P.chooseWitness n).bind fun ⟨t, f, m⟩ =>
    (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).map fun βs =>
      decide (∀ u : Fin (k n), logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))

/-- **Pole-unconstrained LogUp completeness:** on valid lookups (`t.Nodup`, `∀ x ∈ f, x ∈ t`,
`∀ j, m j = f.count t[j]`), `logUpEvalGame` is `0`-error indistinguishable from `PMF.pure true`. -/
theorem indistinguishableWithin_logUpEvalGame_valid {Resource : Type*} (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] {Within : ℕ → Resource → LogUpProver q → Prop}
    (hvalid : ∀ n r P, Within n r P →
      ∀ t f m, ⟨t, f, m⟩ ∈ (P.chooseWitness n).support →
        t.Nodup ∧ (∀ x ∈ f, x ∈ t) ∧ (∀ j : Fin t.length, m j = f.count t[j])) :
    Game.IndistinguishableWithin (logUpEvalGame q k) (fun _ _ => PMF.pure true) Within
      (fun _ _ => 0) := by
  intro n r P hw
  dsimp only [logUpEvalGame]
  have htrue : (P.chooseWitness n).bind (fun ⟨t, f, m⟩ =>
      (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).map fun βs =>
        decide (∀ u : Fin (k n),
          logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))) = PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨t, f, m⟩ hmem => ?_
    obtain ⟨ht, hf, hm⟩ := hvalid n r P hw t f m hmem
    dsimp only
    have hpred : (fun βs : Fin (k n) → ZMod (q n) =>
        decide (∀ u : Fin (k n), logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))) =
        Function.const _ true :=
      funext fun βs => decide_eq_true fun u => logUp_complete_eval ht hf hm (βs u)
    rw [hpred, PMF.map_const]
  rw [htrue, Game.advantage_self]

/-- **Pole-avoiding LogUp completeness:** on valid lookups with support cardinality
`(f.toFinset ∪ t.toFinset).card ≤ D n r`, `logUpVerifyGame` differs from `PMF.pure true` by at
most `(k n : ℝ≥0) * ((D n r : ℝ≥0) / q n)` (the union-bound probability of hitting a pole). -/
theorem indistinguishableWithin_logUpVerifyGame_valid {Resource : Type*} (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] {Within : ℕ → Resource → LogUpProver q → Prop}
    (D : ℕ → Resource → ℕ)
    (hvalid : ∀ n r P, Within n r P →
      ∀ t f m, ⟨t, f, m⟩ ∈ (P.chooseWitness n).support →
        t.Nodup ∧ (∀ x ∈ f, x ∈ t) ∧ (∀ j : Fin t.length, m j = f.count t[j]) ∧
          (f.toFinset ∪ t.toFinset).card ≤ D n r) :
    Game.IndistinguishableWithin (logUpVerifyGame q k) (fun _ _ => PMF.pure true) Within
      (fun n r => (k n : ℝ≥0) * ((D n r : ℝ≥0) / (q n : ℝ≥0))) := by
  intro n r P hw
  rw [Game.advantage_pure_true, Game.failProbability]
  dsimp only [logUpVerifyGame]
  have hq0 : (q n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (q n)).ne_zero
  have hfin : (k n : ℝ≥0∞) * ((D n r : ℝ≥0∞) / (q n : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hq0)
  have hfail : ((P.chooseWitness n).bind fun ⟨t, f, m⟩ =>
      (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).map fun βs =>
        decide (∀ u : Fin (k n), (∀ x ∈ f, βs u + x ≠ 0) ∧ (∀ y ∈ t, βs u + y ≠ 0) ∧
          logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))) false ≤
      (k n : ℝ≥0∞) * ((D n r : ℝ≥0∞) / (q n : ℝ≥0∞)) := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_add_mul (P.chooseWitness n) _
      (P.chooseWitness n).support {false} (a₁ := (k n : ℝ≥0∞) * ((D n r : ℝ≥0∞) / (q n : ℝ≥0∞)))
      (a₂ := 0) (fun ⟨t, f, m⟩ hmem _ => ?_) (fun _ hm hn => absurd hm hn)).trans ?_
    · obtain ⟨ht, hf, hm, hcard⟩ := hvalid n r P hw t f m hmem
      dsimp only
      rw [PMF.toOuterMeasure_apply_singleton, map_decide_false]
      refine ((PMF.toOuterMeasure _).mono (s₂ := {βs : Fin (k n) → ZMod (q n) |
          ∃ u : Fin (k n), βs u ∈ (f.toFinset ∪ t.toFinset).image (-·)}) fun βs hβs => ?_).trans
        ?_
      · simp only [not_forall, Set.mem_ofPred_eq] at hβs ⊢
        obtain ⟨u, hu⟩ := hβs
        refine ⟨u, ?_⟩
        by_contra hnotmem
        apply hu
        refine ⟨fun x hx => ?_, fun y hy => ?_, logUp_complete_eval ht hf hm (βs u)⟩
        · intro h0
          exact hnotmem (Finset.mem_image.mpr
            ⟨x, Finset.mem_union_left _ (List.mem_toFinset.mpr hx),
              (eq_neg_of_add_eq_zero_left h0).symm⟩)
        · intro h0
          exact hnotmem (Finset.mem_image.mpr
            ⟨y, Finset.mem_union_right _ (List.mem_toFinset.mpr hy),
              (eq_neg_of_add_eq_zero_left h0).symm⟩)
      · rw [← Cslib.Probability.PMF.pi_uniformOfFintype]
        refine (Cslib.Probability.PMF.toOuterMeasure_pi_exists_le _ _).trans ?_
        calc
          ∑ _u : Fin (k n), (PMF.uniformOfFintype (ZMod (q n))).toOuterMeasure
              ↑((f.toFinset ∪ t.toFinset).image (-·))
            ≤ ∑ _u : Fin (k n), ((D n r : ℝ≥0∞) / (q n : ℝ≥0∞)) := by
              refine Finset.sum_le_sum fun _ _ => ?_
              rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
              gcongr
              have hsub : (Finset.univ.filter fun β : ZMod (q n) =>
                  β ∈ (↑((f.toFinset ∪ t.toFinset).image (-·)) : Set (ZMod (q n)))) ⊆
                  (f.toFinset ∪ t.toFinset).image (-·) := fun _ hx =>
                Finset.mem_coe.mp (Finset.mem_filter.mp hx).2
              exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hcard
          _ = (k n : ℝ≥0∞) * ((D n r : ℝ≥0∞) / (q n : ℝ≥0∞)) := by simp
    · simpa only [mul_zero, add_zero, one_mul] using
        mul_le_mul_of_nonneg_right
          (Cslib.Probability.PMF.toOuterMeasure_le_one (P.chooseWitness n)
            (P.chooseWitness n).support)
          (zero_le (a := (k n : ℝ≥0∞) * ((D n r : ℝ≥0∞) / (q n : ℝ≥0∞))))
  have hnn := ENNReal.toNNReal_mono hfin hfail
  simpa only [ENNReal.toNNReal_mul, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast] using hnn

/-- **LogUp concrete soundness:** over prime fields `ZMod (q n)`, any prover supported on invalid
witnesses obeying the characteristic guards (`f.length < q n`, `∀ j, m j < q n`) and degree
bound `(f.toFinset ∪ t.toFinset).card - 1 ≤ D n r` satisfies `Game.SuccWithin` with bound
`((D n r : ℝ≥0) / q n) ^ (k n)`. -/
theorem succWithin_logUpVerifyGame {Resource : Type*} (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    {Within : ℕ → Resource → LogUpProver q → Prop} (D : ℕ → Resource → ℕ)
    (hinvalid : ∀ n r P, Within n r P →
      ∀ t f m, ⟨t, f, m⟩ ∈ (P.chooseWitness n).support →
        t.Nodup ∧ f.length < q n ∧ (∀ j : Fin t.length, m j < q n) ∧
          ((∃ x ∈ f, x ∉ t) ∨ (∃ j : Fin t.length, m j ≠ f.count t[j])) ∧
          (f.toFinset ∪ t.toFinset).card - 1 ≤ D n r) :
    Game.SuccWithin (logUpVerifyGame q k) Within
      (fun n r => ((D n r : ℝ≥0) / (q n : ℝ≥0)) ^ (k n)) := by
  intro n r P hw
  rw [Game.succProbability, logUpVerifyGame]
  have hq0 : (q n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (q n)).ne_zero
  have hfin : ((D n r : ℝ≥0∞) / (q n : ℝ≥0∞)) ^ (k n) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hq0)
  have hle : ((P.chooseWitness n).bind fun ⟨t, f, m⟩ =>
      (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).map fun βs =>
        decide (∀ u : Fin (k n), (∀ x ∈ f, βs u + x ≠ 0) ∧ (∀ y ∈ t, βs u + y ≠ 0) ∧
          logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))) true ≤
      ((D n r : ℝ≥0∞) / (q n : ℝ≥0∞)) ^ (k n) := by
    refine bind_true_le_of_support _ _ (P.chooseWitness n).support
      (fun ⟨t, f, m⟩ hmem _ => ?_) (fun _ hm hn => absurd hm hn)
    obtain ⟨ht, hf, hm, hinv, hdeg⟩ := hinvalid n r P hw t f m hmem
    dsimp only
    rw [map_decide_true, ← Cslib.Probability.PMF.pi_uniformOfFintype,
      show {x : Fin (k n) → ZMod (q n) | ∀ u, (∀ y ∈ f, x u + y ≠ 0) ∧
        (∀ y ∈ t, x u + y ≠ 0) ∧ logUpWitnessEval f (x u) = logUpTableEval t m (x u)} =
        {u : Fin (k n) → ZMod (q n) | ∀ i, u i ∈ {β : ZMod (q n) |
          (∀ y ∈ f, β + y ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
            logUpWitnessEval f β = logUpTableEval t m β}} from rfl,
      Cslib.Probability.PMF.toOuterMeasure_pi_forall, Finset.prod_const, Finset.card_fin]
    refine pow_le_pow_left' ((toOuterMeasure_logUp_eval_eq_le ht hf hm hinv).trans ?_) _
    gcongr
  have hnn := ENNReal.toNNReal_mono hfin hle
  simpa only [ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast] using hnn

/-- **Asymptotic recovery for LogUp:** along any schedule where `D n (r n) / q n ≤ c < 1` and the
repetition count grows at least linearly (`n ≤ k n`), `Game.SuccWithin` yields asymptotic
`Game.Indistinguishable` against `PMF.pure false` with negligible soundness error. -/
theorem indistinguishable_logUpVerifyGame {Resource : Type*} (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] {Within : ℕ → Resource → LogUpProver q → Prop}
    (D : ℕ → Resource → ℕ) {Admissible : LogUpProver q → Prop}
    (PolyResource : (ℕ → Resource) → Prop)
    (hinvalid : ∀ n r P, Within n r P →
      ∀ t f m, ⟨t, f, m⟩ ∈ (P.chooseWitness n).support →
        t.Nodup ∧ f.length < q n ∧ (∀ j : Fin t.length, m j < q n) ∧
          ((∃ x ∈ f, x ∉ t) ∨ (∃ j : Fin t.length, m j ≠ f.count t[j])) ∧
          (f.toFinset ∪ t.toFinset).card - 1 ≤ D n r)
    (hsched : ∀ P, Admissible P →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) P)
    (hc : ∀ r : ℕ → Resource, PolyResource r → ∃ c : ℝ≥0, c < 1 ∧
      ∀ n, (D n (r n) : ℝ≥0) / (q n : ℝ≥0) ≤ c)
    (hk : ∀ n, n ≤ k n) :
    Game.Indistinguishable (logUpVerifyGame q k) (fun _ _ => PMF.pure false) Admissible := by
  refine (succWithin_logUpVerifyGame q k D hinvalid).indistinguishable_pure_false
    PolyResource hsched fun r hr => ?_
  obtain ⟨c, hc1, hcle⟩ := hc r hr
  refine negligible_of_le (negligible_geometric hc1) fun n => ?_
  have hbase : ((D n (r n) : ℝ≥0) / (q n : ℝ≥0)) ^ (k n) ≤ c ^ (k n) :=
    pow_le_pow_left₀ zero_le (hcle n) (k n)
  exact hbase.trans (pow_le_pow_of_le_one zero_le hc1.le (hk n))

end LogUpGames

section BoundaryRefutations

/-- **Degree-vs-field-size refutation (`grandProdVerifyGame`):** over `ZMod 2`, the distinct
multisets `[0, 1]` and `[0, 1, 0, 1]` evaluate identically at every field point `γ : ZMod 2`, so
the verifier accepts with probability `1` for every repetition schedule `k`, refuting
`Game.SuccWithin` at every threshold `ε n₀ r₀ < 1`. -/
theorem not_succWithin_grandProdVerifyGame_of_card_le {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → GrandProdProver (fun _ => ZMod 2) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (P : GrandProdProver (fun _ => ZMod 2))
    (hP : P.chooseLists n₀ = PMF.pure ([0, 1], [0, 1, 0, 1]))
    (hw : Within n₀ r₀ P) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (grandProdVerifyGame (F := fun _ => ZMod 2) k) Within ε := by
  intro hsucc
  have h1 : Game.succProbability (grandProdVerifyGame (F := fun _ => ZMod 2) k P n₀) = 1 := by
    rw [Game.succProbability, grandProdVerifyGame, hP, PMF.pure_bind]
    dsimp only
    have hpred : (fun γs : Fin (k n₀) → ZMod 2 =>
        decide (∀ u : Fin (k n₀),
          (([0, 1] : List (ZMod 2)).map (fun x => γs u + x)).prod =
          (([0, 1, 0, 1] : List (ZMod 2)).map (fun x => γs u + x)).prod)) =
        Function.const _ true := by
      funext γs
      refine decide_eq_true fun u => ?_
      generalize γs u = hγ
      fin_cases hγ <;> decide
    rw [hpred, PMF.map_const]
    simp
  exact not_le_of_gt hε (h1 ▸ hsucc n₀ r₀ P hw)

/-- **Characteristic-wraparound refutation (`logUpVerifyGame`):** violating `f.length < q n₀` via
`f₀ = List.replicate (q n₀) (1 : ZMod (q n₀))` against the empty table `t₀ = []` makes
`logUpWitnessEval f₀ β = 0 = logUpTableEval [] Fin.elim0 β` for every `β`, so `logUpVerifyGame`
accepts with probability `((q n₀ - 1 : ℝ≥0) / q n₀) ^ (k n₀)`, refuting `Game.SuccWithin` at any
strictly smaller threshold. -/
theorem not_succWithin_logUpVerifyGame_of_charWraparound {Resource : Type*} (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (Within : ℕ → Resource → LogUpProver q → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (P : LogUpProver q)
    (hP : P.chooseWitness n₀ =
      PMF.pure ⟨[], List.replicate (q n₀) (1 : ZMod (q n₀)), Fin.elim0⟩)
    (hw : Within n₀ r₀ P) (hε : ε n₀ r₀ < (((q n₀ - 1 : ℕ) : ℝ≥0) / (q n₀ : ℝ≥0)) ^ (k n₀)) :
    ¬ Game.SuccWithin (logUpVerifyGame q k) Within ε := by
  intro hsucc
  have hq : Nat.Prime (q n₀) := Fact.out
  have hprob : Game.succProbability (logUpVerifyGame q k P n₀) =
      (((q n₀ - 1 : ℕ) : ℝ≥0) / (q n₀ : ℝ≥0)) ^ (k n₀) := by
    rw [Game.succProbability, logUpVerifyGame, hP, PMF.pure_bind]
    dsimp only
    rw [map_decide_true, ← Cslib.Probability.PMF.pi_uniformOfFintype,
      show {x : Fin (k n₀) → ZMod (q n₀) | ∀ u,
        (∀ y ∈ List.replicate (q n₀) (1 : ZMod (q n₀)), x u + y ≠ 0) ∧
        (∀ y ∈ ([] : List (ZMod (q n₀))), x u + y ≠ 0) ∧
        logUpWitnessEval (List.replicate (q n₀) (1 : ZMod (q n₀))) (x u) =
          logUpTableEval ([] : List (ZMod (q n₀))) Fin.elim0 (x u)} =
        {u : Fin (k n₀) → ZMod (q n₀) | ∀ i, u i ∈ {β : ZMod (q n₀) |
          (∀ y ∈ List.replicate (q n₀) (1 : ZMod (q n₀)), β + y ≠ 0) ∧
          (∀ y ∈ ([] : List (ZMod (q n₀))), β + y ≠ 0) ∧
          logUpWitnessEval (List.replicate (q n₀) (1 : ZMod (q n₀))) β =
            logUpTableEval ([] : List (ZMod (q n₀))) Fin.elim0 β}} from rfl,
      Cslib.Probability.PMF.toOuterMeasure_pi_forall, Finset.prod_const, Finset.card_fin]
    have hcoord : (PMF.uniformOfFintype (ZMod (q n₀))).toOuterMeasure
        {β : ZMod (q n₀) | (∀ x ∈ List.replicate (q n₀) (1 : ZMod (q n₀)), β + x ≠ 0) ∧
          (∀ y ∈ ([] : List (ZMod (q n₀))), β + y ≠ 0) ∧
          logUpWitnessEval (List.replicate (q n₀) (1 : ZMod (q n₀))) β =
            logUpTableEval ([] : List (ZMod (q n₀))) Fin.elim0 β} =
        ((q n₀ - 1 : ℕ) : ℝ≥0∞) / (q n₀ : ℝ≥0∞) := by
      have heq_set : {β : ZMod (q n₀) |
          (∀ x ∈ List.replicate (q n₀) (1 : ZMod (q n₀)), β + x ≠ 0) ∧
            (∀ y ∈ ([] : List (ZMod (q n₀))), β + y ≠ 0) ∧
            logUpWitnessEval (List.replicate (q n₀) (1 : ZMod (q n₀))) β =
              logUpTableEval ([] : List (ZMod (q n₀))) Fin.elim0 β} =
          {β : ZMod (q n₀) | β ≠ -1} := by
        ext β
        simp only [Set.mem_ofPred_eq, List.mem_replicate, ne_eq, List.not_mem_nil, false_implies,
          implies_true, true_and, logUpWitnessEval, logUpTableEval, List.length_nil,
          Finset.univ_eq_empty, Finset.sum_empty, List.map_replicate, List.sum_replicate,
          nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
        constructor
        · rintro ⟨h, _⟩ h1
          exact h 1 ⟨hq.ne_zero, rfl⟩ (by rw [h1, neg_add_cancel])
        · intro h
          refine ⟨?_, by simp⟩
          rintro x ⟨_, rfl⟩ hadd
          exact h (eq_neg_of_add_eq_zero_left hadd)
      rw [heq_set, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
      have hcard_flt : (Finset.univ.filter (· ∈ {β : ZMod (q n₀) | β ≠ -1})).card = q n₀ - 1 := by
        rw [show Finset.univ.filter (· ∈ {β : ZMod (q n₀) | β ≠ -1}) =
            Finset.univ.erase (-1 : ZMod (q n₀)) from by
              ext x
              simp,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [hcard_flt, div_eq_mul_inv]
    rw [hcoord, ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast,
      ENNReal.toNNReal_natCast]
  exact not_le_of_gt hε (hprob ▸ hsucc n₀ r₀ P hw)

/-- **Pole-collision refutation (`logUpEvalGame`):** without the pole-avoidance guard, the invalid
witness `f₀ = [0], t₀ = []` has `(|S| - 1) / q = 0`, yet accepts at `β = 0` (`0⁻¹ = 0`) when
`k n₀ = 1` with probability `1 / q n₀ > 0`, refuting `Game.SuccWithin` at any `< 1 / q`. -/
theorem not_succWithin_logUpEvalGame_of_pole {Resource : Type*} (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (Within : ℕ → Resource → LogUpProver q → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (hk : k n₀ = 1) (P : LogUpProver q)
    (hP : P.chooseWitness n₀ = PMF.pure ⟨[], [(0 : ZMod (q n₀))], Fin.elim0⟩)
    (hw : Within n₀ r₀ P) (hε : ε n₀ r₀ < 1 / (q n₀ : ℝ≥0)) :
    ¬ Game.SuccWithin (logUpEvalGame q k) Within ε := by
  intro hsucc
  have hprob : Game.succProbability (logUpEvalGame q k P n₀) = 1 / (q n₀ : ℝ≥0) := by
    rw [Game.succProbability, logUpEvalGame, hP, PMF.pure_bind]
    dsimp only
    rw [map_decide_true, ← Cslib.Probability.PMF.pi_uniformOfFintype,
      show {x : Fin (k n₀) → ZMod (q n₀) | ∀ u,
        logUpWitnessEval ([(0 : ZMod (q n₀))]) (x u) =
          logUpTableEval ([] : List (ZMod (q n₀))) Fin.elim0 (x u)} =
        {u : Fin (k n₀) → ZMod (q n₀) | ∀ i, u i ∈ {β : ZMod (q n₀) |
          logUpWitnessEval ([(0 : ZMod (q n₀))]) β =
            logUpTableEval ([] : List (ZMod (q n₀))) Fin.elim0 β}} from rfl,
      Cslib.Probability.PMF.toOuterMeasure_pi_forall, Finset.prod_const, Finset.card_fin,
      hk, pow_one]
    have heq_set : {β : ZMod (q n₀) |
        logUpWitnessEval ([(0 : ZMod (q n₀))]) β =
          logUpTableEval ([] : List (ZMod (q n₀))) Fin.elim0 β} = {(0 : ZMod (q n₀))} := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, logUpWitnessEval, logUpTableEval,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_nil,
        Finset.univ_eq_empty, Finset.sum_empty, inv_eq_zero]
    rw [heq_set, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div]
  exact not_le_of_gt hε (hprob ▸ hsucc n₀ r₀ P hw)

/-- **`k = 0` repetition refutation (`logUpVerifyGame`):** when `k n₀ = 0`, every verifier check
over `Fin 0` holds vacuously, so any adversary wins `logUpVerifyGame` with probability `1`,
refuting `Game.SuccWithin` at every threshold `ε n₀ r₀ < 1`. -/
theorem not_succWithin_logUpVerifyGame_zero {Resource : Type*} (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (Within : ℕ → Resource → LogUpProver q → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (hk : k n₀ = 0)
    (P : LogUpProver q) (hw : Within n₀ r₀ P) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (logUpVerifyGame q k) Within ε := by
  intro hsucc
  have h1 : Game.succProbability (logUpVerifyGame q k P n₀) = 1 := by
    rw [Game.succProbability, logUpVerifyGame]
    have hinner : ∀ w : Σ (t : List (ZMod (q n₀))), List (ZMod (q n₀)) × (Fin t.length → ℕ),
        (PMF.uniformOfFintype (Fin (k n₀) → ZMod (q n₀))).map (fun βs =>
          let ⟨t, f, m⟩ := w
          decide (∀ u : Fin (k n₀), (∀ x ∈ f, βs u + x ≠ 0) ∧
            (∀ y ∈ t, βs u + y ≠ 0) ∧
            logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))) =
          PMF.pure true := by
      rintro ⟨t, f, m⟩
      have hpred : (fun βs : Fin (k n₀) → ZMod (q n₀) =>
          decide (∀ u : Fin (k n₀), (∀ x ∈ f, βs u + x ≠ 0) ∧
            (∀ y ∈ t, βs u + y ≠ 0) ∧
            logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))) =
          Function.const _ true :=
        funext fun _ => decide_eq_true fun u => Fin.elim0 (hk ▸ u)
      dsimp only
      rw [hpred, PMF.map_const]
    have hgame : (P.chooseWitness n₀).bind (fun ⟨t, f, m⟩ =>
        (PMF.uniformOfFintype (Fin (k n₀) → ZMod (q n₀))).map fun βs =>
          decide (∀ u : Fin (k n₀), (∀ x ∈ f, βs u + x ≠ 0) ∧
            (∀ y ∈ t, βs u + y ≠ 0) ∧
            logUpWitnessEval f (βs u) = logUpTableEval t m (βs u))) =
        PMF.pure true := by
      simp_rw [hinner, PMF.bind_const]
    rw [hgame]
    simp
  exact not_le_of_gt hε (h1 ▸ hsucc n₀ r₀ P hw)

end BoundaryRefutations

end Cslib.Crypto.Protocols.LogUp
