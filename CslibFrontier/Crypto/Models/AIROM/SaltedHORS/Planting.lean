/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product.Resample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Key Planting and Unrevealed-Key Hit Bounds for Salted HORS

Supporting lemmas (private-imported by `CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Reduction`)
for simultaneous public-key planting, blind-oracle coupling via `OracleComp.latchHandler`, the
revealed-coordinate conditional key distribution `skDist`, and the unrevealed secret-key hit and
guess bound `expect_hitKeyMass_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedHORS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Planting

variable {Salt K R Msg State : Type} {t k : ℕ}

/-- Overwrite the `(a, i, sk i)` coordinates of `H` with `y i`. -/
@[expose] public def plantKey [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (sk : Fin t → K) (H : Salt × Fin t × K → R) (y : Fin t → R) :
    Salt × Fin t × K → R :=
  fun (a', i', x') => if a' = a ∧ x' = sk i' then y i' else H (a', i', x')

private theorem keyCoord_inj (a : Salt) (sk : Fin t → K) :
    Function.Injective (fun i : Fin t => (a, i, sk i)) := fun _ _ h => by
  cases h
  rfl

private theorem plantKey_eq_extend [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (sk : Fin t → K) (H : Salt × Fin t × K → R) (y : Fin t → R) :
    Function.extend (fun i : Fin t => (a, i, sk i)) y H = plantKey a sk H y := by
  funext ⟨a', i', x'⟩
  have hinj : Function.Injective (fun i : Fin t => (a, i, sk i)) := keyCoord_inj a sk
  by_cases h : a' = a ∧ x' = sk i'
  · rcases h with ⟨rfl, rfl⟩
    simpa [plantKey] using hinj.extend_apply y H i'
  · have hnot : ¬ ∃ i : Fin t, (a, i, sk i) = (a', i', x') := by
      rintro ⟨i, hi⟩
      cases hi
      exact h ⟨rfl, rfl⟩
    simp [plantKey, h, Function.extend_apply' _ _ _ hnot]

/-- Expectation invariance under simultaneously re-sampling all unfixed `(a, i, sk i)` entries. -/
public theorem sum_toReal_plantKey_eq
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × Fin t × K) R P)
    (a : Salt) (sk : Fin t → K) (hfree : ∀ i : Fin t, (a, i, sk i) ∉ O.fixed)
    (g : (Salt × Fin t × K → R) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H, (O.toPMF H).toReal *
        ∑ y : Fin t → R, (uniformOracle (Fin t) R y).toReal * g (plantKey a sk H y) := by
  classical
  have hbind := O.toPMF_bind_bind_extend (e := fun i : Fin t => (a, i, sk i))
    (keyCoord_inj a sk) hfree
    (fun H => PMF.pure H)
  simp only [PMF.bind_pure, plantKey_eq_extend] at hbind
  conv_lhs => rw [← hbind]
  simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H₀ _ => ?_
  have hterm (y : Fin t → R) :
      ∑ H, (PMF.pure (plantKey a sk H₀ y) H).toReal * g H = g (plantKey a sk H₀ y) :=
    Probability.PMF.sum_pure_toReal_mul (Finset.mem_univ _) g
  rw [show (∑ H, ((O.toPMF H₀).toReal *
        ∑ y, (uniformOracle (Fin t) R y).toReal *
          (PMF.pure (plantKey a sk H₀ y) H).toReal) * g H) =
      ∑ y, (O.toPMF H₀).toReal * ((uniformOracle (Fin t) R y).toReal *
        ∑ H, (PMF.pure (plantKey a sk H₀ y) H).toReal * g H) by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Blind oracle answering revealed coordinates `(a, i, x)` (`rev i = some x`) with `y i` and all
other coordinates with `H`. -/
@[expose] public def blindOracle [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (y : Fin t → R) (H : Salt × Fin t × K → R)
    (rev : Fin t → Option K) : Salt × Fin t × K → R :=
  fun (a', i', x') => if a' = a ∧ rev i' = some x' then y i' else H (a', i', x')

/-- Query predicate detecting a hit on an unrevealed secret-key coordinate `(a, i, sk i)`. -/
@[expose] public def unrevHit [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (sk : Fin t → K) (rev : Fin t → Option K) : Salt × Fin t × K → Bool :=
  fun (qa, qi, qx) => decide (qa = a ∧ qx = sk qi ∧ rev qi = none)

/-- Extend revealed table `rev` with the secret-key coordinates opened by signing `m`. -/
@[expose] public def revealRev (S : Msg → Fin k → Fin t)
    (rev : Fin t → Option K) (m : Msg) (sk : Fin t → K) : Fin t → Option K :=
  fun i => if ∃ j : Fin k, S m j = i then some (sk i) else rev i

/-- Invariant: `rev i` is populated iff slot `i` is covered by some message in `log`. -/
@[expose] public def RevCovers (S : Msg → Fin k → Fin t) (log : List Msg)
    (rev : Fin t → Option K) : Prop :=
  ∀ i : Fin t, (rev i).isSome ↔ ∃ m ∈ log, ∃ j : Fin k, S m j = i

/-- Invariant: every populated entry of `rev` agrees with `sk`. -/
@[expose] public def RevAgrees (rev : Fin t → Option K) (sk : Fin t → K) : Prop :=
  ∀ i : Fin t, ∀ x : K, rev i = some x → sk i = x

/-- `revealRev` preserves `RevCovers` when prepending `m` to `log`. -/
public theorem revCovers_reveal {S : Msg → Fin k → Fin t} {log : List Msg}
    {rev : Fin t → Option K} (hcov : RevCovers S log rev) (m : Msg) (sk : Fin t → K) :
    RevCovers S (m :: log) (revealRev S rev m sk) := fun i => by
  unfold revealRev
  by_cases h : ∃ j : Fin k, S m j = i
  · simp [h]
  · simp [h, hcov i]

/-- `revealRev` preserves `RevAgrees`. -/
public theorem revAgrees_reveal {S : Msg → Fin k → Fin t} {rev : Fin t → Option K}
    {sk : Fin t → K} (hag : RevAgrees rev sk) (m : Msg) :
    RevAgrees (revealRev S rev m sk) sk := fun i x hx => by
  unfold revealRev at hx
  by_cases h : ∃ j : Fin k, S m j = i
  · exact (by simpa [h] using hx : sk i = x)
  · exact hag i x (by simpa [h] using hx)

/-- `plantKey` agrees with `blindOracle` on every query not triggering `unrevHit`. -/
public theorem plantKey_eq_blindOracle [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (sk : Fin t → K) (y : Fin t → R) (H : Salt × Fin t × K → R)
    {rev : Fin t → Option K} (hag : RevAgrees rev sk) {q : Salt × Fin t × K}
    (hno : unrevHit a sk rev q = false) :
    plantKey a sk H y q = blindOracle a y H rev q := by
  rcases q with ⟨qa, qi, qx⟩
  simp only [unrevHit, decide_eq_false_iff_not, not_and] at hno
  simp only [plantKey, blindOracle]
  by_cases ha : qa = a
  · by_cases hx : qx = sk qi
    · cases hr : rev qi with
      | none => exact absurd hr (hno ha hx)
      | some x => simp [ha, hx, hag qi x hr]
    · simp [ha, hx, show rev qi ≠ some qx from fun hr => hx (hag qi qx hr).symm]
  · simp [ha]

private theorem rev_eq_none_of_firstUncovered {S : Msg → Fin k → Fin t} {log : List Msg}
    {rev : Fin t → Option K} (hcov : RevCovers S log rev) {m : Msg} {j : Fin k}
    (hj : firstUncovered S log m = some j) : rev (S m j) = none := by
  have hspec := firstUncovered_spec hj
  cases hr : rev (S m j) with
  | none => rfl
  | some x =>
    have hex : (rev (S m j)).isSome = true := by simp [hr]
    obtain ⟨m', hm', j', heq⟩ := (hcov (S m j)).mp hex
    exact absurd heq (hspec m' hm' j')

/-! ### Conditional Secret-Key Distribution `skDist` -/

/-- Product distribution on `Fin t -> K` fixing revealed coordinates to `rev` and sampling all
unrevealed coordinates independently and uniformly from `K`. -/
@[expose] public noncomputable def skDist [Fintype K] [Nonempty K]
    (rev : Fin t → Option K) : PMF (Fin t → K) :=
  Probability.PMF.pi fun i =>
    match rev i with
    | some x => PMF.pure x
    | none => PMF.uniformOfFintype K

/-- With no revealed coordinates, `skDist` is `uniformOracle (Fin t) K`. -/
public theorem skDist_none [Fintype K] [Nonempty K] :
    skDist (fun _ : Fin t => (none : Option K)) = uniformOracle (Fin t) K := by
  ext sk
  simp only [skDist, Probability.PMF.pi_apply, uniformOracle, PMF.uniformOfFintype_apply,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

/-- Every secret key in the support of `skDist rev` agrees with `rev`. -/
public theorem mem_support_skDist_agrees [Fintype K] [Nonempty K]
    {rev : Fin t → Option K} {sk : Fin t → K} (hsk : sk ∈ (skDist rev).support) :
    RevAgrees rev sk := by
  intro i x hx
  simp only [skDist, PMF.mem_support_iff, Probability.PMF.pi_apply, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_const] at hsk
  simpa [hx, PMF.pure_apply] using hsk i

/-- Exact single-coordinate marginal of `skDist` on any unrevealed index. -/
public theorem skDist_marginal_eq [Fintype K] [Nonempty K] [DecidableEq K]
    (rev : Fin t → Option K) {i : Fin t} (hi : rev i = none) (x : K) :
    ∑ sk : Fin t → K, (skDist rev sk).toReal * (if sk i = x then (1 : ℝ) else 0) =
      (Fintype.card K : ℝ)⁻¹ := by
  let p : Fin t → PMF K := fun j =>
    match rev j with
    | some v => PMF.pure v
    | none => PMF.uniformOfFintype K
  have h := Probability.PMF.sum_pi_mul_update p i (fun sk => if sk i = x then (1 : ℝ) else 0)
  change ∑ sk : Fin t → K, (Probability.PMF.pi p sk).toReal * _ = _
  rw [h]
  have hinner (sk : Fin t → K) :
      ∑ v : K, (p i v).toReal * (if Function.update sk i v i = x then (1 : ℝ) else 0) =
        (Fintype.card K : ℝ)⁻¹ := by
    simp only [p, hi, Function.update_self, Probability.PMF.uniformOfFintype_apply_toReal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- Revealing the coordinates of `m` from `sk₀ ~ skDist rev` and resampling the remaining
unrevealed coordinates from `skDist (revealRev S rev m sk₀)` has marginal distribution
`skDist rev`. -/
public theorem skDist_bind_reveal [Fintype K] [Nonempty K]
    (S : Msg → Fin k → Fin t) (rev : Fin t → Option K) (m : Msg) :
    ((skDist rev).bind fun sk₀ => skDist (revealRev S rev m sk₀)) = skDist rev := by
  classical
  let p : Fin t → PMF K := fun i =>
    match rev i with
    | some x => PMF.pure x
    | none => PMF.uniformOfFintype K
  let f (i : Fin t) (x₁ x₀ : K) : ℝ≥0∞ :=
    p i x₀ * if ∃ j : Fin k, S m j = i then (if x₁ = x₀ then 1 else 0) else p i x₁
  ext sk₁
  rw [PMF.bind_apply, tsum_fintype]
  have hterm (sk₀ : Fin t → K) :
      skDist rev sk₀ * skDist (revealRev S rev m sk₀) sk₁ = ∏ i : Fin t, f i (sk₁ i) (sk₀ i) := by
    simp only [skDist, Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold revealRev f p
    by_cases h : ∃ j : Fin k, S m j = i
    · simp [h]
    · simp [h]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i x₀ => f i (sk₁ i) x₀), skDist, Probability.PMF.pi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : ∃ j : Fin k, S m j = i
  · simp [f, p, h]
  · simp only [f, h, ↓reduceIte, ← Finset.sum_mul]
    rw [show ∑ x₀ : K, p i x₀ = 1 by simpa [tsum_fintype] using (p i).tsum_coe, one_mul]

/-! ### Pointwise Coupling via `OracleComp.latchHandler` -/

/-- One-round coupling comparing `o1` against `o2` via `OracleComp.latchHandler` and
`ProbOracleComp.identicalUntilBad_latchHandler`. -/
-- game-spelling: exempt[ennreal-in-signature] (private-imported PMF bridge)
public theorem prob_run_le_latch_add {Q R α : Type}
    (o₁ o₂ : Q → R) (bad : Q → Bool) (p : ProbOracleComp (fun _ : Q => R) α)
    (c₁ c₂ cHit : α → ℝ≥0∞)
    (hc₁ : ∀ v, c₁ v ≤ 1)
    (hagree : ∀ q, bad q = false → o₁ q = o₂ q)
    (hbase : ∀ v, c₁ v ≤ cHit v + c₂ v) :
    ∑' v, ProbComp.eval (p.run fun q => pure (o₁ q)) v * c₁ v ≤
      ((ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (o₂ q)) (fun q _ => bad q))
        p false).map Prod.snd) true +
        (∑' v, ProbComp.eval (p.run fun q => pure (o₂ q)) v * cHit v) +
        (∑' v, ProbComp.eval (p.run fun q => pure (o₂ q)) v * c₂ v) := by
  let h₁ := OracleComp.latchHandler (fun q => PMF.pure (o₁ q)) (fun q _ => bad q)
  let h₂ := OracleComp.latchHandler (fun q => PMF.pure (o₂ q)) (fun q _ => bad q)
  let μ₁ := ProbOracleComp.runWith h₁ p false
  let μ₂ := ProbOracleComp.runWith h₂ p false
  have hIUB : ProbOracleComp.IdenticalUntilBad h₁ h₂ (· = true) :=
    ProbOracleComp.identicalUntilBad_latchHandler _ _ _ fun q r hbf => by
      simp [hagree q hbf]
  have hfst (o : Q → R) :
      (ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (o q)) (fun q _ => bad q))
        p false).map Prod.fst = ProbComp.eval (p.run fun q => pure (o q)) := by
    rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.interpret_pure_eq_eval_run]
  have hbad_eq : μ₁.map Prod.snd true = μ₂.map Prod.snd true := by
    have h := hIUB.bad_eq p false
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply] at h
    rw [PMF.map_apply, PMF.map_apply]
    refine (tsum_congr fun ⟨_, b⟩ => match b with
      | false => by simp
      | true => by simp [μ₁]).trans (h.trans (tsum_congr fun ⟨_, b⟩ => match b with
      | false => by simp
      | true => by simp [μ₂]))
  have hsplit (μ : PMF (α × Bool)) (c : α → ℝ≥0∞) :
      ∑' v, μ.map Prod.fst v * c v =
        (∑' v, μ (v, false) * c v) + ∑' v, μ (v, true) * c v := by
    rw [Probability.PMF.tsum_map_mul, tsum_prod']
    simp_rw [tsum_bool]
    rw [tsum_add]
  have hμ₁_bad : ∑' v, μ₁ (v, true) * c₁ v ≤ μ₂.map Prod.snd true := by
    calc ∑' v, μ₁ (v, true) * c₁ v
        ≤ ∑' v, μ₁ (v, true) * 1 := tsum_le_tsum fun v => mul_le_mul_right (hc₁ v) _
      _ = μ₁.map Prod.snd true := by simp [PMF.map_apply, tsum_prod']
      _ = μ₂.map Prod.snd true := hbad_eq
  have hμ₁_good : ∑' v, μ₁ (v, false) * c₁ v ≤
      (∑' v, μ₂ (v, false) * cHit v) + ∑' v, μ₂ (v, false) * c₂ v := by
    calc ∑' v, μ₁ (v, false) * c₁ v
        = ∑' v, μ₂ (v, false) * c₁ v :=
          tsum_congr fun v => by rw [hIUB.run_apply p false v false Bool.false_ne_true]
      _ ≤ ∑' v, μ₂ (v, false) * (cHit v + c₂ v) :=
          tsum_le_tsum fun v => mul_le_mul_right (hbase v) _
      _ = _ := by simp_rw [mul_add, tsum_add]
  rw [← hfst o₁, hsplit μ₁ c₁, ← hfst o₂, hsplit μ₂ cHit, hsplit μ₂ c₂]
  calc (∑' v, μ₁ (v, false) * c₁ v) + ∑' v, μ₁ (v, true) * c₁ v
      ≤ ((∑' v, μ₂ (v, false) * cHit v) + ∑' v, μ₂ (v, false) * c₂ v) + μ₂.map Prod.snd true :=
        add_le_add hμ₁_good hμ₁_bad
    _ ≤ μ₂.map Prod.snd true +
          ((∑' v, μ₂ (v, false) * cHit v) + ∑' v, μ₂ (v, true) * cHit v) +
          ((∑' v, μ₂ (v, false) * c₂ v) + ∑' v, μ₂ (v, true) * c₂ v) := by
        rw [add_comm _ (μ₂.map Prod.snd true), add_assoc]
        exact add_le_add_right (add_le_add le_self_add le_self_add) _

/-! ### Unrevealed Secret-Key Hit and Guess Bound -/

/-- `ENNReal` single-coordinate marginal of `skDist` on any unrevealed index. -/
theorem skDist_marginal_ennreal [Fintype K] [Nonempty K] [DecidableEq K]
    (rev : Fin t → Option K) {i : Fin t} (hi : rev i = none) (x : K) :
    ∑ sk : Fin t → K, skDist rev sk * (if sk i = x then (1 : ℝ≥0∞) else 0) =
      1 / (Fintype.card K : ℝ≥0∞) := by
  have heq := congrArg ENNReal.ofReal (skDist_marginal_eq rev hi x)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos (α := K)),
    ENNReal.ofReal_natCast] at heq
  rw [one_div, ← heq]
  exact Finset.sum_congr rfl fun sk _ => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    by_cases hs : sk i = x
    · simp [hs]
    · simp [hs]

private theorem expect_unrevHit_single_le [DecidableEq Salt] [Fintype K] [Nonempty K]
    [DecidableEq K] (a : Salt) (rev : Fin t → Option K) (q : Salt × Fin t × K) :
    ∑ sk : Fin t → K, skDist rev sk * (if unrevHit a sk rev q = true then (1 : ℝ≥0∞) else 0) ≤
      1 / (Fintype.card K : ℝ≥0∞) := by
  rcases q with ⟨qa, qi, qx⟩
  by_cases hc : qa = a ∧ rev qi = none
  · rw [← skDist_marginal_ennreal rev hc.2 qx]
    exact (Finset.sum_congr rfl fun sk _ => by
      simp [unrevHit, hc.1, hc.2, @eq_comm K qx]).le
  · have h0 : ∀ sk : Fin t → K, unrevHit a sk rev (qa, qi, qx) ≠ true := fun sk h => by
      simp only [unrevHit, decide_eq_true_eq] at h
      rcases h with ⟨ha, _, hr⟩
      exact hc ⟨ha, hr⟩
    exact (Finset.sum_eq_zero fun sk _ => by rw [ite_eq_right (h0 sk), mul_zero]).trans_le zero_le

/-- Expected probability over `skDist rev` that an `n`-query-bounded program hits `unrevHit`
against `blindOracle a y H rev` is at most `n / |K|`. -/
theorem expect_latch_unrevHit_le
    [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    (a : Salt) (y : Fin t → R) (H : Salt × Fin t × K → R) (rev : Fin t → Option K)
    {α : Type} {p : ProbOracleComp (fun _ : Salt × Fin t × K => R) α} {n : ℕ}
    (hp : p.IsQueryBounded n) :
    ∑ sk : Fin t → K, skDist rev sk *
      ((ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (blindOracle a y H rev q))
          (fun q _ => unrevHit a sk rev q)) p false).map Prod.snd) true ≤
      (n : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
  let O : Salt × Fin t × K → ProbComp R := fun q => pure (blindOracle a y H rev q)
  let μ := ProbComp.eval (p.runLog O)
  have hany (sk : Fin t → K) (l : List ((Salt × Fin t × K) × R)) :
      (if l.any (fun e => unrevHit a sk rev e.1) = true then (1 : ℝ≥0∞) else 0) ≤
        (l.map fun e => if unrevHit a sk rev e.1 = true then (1 : ℝ≥0∞) else 0).sum := by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      by_cases hh : unrevHit a sk rev hd.1 = true
      · simp only [List.any_cons, hh, Bool.true_or, ↓reduceIte, List.map_cons, List.sum_cons]
        exact le_self_add
      · simp only [List.any_cons, Bool.eq_false_iff.mpr hh, Bool.false_or, List.map_cons,
          List.sum_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih
  have hlog (sk : Fin t → K) :
      ((ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (blindOracle a y H rev q))
          (fun q _ => unrevHit a sk rev q)) p false).map Prod.snd) true =
        ∑' z, μ z * if z.2.any (fun e => unrevHit a sk rev e.1) = true then (1 : ℝ≥0∞) else 0 := by
    have h := ProbOracleComp.runWith_latchHandler_eq_eval_runLog O
      (fun q _ => unrevHit a sk rev q) p
    simp only [O, ProbComp.eval_pure] at h
    rw [h, PMF.map_comp, PMF.map_apply]
    exact tsum_congr fun z => by
      by_cases hz : z.2.any (fun e => unrevHit a sk rev e.1) = true
      · simp [hz, μ, O]
      · simp [hz]
  have hlist (l : List ((Salt × Fin t × K) × R)) :
      ∑ sk : Fin t → K, skDist rev sk *
        (l.map fun e => if unrevHit a sk rev e.1 = true then (1 : ℝ≥0∞) else 0).sum ≤
        (l.length : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, List.length_cons]
      refine (add_le_add (expect_unrevHit_single_le a rev hd.1) ih).trans_eq ?_
      simp only [div_eq_mul_inv, ← add_mul, Nat.cast_add, Nat.cast_one, add_comm]
  simp_rw [hlog, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine (tsum_le_tsum (g := fun z => μ z * ((n : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞)))
    fun z => ?_).trans_eq (by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul])
  by_cases hz : z ∈ μ.support
  · rw [show (∑ sk : Fin t → K, skDist rev sk * (μ z *
        if z.2.any (fun e => unrevHit a sk rev e.1) = true then (1 : ℝ≥0∞) else 0)) =
        μ z * ∑ sk : Fin t → K, skDist rev sk *
          if z.2.any (fun e => unrevHit a sk rev e.1) = true then (1 : ℝ≥0∞) else 0 by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun sk _ => mul_left_comm _ _ _]
    refine mul_le_mul_right ((Finset.sum_le_sum fun sk _ =>
      mul_le_mul_right (hany sk z.2) _).trans ((hlist z.2).trans ?_)) _
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hp.length_runLog_le O z hz)) _
  · simp [(μ.apply_eq_zero_iff z).mpr hz]

/-- `ENNReal` forgery guess indicator for `hitKeyMass` on message `m` and signature `sig`. -/
-- game-spelling: exempt[ennreal-in-signature] (private-imported PMF bridge)
@[expose] public noncomputable def hitKeyForgeTerm [DecidableEq Msg] [DecidableEq K]
    (S : Msg → Fin k → Fin t) (log : List Msg) (sk : Fin t → K)
    (m : Msg) (sig : Fin k → K) : ℝ≥0∞ :=
  match firstUncovered S log m with
  | some j => if m ∉ log ∧ sig j = sk (S m j) then 1 else 0
  | none => 0

/-- Recursive `ENNReal` upper bound on hitting or guessing an unrevealed secret-key coordinate. -/
-- game-spelling: exempt[ennreal-in-signature] (private-imported PMF bridge)
@[expose] public noncomputable def hitKeyMass [DecidableEq Salt] [DecidableEq K] [DecidableEq Msg]
    (S : Msg → Fin k → Fin t) (a : Salt) (y : Fin t → R) (H : Salt × Fin t × K → R)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    ℕ → List Msg → (Fin t → Option K) → Option (State × (Fin k → K)) → (Fin t → K) → ℝ≥0∞
  | rem, log, rev, st, sk =>
    let o := blindOracle a y H rev
    ((ProbOracleComp.runWith
      (OracleComp.latchHandler (fun q => PMF.pure (o q)) (fun q _ => unrevHit a sk rev q))
      (B ⟨a, y, st⟩) false).map Prod.snd) true +
    ∑' resp, ProbComp.eval ((B ⟨a, y, st⟩).run fun q => pure (o q)) resp *
      match resp with
      | .forge m sig => hitKeyForgeTerm S log sk m sig
      | .sign m st' =>
        match rem with
        | 0 => 0
        | rem' + 1 =>
          hitKeyMass S a y H B rem' (m :: log) (revealRev S rev m sk)
            (some (st', horsSign S sk m)) sk

private theorem hitKeyMass_forge_le_one [DecidableEq K] [DecidableEq Msg]
    (S : Msg → Fin k → Fin t) (log : List Msg) (sk : Fin t → K) (m : Msg) (sig : Fin k → K) :
    hitKeyForgeTerm S log sk m sig ≤ 1 := by
  unfold hitKeyForgeTerm
  cases firstUncovered S log m with
  | none => simp
  | some j =>
    dsimp only
    by_cases h : m ∉ log ∧ sig j = sk (S m j)
    · simp [h]
    · simp [h]

private theorem hitKeyMass_le [DecidableEq Salt] [DecidableEq K] [DecidableEq Msg]
    (S : Msg → Fin k → Fin t) (a : Salt) (y : Fin t → R) (H : Salt × Fin t × K → R)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    ∀ rem log rev st sk, hitKeyMass S a y H B rem log rev st sk ≤ (rem + 2 : ℕ)
  | rem, log, rev, st, sk => by
    unfold hitKeyMass
    have hstep (resp : HorsQuery Msg k K State) :
        (match resp with
          | .forge m sig => hitKeyForgeTerm S log sk m sig
          | .sign m st' => match rem with
            | 0 => (0 : ℝ≥0∞)
            | rem' + 1 =>
              hitKeyMass S a y H B rem' (m :: log) (revealRev S rev m sk)
                (some (st', horsSign S sk m)) sk) ≤ ((rem + 1 : ℕ) : ℝ≥0∞) := by
      cases resp with
      | forge m sig =>
        exact (hitKeyMass_forge_le_one S log sk m sig).trans
          (by exact_mod_cast (by omega : 1 ≤ rem + 1))
      | sign m st' =>
        cases rem with
        | zero => simp
        | succ rem' =>
          exact hitKeyMass_le S a y H B rem' (m :: log) (revealRev S rev m sk)
            (some (st', horsSign S sk m)) sk
    have h2 : _ ≤ ((rem + 1 : ℕ) : ℝ≥0∞) :=
      (tsum_le_tsum (g := fun resp => ProbComp.eval ((B ⟨a, y, st⟩).run
          fun q => pure (blindOracle a y H rev q)) resp * ((rem + 1 : ℕ) : ℝ≥0∞))
        fun resp => mul_le_mul_right (hstep resp) _).trans_eq
        (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    exact (add_le_add (PMF.coe_le_one _ _) h2).trans_eq (by
      rw [← Nat.cast_one, ← Nat.cast_add, add_comm 1, add_assoc])

/-- `hitKeyMass` is always finite. -/
public theorem hitKeyMass_ne_top [DecidableEq Salt] [DecidableEq K] [DecidableEq Msg]
    (S : Msg → Fin k → Fin t) (a : Salt) (y : Fin t → R) (H : Salt × Fin t × K → R)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State))
    (rem : ℕ) (log : List Msg) (rev : Fin t → Option K)
    (st : Option (State × (Fin k → K))) (sk : Fin t → K) :
    hitKeyMass S a y H B rem log rev st sk ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (hitKeyMass_le S a y H B rem log rev st sk)

private theorem expect_forge_guess_le
    [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq Msg]
    {S : Msg → Fin k → Fin t} {log : List Msg} {rev : Fin t → Option K}
    (hcov : RevCovers S log rev) (m : Msg) (sig : Fin k → K) :
    ∑ sk : Fin t → K, skDist rev sk * hitKeyForgeTerm S log sk m sig ≤
      1 / (Fintype.card K : ℝ≥0∞) := by
  unfold hitKeyForgeTerm
  cases hj : firstUncovered S log m with
  | none => simp
  | some j =>
    by_cases hm : m ∉ log
    · rw [← skDist_marginal_ennreal rev (rev_eq_none_of_firstUncovered hcov hj) (sig j)]
      refine le_of_eq (Finset.sum_congr rfl fun sk _ => ?_)
      by_cases hs : sk (S m j) = sig j
      · simp [hm, hs]
      · simp [hm, hs, Ne.symm]
    · simp [hm]

private theorem expect_hitKeyMass_reveal_eq
    [Fintype K] [Nonempty K] [DecidableEq Salt] [DecidableEq K] [DecidableEq Msg]
    (S : Msg → Fin k → Fin t) (a : Salt) (y : Fin t → R) (H : Salt × Fin t × K → R)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State))
    (rem' : ℕ) (log : List Msg) (rev : Fin t → Option K) (m : Msg) (st' : State) :
    ∑ sk : Fin t → K, skDist rev sk *
      hitKeyMass S a y H B rem' (m :: log) (revealRev S rev m sk)
        (some (st', horsSign S sk m)) sk =
    ∑ sk₀ : Fin t → K, skDist rev sk₀ *
      ∑ sk₁ : Fin t → K, skDist (revealRev S rev m sk₀) sk₁ *
        hitKeyMass S a y H B rem' (m :: log) (revealRev S rev m sk₀)
          (some (st', horsSign S sk₀ m)) sk₁ := by
  conv_lhs => rw [← skDist_bind_reveal S rev m]
  simp_rw [PMF.bind_apply, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sk₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun sk₁ _ => ?_
  rw [mul_assoc]
  by_cases hs : sk₁ ∈ (skDist (revealRev S rev m sk₀)).support
  · have hag := mem_support_skDist_agrees hs
    have hsig : horsSign S sk₁ m = horsSign S sk₀ m := funext fun j =>
      hag (S m j) (sk₀ (S m j))
        (by simp [revealRev, show ∃ j', S m j' = S m j from ⟨j, rfl⟩])
    have hrev : revealRev S rev m sk₁ = revealRev S rev m sk₀ := funext fun i => by
      unfold revealRev
      split_ifs with h
      · obtain ⟨j, rfl⟩ := h
        exact congrArg some (congrFun hsig j)
      · rfl
    rw [hrev, hsig]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hs]

private theorem expect_tsum_le_of_pointwise {α : Type} [Fintype K] [Nonempty K]
    (rev : Fin t → Option K) (μ : PMF α) (f : (Fin t → K) → α → ℝ≥0∞) (b : ℝ≥0∞)
    (hf : ∀ v, ∑ sk : Fin t → K, skDist rev sk * f sk v ≤ b) :
    ∑ sk : Fin t → K, skDist rev sk * ∑' v, μ v * f sk v ≤ b := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine (tsum_le_tsum (g := fun v => μ v * b) fun v => ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  rw [show (∑ sk, skDist rev sk * (μ v * f sk v)) =
      μ v * ∑ sk, skDist rev sk * f sk v by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun sk _ => mul_left_comm _ _ _]
  exact mul_le_mul_right (hf v) _

/-- Expectation of `hitKeyMass` over `skDist rev` is at most `((rem + 1) * T + 1) / |K|`. -/
-- game-spelling: exempt[ennreal-in-signature] (private-imported PMF bridge)
public theorem expect_hitKeyMass_le [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq Msg] {T : ℕ} (S : Msg → Fin k → Fin t) (a : Salt) (y : Fin t → R)
    (H : Salt × Fin t × K → R) {B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ rem log rev st, RevCovers S log rev →
      ∑ sk : Fin t → K, skDist rev sk * hitKeyMass S a y H B rem log rev st sk ≤
        (((rem + 1) * T + 1 : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
  intro rem
  induction rem with
  | zero =>
    intro log rev st hcov
    unfold hitKeyMass
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 := expect_latch_unrevHit_le a y H rev (hB ⟨a, y, st⟩)
    have h2 := expect_tsum_le_of_pointwise rev
      (ProbComp.eval ((B ⟨a, y, st⟩).run fun q => pure (blindOracle a y H rev q)))
      (fun sk resp => match resp with
        | .forge m sig => hitKeyForgeTerm S log sk m sig
        | .sign _ _ => 0)
      (1 / (Fintype.card K : ℝ≥0∞)) fun resp => by
        cases resp with
        | forge m sig => exact expect_forge_guess_le hcov m sig
        | sign _ _ => simp
    exact (add_le_add h1 h2).trans_eq (by
      simp only [zero_add, one_mul, div_eq_mul_inv, Nat.cast_add, Nat.cast_one, add_mul])
  | succ rem' ih =>
    intro log rev st hcov
    unfold hitKeyMass
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 := expect_latch_unrevHit_le a y H rev (hB ⟨a, y, st⟩)
    have h2 := expect_tsum_le_of_pointwise rev
      (ProbComp.eval ((B ⟨a, y, st⟩).run fun q => pure (blindOracle a y H rev q)))
      (fun sk resp => match resp with
        | .forge m sig => hitKeyForgeTerm S log sk m sig
        | .sign m st' =>
          hitKeyMass S a y H B rem' (m :: log) (revealRev S rev m sk)
            (some (st', horsSign S sk m)) sk)
      ((((rem' + 1) * T + 1 : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞)) fun resp => by
        cases resp with
        | forge m sig =>
          exact (expect_forge_guess_le hcov m sig).trans
            (ENNReal.div_le_div_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) _)
        | sign m st' =>
          dsimp only
          rw [expect_hitKeyMass_reveal_eq]
          refine (Finset.sum_le_sum fun sk₀ _ => mul_le_mul_right
            (ih (m :: log) (revealRev S rev m sk₀) (some (st', horsSign S sk₀ m))
              (revCovers_reveal hcov m sk₀)) _).trans_eq ?_
          rw [← Finset.sum_mul, show ∑ sk₀, skDist rev sk₀ = 1 by
            simpa [tsum_fintype] using (skDist rev).tsum_coe, one_mul]
    exact (add_le_add h1 h2).trans_eq (by
      simp only [div_eq_mul_inv, ← add_mul]
      congr 1
      exact_mod_cast (by ring : T + ((rem' + 1) * T + 1) = (rem' + 1 + 1) * T + 1))

end Planting

end Cslib.Crypto.AIROM.SaltedHORS
