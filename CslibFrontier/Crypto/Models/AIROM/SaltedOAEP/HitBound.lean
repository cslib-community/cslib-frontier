/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.Uniform

/-!
# `G`-Query Hitting Partition and OWF Extraction Helper for Salted Two-Round OAEP

Internal helper module used by `CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.BFROM` (not
re-exported by the `SaltedOAEP` umbrella). It provides:

* `Cslib.Crypto.AIROM.saltedOAEPHitGPred`, `Cslib.Crypto.AIROM.saltedOAEPHitHPred`: Boolean log
  predicates checking whether a query log contains the challenge `G`-query `(a, Sum.inl (pk, r))`
  or `H`-query `(a, Sum.inr (pk, s))`.
* `Cslib.Crypto.AIROM.saltedOAEPBadFixedMassEmb_le`: generic bad-fixed mass bound
  `P / (|Salt| * |X|)` for any injective `(a, x) |-> emb a pk x` embedding into `O.fixed`.
* `Cslib.Crypto.AIROM.saltedOAEPHitG_not_hitH_le`: information-theoretic randomness-hiding bound
  `Pr[HitG ∧ ¬ HitH] <= P / (|Salt| * 2 ^ (mLen + k1)) + (2 * T) / 2 ^ k0`.
* `Cslib.Crypto.AIROM.saltedOAEPHitG_and_hitH_le_owfInvert`: full-domain preimage extraction
  soundness `Pr[HitG ∧ HitH] <= Pr[OWFInvert]`.
* `Cslib.Crypto.AIROM.saltedOAEPHitG_total_le`: combined partition bound for `HitG`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Shared Helpers for `HitG` Partition and Fixed-Coordinate Mass -/

section Helpers

variable {Salt PK State Req : Type} {k0 mLen k1 : ℕ}

/-- Boolean log predicate testing whether `log` contains the challenge `G`-query
`(a, Sum.inl (pk, r))`. -/
@[expose] public def saltedOAEPHitGPred [DecidableEq Salt] [DecidableEq PK] (a : Salt) (pk : PK)
    (r : BitString k0)
    (log : List (SaltedOAEPDomain Salt PK k0 mLen k1 × SaltedOAEPOut k0 mLen k1)) : Bool :=
  log.any fun p => decide (p.1 = (a, Sum.inl (pk, r)))

/-- Boolean log predicate testing whether `log` contains the challenge `H`-query
`(a, Sum.inr (pk, s))`. -/
@[expose] public def saltedOAEPHitHPred [DecidableEq Salt] [DecidableEq PK] (a : Salt) (pk : PK)
    (s : BitString (mLen + k1))
    (log : List (SaltedOAEPDomain Salt PK k0 mLen k1 × SaltedOAEPOut k0 mLen k1)) : Bool :=
  log.any fun p => decide (p.1 = (a, Sum.inr (pk, s)))

private theorem run_simulateState_oaepLog {Q M α : Type}
    (p : ProbOracleComp (fun _ : Q => M) α) (Φ : Q → M) :
    ((simulateState saltedOAEPLogHandler p).run []).run (fun x => pure (Φ x)) =
      p.runLog fun x => pure (Φ x) := by
  rw [run_simulateState, runLog]
  rfl

private theorem bind_comm_triple_hit {α β γ δ ε : Type}
    (μ : PMF α) (ν₁ : PMF β) (ν₂ : PMF γ) (ν₃ : PMF δ) (k : α → β → γ → δ → PMF ε) :
    (μ.bind fun h => ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => k h a b c) =
      ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => μ.bind fun h => k h a b c := by
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind ν₁) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind ν₂) (funext fun _ => PMF.bind_comm ..)

private theorem bad_fixed_mass_emb_ennreal_le {D Out X : Type} [Fintype Salt] [Nonempty Salt]
    [Fintype X] [Nonempty X] [DecidableEq D] {P : ℕ} (O : BitFixingOracle D Out P)
    (pkGen : ProbComp PK) (emb : Salt → PK → X → D)
    (hinj : ∀ pk, Function.Injective fun p : Salt × X => emb p.1 pk p.2) :
    ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype X).bind fun x => PMF.pure (decide (emb a pk x ∈ O.fixed))) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)) := by
  classical
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun pk _ => ?_
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum]
  have hcard : ∑ a : Salt, ∑ x : X, PMF.pure (decide (emb a pk x ∈ O.fixed)) true ≤ (P : ℝ≥0∞) := by
    rw [← Fintype.sum_prod_type']
    let s : Finset (Salt × X) := Finset.univ.filter fun p => emb p.1 pk p.2 ∈ O.fixed
    have heq : ∑ p : Salt × X, PMF.pure (decide (emb p.1 pk p.2 ∈ O.fixed)) true =
        (s.card : ℝ≥0∞) := by
      simp only [s, PMF.pure_apply, Bool.true_eq, decide_eq_true_eq, Finset.sum_boole]
    rw [heq]
    have hsub : s.image (fun p => emb p.1 pk p.2) ⊆ O.fixed := fun d hd => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp hp).2
    exact Nat.cast_le.mpr <| by
      rw [← Finset.card_image_of_injective s (hinj pk)]
      exact (Finset.card_le_card hsub).trans O.card_le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard zero_le) zero_le).trans_eq ?_
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

/-- Bad-fixed coordinate mass bound `P / (|Salt| * |X|)` for any injective embedding
`(a, x) |-> emb a pk x` into `O.fixed`. -/
public theorem saltedOAEPBadFixedMassEmb_le {D Out X : Type} [Fintype Salt] [Nonempty Salt]
    [Fintype X] [Nonempty X] [DecidableEq D] {P : ℕ} (O : BitFixingOracle D Out P)
    (pkGen : ProbComp PK) (emb : Salt → PK → X → D)
    (hinj : ∀ pk, Function.Injective fun p : Salt × X => emb p.1 pk p.2) :
    (Game.succProbability ((PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype X).bind fun x =>
        PMF.pure (decide (emb a pk x ∈ O.fixed))) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) := by
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hX0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * Fintype.card X) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (mul_ne_zero hS0 hX0)
  have hr := ENNReal.toReal_mono htop (bad_fixed_mass_emb_ennreal_le O pkGen emb hinj)
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at hr
  simpa only [Game.coe_succProbability] using hr

private theorem prob_runLog_hitG_not_hitH_update_eq [DecidableEq Salt] [DecidableEq PK]
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) (a : Salt) (pk : PK)
    (r : BitString k0) (s : BitString (mLen + k1)) (y : BitString k0 × BitString (mLen + k1))
    (Φ₁ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (hVal : SaltedOAEPOut k0 mLen k1) :
    ((ProbComp.eval ((saltedOAEPBlindBody B a pk y).runLog
        fun x => pure (Function.update Φ₁ (a, Sum.inr (pk, s)) hVal x))).bind fun z =>
      PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)) true =
    ((ProbComp.eval ((saltedOAEPBlindBody B a pk y).runLog fun x => pure (Φ₁ x))).bind fun z =>
      PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun z => ?_
  by_cases hH : saltedOAEPHitHPred a pk s z.2 = true
  · simp [hH]
  · have hH' : ∀ p ∈ z.2, p.1 ≠ (a, Sum.inr (pk, s)) := fun p hp heq =>
      hH (List.any_eq_true.mpr ⟨p, hp, decide_eq_true heq⟩)
    rw [ProbOracleComp.eval_runLog_apply_eq_of_agree (O' := fun x => pure (Φ₁ x))
      (bad := fun q => q = (a, Sum.inr (pk, s)))
      (fun q hne => by simp [Function.update_of_ne hne]) _ hH']

private theorem hitG_unfixed_H_le [DecidableEq Salt] [DecidableEq PK] {T : ℕ}
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (pk : PK) (s : BitString (mLen + k1))
    (Φ₁ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) :
    ((PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun hVal =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + hVal.hOut, s))).runLog
          fun x => pure (Function.update Φ₁ (a, Sum.inr (pk, s)) hVal x))).bind fun z =>
            PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)) true ≤
      ((2 * T : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ k0) := by
  let runAt (t : BitString k0) :=
    ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (t, s))).runLog fun x => pure (Φ₁ x))
  refine (Probability.PMF.bind_apply_mono_on_support _ true
    (g := fun hVal => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
      (runAt (r + hVal.hOut)).bind fun z => PMF.pure (saltedOAEPHitGPred a pk r z.2))
    fun hVal _ => Probability.PMF.bind_apply_mono_on_support _ true fun r _ => by
      rw [prob_runLog_hitG_not_hitH_update_eq]
      exact Probability.PMF.bind_apply_mono_on_support _ true fun z _ => by
        cases saltedOAEPHitGPred a pk r z.2 <;> cases saltedOAEPHitHPred a pk s z.2 <;> simp).trans
    ?_
  have hshift (hVal : SaltedOAEPOut k0 mLen k1) :
      (PMF.uniformOfFintype (BitString k0)).bind (fun r =>
        (runAt (r + hVal.hOut)).bind fun z => PMF.pure (saltedOAEPHitGPred a pk r z.2)) =
      (PMF.uniformOfFintype (BitString k0)).bind fun t =>
        (runAt t).bind fun z => PMF.pure (saltedOAEPHitGPred a pk (t + hVal.hOut) z.2) := by
    simpa only [BitString.add_cancel_right] using
      (Probability.PMF.uniformOfFintype_bind_add_right hVal.hOut fun t =>
        (runAt t).bind fun z => PMF.pure (saltedOAEPHitGPred a pk (t + hVal.hOut) z.2))
  simp_rw [hshift]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun t _ => ?_
  have hmarg : (PMF.uniformOfFintype (BitString k0)).bind (fun r' =>
      (runAt t).map fun z => saltedOAEPHitGPred a pk r' z.2) =
      (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun hVal =>
        (runAt t).bind fun z => PMF.pure (saltedOAEPHitGPred a pk (t + hVal.hOut) z.2) := by
    rw [← Probability.PMF.uniformOfFintype_bind_add_left t
        (fun r' => (runAt t).map fun z => saltedOAEPHitGPred a pk r' z.2),
      ← uniformOfFintype_map_saltedOAEPOut_hOut k0 mLen k1, PMF.bind_map]
    rfl
  rw [← hmarg]
  refine (Probability.PMF.bind_uniformOfFintype_map_true_le _ _
    (((2 * T : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card (BitString k0))) fun z hz => ?_).trans_eq
    (by simp [div_eq_mul_inv])
  refine (MeasureTheory.measure_mono fun r' hr' => by
    obtain ⟨out, hout⟩ : ∃ out, ((a, Sum.inl (pk, r')), out) ∈ z.2 := by
      simpa [saltedOAEPHitGPred] using hr'
    exact List.mem_filterMap.mpr ⟨((a, Sum.inl (pk, r')), out), hout, by simp⟩).trans
    ((Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le
      (z.2.filterMap fun
        | ((a', Sum.inl (pk', r')), _) => if a' = a ∧ pk' = pk then some r' else none
        | _ => none)).trans
      (mul_le_mul_left (Nat.cast_le.mpr ((List.length_filterMap_le ..).trans
        ((isQueryBounded_saltedOAEPBlindBody hB a pk (f pk (t, s))).length_runLog_le _ z hz))) _))

/-- Information-theoretic randomness-hiding bound on `HitG ∧ ¬ HitH`:
`Pr[HitG ∧ ¬ HitH] <= P / (|Salt| * 2 ^ (mLen + k1)) + (2 * T) / 2 ^ k0`. -/
public theorem saltedOAEPHitG_not_hitH_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability ((PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
            fun x => pure (Φ x))).bind fun z =>
              PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) := by
  let step (a : Salt) (pk : PK) (r : BitString k0)
      (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
      (s : BitString (mLen + k1)) :=
    (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
      fun x => pure (Φ x))).bind fun z =>
        PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)
  have hreord (a : Salt) (pk : PK) :
      ((PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s => step a pk r Φ s) =
      (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString k0)).bind fun r => step a pk r Φ s := by
    rw [PMF.bind_comm]
    refine (congrArg (PMF.bind O.toPMF) (funext fun _ => PMF.bind_comm ..)).trans (PMF.bind_comm ..)
  have hpt (a : Salt) (pk : PK) (s : BitString (mLen + k1)) :
      (O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        step a pk r Φ s) true ≤
      PMF.pure (decide ((a, Sum.inr (pk, s)) ∈ O.fixed)) true +
        ((2 * T : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ k0) := by
    by_cases hf : (a, Sum.inr (pk, s)) ∈ O.fixed
    · simp only [hf, decide_true, PMF.pure_apply_self]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp only [hf, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      conv_lhs => rw [← O.toPMF_bind_update_uniform hf]
      simp only [step, PMF.bind_bind, PMF.bind_map, Function.comp_def, saltedOAEPH,
        Function.update_self]
      exact Probability.PMF.bind_apply_le_on_support O.toPMF fun Φ₁ _ =>
        hitG_unfixed_H_le f hB a pk s Φ₁
  have henn : ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s => step a pk r Φ s) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ k0) := by
    simp_rw [hreord]
    refine (Probability.PMF.bind_apply_le_add_const_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun pk _ =>
        Probability.PMF.bind_apply_le_add_const_on_support _ true fun s _ => hpt a pk s).trans
      (add_le_add ?_ le_rfl)
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      bad_fixed_mass_emb_ennreal_le O pkGen (fun a pk s => (a, Sum.inr (pk, s)))
        fun pk ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h => by
          cases h
          rfl
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd1 : (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (mLen + k1)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (mul_ne_zero hS0 (by positivity))
  have hd2 : ((2 * T : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ k0) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd1, hd2⟩) henn
  rw [ENNReal.toReal_add hd1 hd2, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hr
  simpa only [step, Game.coe_succProbability] using hr

private theorem pure_hitG_and_hitH_le_extract [DecidableEq Salt] [DecidableEq PK]
    (fwd : BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (a : Salt) (pk : PK) (t : BitString k0) (s : BitString (mLen + k1))
    (log : List (SaltedOAEPDomain Salt PK k0 mLen k1 × SaltedOAEPOut k0 mLen k1))
    (hlog : ∀ e ∈ log, e.2 = Φ e.1) :
    PMF.pure (saltedOAEPHitGPred a pk (t + saltedOAEPH Φ a pk s) log &&
        saltedOAEPHitHPred a pk s log) true ≤
      PMF.pure (match extractOAEPPreimage fwd a pk (fwd (t, s)) log with
        | some x' => decide (fwd x' = fwd (t, s))
        | none => false) true := by
  by_cases hboth :
      (saltedOAEPHitGPred a pk (t + saltedOAEPH Φ a pk s) log &&
        saltedOAEPHitHPred a pk s log) = true
  · obtain ⟨hG, hH⟩ := Bool.and_eq_true_iff.mp hboth
    obtain ⟨e₁, he₁, hq₁⟩ := List.any_eq_true.mp hG
    obtain ⟨e₂, he₂, hq₂⟩ := List.any_eq_true.mp hH
    have heq₁ : e₁.1 = (a, Sum.inl (pk, t + saltedOAEPH Φ a pk s)) := of_decide_eq_true hq₁
    have heq₂ : e₂.1 = (a, Sum.inr (pk, s)) := of_decide_eq_true hq₂
    have hout₂ : e₂.2 = Φ (a, Sum.inr (pk, s)) := heq₂ ▸ hlog e₂ he₂
    cases hex : extractOAEPPreimage fwd a pk (fwd (t, s)) log with
    | some x' =>
      obtain ⟨_, ⟨⟨a₁, q₁⟩, _⟩, _, _, houter, _⟩ := List.findSome?_eq_some_iff.mp hex
      rcases q₁ with ⟨pk₁, r'⟩ | _
      · dsimp only at houter
        split_ifs at houter with hc₁
        obtain ⟨_, ⟨⟨a₂, q₂⟩, outH⟩, _, _, hinner, _⟩ := List.findSome?_eq_some_iff.mp houter
        rcases q₂ with _ | ⟨pk₂, s'⟩
        · simp at hinner
        · dsimp only at hinner
          split_ifs at hinner with hc₂
          cases hinner
          simp [hG, hH, hc₂.2.2]
      · simp at houter
    | none =>
      exfalso
      have hnone₁ := List.findSome?_eq_none_iff.mp hex e₁ he₁
      rcases e₁ with ⟨q₁, out₁⟩
      dsimp only at heq₁
      subst heq₁
      simp only [and_self, ↓reduceIte] at hnone₁
      have hnone₂ := List.findSome?_eq_none_iff.mp hnone₁ e₂ he₂
      rcases e₂ with ⟨q₂, out₂⟩
      dsimp only at heq₂ hout₂
      subst heq₂
      have hval : (t + saltedOAEPH Φ a pk s) + out₂.hOut = t := by
        rw [hout₂, saltedOAEPH, BitString.add_cancel_right]
      simp [hval] at hnone₂
  · simp [Bool.eq_false_iff.mpr hboth]

/-- Full-domain preimage extraction soundness on `HitG ∧ HitH`:
`Pr[HitG ∧ HitH] <= Pr[OWFInvert]`. -/
public theorem saltedOAEPHitG_and_hitH_le_owfInvert
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    (Game.succProbability ((PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
            fun x => pure (Φ x))).bind fun z =>
              PMF.pure (saltedOAEPHitGPred a pk r z.2 && saltedOAEPHitHPred a pk s z.2)) : ℝ) ≤
      (Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
        (saltedOAEPInverter (fun pk => f pk) B)) : ℝ) := by
  have henn : ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
            fun x => pure (Φ x))).bind fun z =>
              PMF.pure (saltedOAEPHitGPred a pk r z.2 && saltedOAEPHitHPred a pk s z.2)) true ≤
      bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
        (saltedOAEPInverter (fun pk => f pk) B) true := by
    rw [← bind_comm_triple_hit O.toPMF]
    simp only [bfromGame, evalAgainstOracle, saltedOAEPOwfInvertExperiment, saltedOAEPInverter,
      run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      run_simulateState_oaepLog, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_mono_on_support O.toPMF true fun Φ _ => ?_
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun pk _ => ?_
    have hshift (a : Salt) :
        ((PMF.uniformOfFintype (BitString k0)).bind fun r =>
          (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
            (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
              fun x => pure (Φ x))).bind fun z =>
                PMF.pure (saltedOAEPHitGPred a pk r z.2 && saltedOAEPHitHPred a pk s z.2)) =
        (PMF.uniformOfFintype (BitString k0 × BitString (mLen + k1))).bind fun x =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk x)).runLog fun q => pure (Φ q))).bind
            fun z => PMF.pure (saltedOAEPHitGPred a pk (x.1 + saltedOAEPH Φ a pk x.2) z.2 &&
              saltedOAEPHitHPred a pk x.2 z.2) := by
      rw [PMF.bind_comm]
      have h1 (s : BitString (mLen + k1)) :=
        Probability.PMF.uniformOfFintype_bind_add_right (saltedOAEPH Φ a pk s) fun t =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (t, s))).runLog fun q => pure (Φ q)))
            |>.bind fun z => PMF.pure (saltedOAEPHitGPred a pk (t + saltedOAEPH Φ a pk s) z.2 &&
              saltedOAEPHitHPred a pk s z.2)
      simp_rw [BitString.add_cancel_right] at h1
      simp_rw [h1]
      rw [PMF.bind_comm, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
      simp_rw [PMF.bind_map]
      rfl
    simp_rw [hshift]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun x _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun z hz => ?_
    have hlog : ∀ e ∈ z.2, e.2 = Φ e.1 :=
      ProbOracleComp.forall_mem_runLog (P := fun e => e.2 = Φ e.1)
        (fun q r hr => by simpa [ProbComp.eval_pure] using hr) _ hz
    have hstep := pure_hitG_and_hitH_le_extract (fun p => f pk p) Φ a pk x.1 x.2 z.2 hlog
    cases hex : extractOAEPPreimage (fun p => f pk p) a pk (f pk x) z.2 <;>
      simpa [hex, run_pure, ProbComp.eval_pure] using hstep
  simpa only [Game.coe_succProbability] using ENNReal.toReal_mono (PMF.apply_ne_top _ _) henn

/-- Partition bound for `HitG` in the intermediate blind OAEP experiment:
`Pr[HitG] <= P / (|Salt| * 2 ^ (mLen + k1)) + (2 * T) / 2 ^ k0 + Pr[OWFInvert]`. -/
public theorem saltedOAEPHitG_total_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability ((PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
            fun x => pure (Φ x))).map (fun z => saltedOAEPHitGPred a pk r z.2)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
          (saltedOAEPInverter (fun pk => f pk) B)) : ℝ) := by
  let gNotH : Game := (PMF.uniformOfFintype Salt).bind fun a =>
    (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
      O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
        (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
          fun x => pure (Φ x))).bind fun z =>
            PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)
  let gAndH : Game := (PMF.uniformOfFintype Salt).bind fun a =>
    (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
      O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
        (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
          fun x => pure (Φ x))).bind fun z =>
            PMF.pure (saltedOAEPHitGPred a pk r z.2 && saltedOAEPHitHPred a pk s z.2)
  have hpart : ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
            fun x => pure (Φ x))).map fun z => saltedOAEPHitGPred a pk r z.2) true ≤
      gNotH true + gAndH true :=
    Probability.PMF.bind_apply_le_add_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun pk _ =>
        Probability.PMF.bind_apply_le_add_on_support _ true fun r _ =>
          Probability.PMF.bind_apply_le_add_on_support _ true fun Φ _ =>
            Probability.PMF.bind_apply_le_add_on_support _ true fun s _ =>
              Probability.PMF.bind_apply_le_add_on_support _ true fun z _ => by
                cases hG : saltedOAEPHitGPred a pk r z.2 <;>
                  cases hH : saltedOAEPHitHPred a pk s z.2 <;> simp [hG]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hpart
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hreal
  simpa only [Game.coe_succProbability] using hreal.trans
    (add_le_add (saltedOAEPHitG_not_hitH_le O pkGen f hB)
      (saltedOAEPHitG_and_hitH_le_owfInvert O pkGen f B))

end Helpers

end Cslib.Crypto.AIROM
