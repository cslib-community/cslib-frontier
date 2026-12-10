/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.Model
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.OracleLog

import Mathlib.Tactic.NormNum

/-!
# Tests and Non-Vacuity Witnesses for Random-Oracle Key Exchange Core

Concrete and boundary checks for `OracleLog` and `Model`:

* `HasIntersection` and `roAgreesCache_prob_toReal` on concrete `Fin 2 → Bool` caches/logs.
* Concrete `0`-round protocol checking `toKeyExchange.Correct`, `agreementProb = 1`, and
  `eve_key_recovery_ge` with the empty-cache eavesdropper.
* Concrete `1`-round protocol checking `totalBudget = 2`, `toKeyExchange.Correct`,
  `agreementProb = 1`, and `eve_key_recovery_ge` with a non-empty adaptive cache
  `eveCache H T` covering `{T 0}`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.KeyExchangeRandomOracle

open Cslib Cslib.Probability Cslib.Crypto.KeyExchange.RandomOracle Finset

/-! ### OracleLog Concrete Checks -/

/-- `HasIntersection` separates covered vs. uncovered intersection queries on `Fin 2`. -/
theorem hasIntersection_concrete :
    HasIntersection ({(0 : Fin 2)} : Finset (Fin 2)) {0} ∅ ∧
      ¬ HasIntersection ({(0 : Fin 2)} : Finset (Fin 2)) {0} {0} := by
  constructor
  · exact ⟨0, by simp, by simp, by simp⟩
  · rw [not_hasIntersection_iff_inter_subset]
    simp

/-- Cache agreement probability for a singleton cache on `Fin 2 → Bool` equals `1 / 2`. -/
theorem roAgreesCache_singleton_prob :
    ((PMF.uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
      {H | roAgreesCache H (fun x : Fin 2 => if x = 0 then some true else none)}).toReal =
    1 / 2 := by
  rw [roAgreesCache_prob_toReal]
  have hdom : roCacheDom (fun x : Fin 2 => if x = 0 then some true else none) = {0} := by
    ext x
    fin_cases x <;> simp [roCacheDom]
  rw [hdom, Finset.card_singleton, Fintype.card_bool]
  norm_num

/-! ### Concrete `0`-Round and `1`-Round `ROMKeyAgreement` Protocols -/

/-- Trivial `0`-round protocol outputting constant shared key `true : Bool`. -/
abbrev trivialROKA : ROMKeyAgreement (Fin 2) Bool Bool Bool where
  rounds := 0
  speaker r := r.elim0
  StateA := Bool
  StateB := Bool
  initA := true
  initB := true
  aliceStep r := r.elim0
  bobStep r := r.elim0
  aliceKey _ _ := true
  bobKey _ _ := true
  stepBound r := r.elim0
  aliceStep_bounded r := r.elim0
  bobStep_bounded r := r.elim0

/-- `trivialROKA` satisfies `KeyExchange.Correct`, `agreementProb = 1`, and full `1`-recovery by
the empty-cache eavesdropper via `eve_key_recovery_ge`. -/
theorem trivialROKA_properties :
    trivialROKA.totalBudget = 0 ∧
      trivialROKA.toKeyExchange.Correct ∧
      trivialROKA.agreementProb = 1 ∧
      let μ := trivialROKA.fullPrefixLaw trivialROKA.rounds le_rfl
      (∑ x, let (H, T, vA, vB) := x
        (μ (H, T, vA, vB)).toReal *
          trivialROKA.alicePosteriorKeyProb (fun _ => none) T
            (trivialROKA.bobKey vB.lastState (List.ofFn T))) ≥ 1 := by
  have hcorr : trivialROKA.toKeyExchange.Correct := by
    intro _ out hout
    simp only [ROMKeyAgreement.toKeyExchange, ROMKeyAgreement.jointFullLaw,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, rfl⟩
    rfl
  have hagree : trivialROKA.agreementProb = 1 :=
    (ROMKeyAgreement.toKeyExchange_correct_iff trivialROKA).mp hcorr
  refine ⟨by decide, hcorr, hagree, ?_⟩
  classical
  intro μ
  have hrec := ROMKeyAgreement.eve_key_recovery_ge trivialROKA (fun _ _ _ => none)
    (fun _ E => E = fun _ => none)
    (fun _ _ E => ⟨by rintro h; exact ⟨h.symm, fun _ _ hx => by rw [← h] at hx; cases hx⟩,
      fun ⟨h, _⟩ => h.symm⟩)
  dsimp only at hrec
  have hzero1 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        (if HasIntersection vA.queries vB.queries
          (roCacheDom (Query := Fin 2) (Digest := Bool) fun _ => none) then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    have hq : vA.queries = ∅ := by
      simp [ROMKeyAgreement.PartyRun.queries, ROMKeyAgreement.PartyRun.allLog, roLogQueries]
    have hni : ¬ HasIntersection vA.queries vB.queries
        (roCacheDom (Query := Fin 2) (Digest := Bool) fun _ => none) := by
      simp [HasIntersection, hq]
    simp [hni]
  have hzero2 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        trivialROKA.indepIntersectionCondProb (fun _ => none) T vB) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    have hi : trivialROKA.indepIntersectionCondProb (fun _ => none) T vB = 0 := by
      unfold ROMKeyAgreement.indepIntersectionCondProb
      dsimp only
      split_ifs
      · rfl
      · rw [Finset.sum_eq_zero fun vA' _ => ?_, zero_div]
        have hq : vA'.queries = ∅ := by
          simp [ROMKeyAgreement.PartyRun.queries, ROMKeyAgreement.PartyRun.allLog, roLogQueries]
        simp [HasIntersection, hq]
    simp [hi]
  rw [hagree, hzero1, hzero2] at hrec
  simpa using hrec

/-- Alice's turn-0 step for the concrete 1-round protocol: sample `x : Fin 4`, query `H(x)`. -/
def oneRoundAliceStep : ProbOracleComp (ROSpec (Fin 4) (Fin 2)) (Fin 4 × Fin 2) :=
  ProbOracleComp.sample (OracleComp.query 3) >>= fun x =>
    ProbOracleComp.query x >>= fun d => pure (x, d)

/-- Bob's turn-1 step for the concrete 1-round protocol: query `H(pref.headD 0)`. -/
def oneRoundBobStep (pref : List (Fin 4)) :
    ProbOracleComp (ROSpec (Fin 4) (Fin 2)) (Fin 4 × Fin 2) :=
  ProbOracleComp.query (pref.headD 0) >>= fun d => pure (0, d)

/-- Concrete 1-round (2-turn) ROM key-agreement protocol over `Fin 4 → Fin 2`
(`stepBound _ = 1`). -/
abbrev concreteOneRoundROKA : ROMKeyAgreement (Fin 4) (Fin 2) (Fin 4) (Fin 2) where
  rounds := 2
  speaker r := r.val == 1
  StateA := Fin 2
  StateB := Fin 2
  initA := 0
  initB := 0
  aliceStep _ _ _ := oneRoundAliceStep
  bobStep _ _ pref := oneRoundBobStep pref
  aliceKey s _ := s
  bobKey s _ := s
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ := by
    have h0 : (ProbOracleComp.sample (spec := ROSpec (Fin 4) (Fin 2))
        (OracleComp.query 3)).IsQueryBounded 0 :=
      ProbOracleComp.IsQueryBounded.sample (OracleComp.query 3)
    have h1 : ∀ x : Fin 4, (ProbOracleComp.query (spec := ROSpec (Fin 4) (Fin 2)) x >>=
        fun d => pure (x, d)).IsQueryBounded 1 := fun x => by
      simpa using (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) (Fin 2)) x).bind
        fun d => OracleComp.IsCostBounded.pure (x, d) 0
    simpa [oneRoundAliceStep] using h0.bind h1
  bobStep_bounded _ _ pref _ := by
    simpa [oneRoundBobStep] using
      (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) (Fin 2)) (pref.headD 0)).bind
        fun d => OracleComp.IsCostBounded.pure ((0 : Fin 4), d) 0

private theorem oneRoundAliceStep_support (H : Fin 4 → Fin 2)
    {m : Fin 4} {s : Fin 2} {tr : List (Fin 4 × Fin 2)}
    (hmem : ((m, s), tr) ∈
      (ProbComp.eval (oneRoundAliceStep.runLog fun q => pure (H q))).support) :
    s = H m := by
  unfold oneRoundAliceStep at hmem
  rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨x, tr1⟩, _, h2⟩
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at h2
  simp only [ProbComp.eval_pure, map_pure, PMF.pure_bind, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
  rcases h2 with ⟨⟨rfl, rfl⟩, _⟩
  rfl

private theorem oneRoundBobStep_support (H : Fin 4 → Fin 2) (pref : List (Fin 4))
    {m : Fin 4} {s : Fin 2} {tr : List (Fin 4 × Fin 2)}
    (hmem : ((m, s), tr) ∈
      (ProbComp.eval ((oneRoundBobStep pref).runLog fun q => pure (H q))).support) :
    s = H (pref.headD 0) ∧ tr = [(pref.headD 0, H (pref.headD 0))] := by
  unfold oneRoundBobStep at hmem
  rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query] at hmem
  simp only [ProbComp.eval_pure, map_pure, List.nil_append, PMF.pure_bind,
    ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem concreteOneRoundROKA_exec_support {H : Fin 4 → Fin 2} {T : Fin 2 → Fin 4}
    {vA : concreteOneRoundROKA.PartyRun false 2 le_rfl}
    {vB : concreteOneRoundROKA.PartyRun true 2 le_rfl}
    (hrun : (T, vA, vB) ∈ (concreteOneRoundROKA.execPrefix 2 le_rfl H).support) :
    vA.lastState = vB.lastState ∧ ∀ q ∈ vB.queries, q = T 0 := by
  rw [ROMKeyAgreement.execPrefix.eq_def, PMF.mem_support_bind_iff] at hrun
  rcases hrun with ⟨⟨T1, vA1, vB1⟩, h1, h2⟩
  dsimp only [concreteOneRoundROKA, ROMKeyAgreement.activeState] at h2
  simp only [show ((1 : ℕ) == 1) = true from rfl, PMF.mem_support_map_iff] at h2
  rcases h2 with ⟨⟨⟨m1, sB1⟩, tr1⟩, hbob, heq1⟩
  rcases oneRoundBobStep_support H (List.ofFn T1) hbob with ⟨hsB, htr1⟩
  rw [ROMKeyAgreement.execPrefix.eq_def, PMF.mem_support_bind_iff] at h1
  rcases h1 with ⟨⟨T0, vA0, vB0⟩, h0', h0⟩
  dsimp only [concreteOneRoundROKA, ROMKeyAgreement.activeState] at h0
  simp only [show ((0 : ℕ) == 1) = false from rfl, PMF.mem_support_map_iff] at h0
  rcases h0 with ⟨⟨⟨m0, sA0⟩, tr0⟩, halice, heq0⟩
  have hsA : sA0 = H m0 := oneRoundAliceStep_support H halice
  rw [ROMKeyAgreement.execPrefix.eq_def, PMF.mem_support_pure_iff] at h0'
  rcases h0' with ⟨rfl, rfl, rfl⟩
  rcases Prod.mk.inj heq1 with ⟨rfl, hv1⟩
  rcases Prod.mk.inj hv1 with ⟨rfl, rfl⟩
  rcases Prod.mk.inj heq0 with ⟨rfl, hv0⟩
  rcases Prod.mk.inj hv0 with ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [ROMKeyAgreement.extendRuns, ROMKeyAgreement.PartyRun.lastState,
      ROMKeyAgreement.PartyRun.snoc, Fin.snoc] using hsA.trans hsB.symm
  · intro q hq
    simp only [ROMKeyAgreement.PartyRun.queries, ROMKeyAgreement.PartyRun.allLog, roLogQueries,
      List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_finRange] at hq
    rcases hq with ⟨e, ⟨i, _, hi⟩, rfl⟩
    cases i using Fin.lastCases with
    | last =>
      simp only [ROMKeyAgreement.PartyRun.snoc, Fin.snoc_last, ROMKeyAgreement.partyTurnBound,
        concreteOneRoundROKA, beq_self_eq_true, ↓reduceIte, htr1, List.length_singleton,
        le_refl, ↓reduceDIte, List.mem_singleton] at hi
      subst hi
      simp [List.ofFn_succ, Fin.snoc]
    | cast j =>
      cases j using Fin.lastCases with
      | last =>
        simp only [ROMKeyAgreement.PartyRun.snoc, Fin.snoc_castSucc, Fin.snoc_last] at hi
        cases hi
      | cast k => exact k.elim0

/-- `concreteOneRoundROKA` has `totalBudget = 2`, satisfies `KeyExchange.Correct`,
and achieves `agreementProb = 1`. -/
theorem concreteOneRoundROKA_properties :
    concreteOneRoundROKA.totalBudget = 2 ∧
      concreteOneRoundROKA.toKeyExchange.Correct ∧
      concreteOneRoundROKA.agreementProb = 1 := by
  have hcorr : concreteOneRoundROKA.toKeyExchange.Correct := by
    intro _ out hout
    simp only [ROMKeyAgreement.toKeyExchange, ROMKeyAgreement.jointFullLaw,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨⟨T, vA, vB⟩, ⟨H, _, hrun⟩, rfl⟩
    exact (concreteOneRoundROKA_exec_support hrun).1
  exact ⟨by decide, hcorr,
    (ROMKeyAgreement.toKeyExchange_correct_iff concreteOneRoundROKA).mp hcorr⟩

/-- Non-empty adaptive cache for `concreteOneRoundROKA` recording only `H (T 0)`. -/
@[expose] def oneRoundEveCache (H : Fin 4 → Fin 2) (T : Fin 2 → Fin 4) :
    ROCache (Fin 4) (Fin 2) :=
  fun q => if q = T 0 then some (H (T 0)) else none

/-- Valid non-empty caches for `concreteOneRoundROKA` on transcript `T`. -/
private def oneRoundEveValid (T : Fin 2 → Fin 4) (E : ROCache (Fin 4) (Fin 2)) : Prop :=
  ∃ d : Fin 2, E = fun q => if q = T 0 then some d else none

/-- Adaptive eavesdropper caching `{T 0}` recovers Bob's key on `concreteOneRoundROKA` with
probability `≥ 1` via `eve_key_recovery_ge`. -/
theorem concreteOneRoundROKA_eve_recovery :
    (∀ H T, roCacheDom (oneRoundEveCache H T) = {T 0}) ∧
      let μ := concreteOneRoundROKA.fullPrefixLaw concreteOneRoundROKA.rounds le_rfl
      (∑ x, let (H, T, vA, vB) := x
        (μ (H, T, vA, vB)).toReal *
          concreteOneRoundROKA.alicePosteriorKeyProb (oneRoundEveCache H T) T
            (concreteOneRoundROKA.bobKey vB.lastState (List.ofFn T))) ≥ 1 := by
  have hdom : ∀ H T, roCacheDom (oneRoundEveCache H T) = {T 0} := fun H T => by
    ext q; simp [roCacheDom, oneRoundEveCache]
  refine ⟨hdom, ?_⟩
  classical
  have heve : ∀ H T E,
      oneRoundEveCache H T = E ↔ oneRoundEveValid T E ∧ roAgreesCache H E := by
    intro H T E
    constructor
    · rintro rfl
      refine ⟨⟨H (T 0), rfl⟩, fun q d hq => ?_⟩
      simp only [oneRoundEveCache] at hq
      split_ifs at hq with hq0
      · subst hq0; exact Option.some.inj hq
    · rintro ⟨⟨d, rfl⟩, hag⟩
      have hd : H (T 0) = d := hag (T 0) d (by simp)
      funext q; simp [oneRoundEveCache, hd]
  have hrec := ROMKeyAgreement.eve_key_recovery_ge concreteOneRoundROKA
    oneRoundEveCache oneRoundEveValid heve
  dsimp only at hrec ⊢
  let μ := concreteOneRoundROKA.fullPrefixLaw concreteOneRoundROKA.rounds le_rfl
  have hmem_vB : ∀ H T vA vB,
      (H, T, vA, vB) ∈ μ.support → ∀ q ∈ vB.queries, q = T 0 := by
    intro H T vA vB hmem
    simp only [μ, ROMKeyAgreement.fullPrefixLaw, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨H', _, ⟨⟨T', vA', vB'⟩, hrun, heq⟩⟩
    rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, hv⟩
    rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
    exact (concreteOneRoundROKA_exec_support hrun).2
  have hzero1 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        (if HasIntersection vA.queries vB.queries
          (roCacheDom (oneRoundEveCache H T)) then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    by_cases hmem : (H, T, vA, vB) ∈ μ.support
    · have hni : ¬ HasIntersection vA.queries vB.queries (roCacheDom (oneRoundEveCache H T)) := by
        rintro ⟨q, _, hqB, hqE⟩
        exact hqE ((hdom H T).symm ▸ by simp [hmem_vB H T vA vB hmem q hqB])
      simp [hni]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  have hzero2 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        concreteOneRoundROKA.indepIntersectionCondProb (oneRoundEveCache H T) T vB) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    by_cases hmem : (H, T, vA, vB) ∈ μ.support
    · have hi : concreteOneRoundROKA.indepIntersectionCondProb (oneRoundEveCache H T) T vB = 0 := by
        unfold ROMKeyAgreement.indepIntersectionCondProb
        dsimp only
        split_ifs
        · rfl
        · rw [Finset.sum_eq_zero fun vA' _ => ?_, zero_div]
          have hni : ¬ HasIntersection vA'.queries vB.queries
              (roCacheDom (oneRoundEveCache H T)) := by
            rintro ⟨q, _, hqB, hqE⟩
            exact hqE ((hdom H T).symm ▸ by simp [hmem_vB H T vA vB hmem q hqB])
          simp [hni]
      simp [hi]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  rw [concreteOneRoundROKA_properties.2.2, hzero1, hzero2] at hrec
  simpa using hrec

end CslibFrontierTests.Crypto.KeyExchangeRandomOracle
