/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.CorruptCommitter
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestGames
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestIdealGame
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Honest-Committer Security of the Random-Oracle Commitment Protocol

When the committer is honest (`0 ∉ C`: no corruption, or a corrupted receiver), an environment
that makes at most `q` queries distinguishes the real execution of `roCommitProtocol` with the
dummy adversary from the ideal execution of `fcom` with the simulator `roCommitSim` with
advantage at most `(q - 1) / 2 ^ saltBits κ`. One proof covers both corruption sets.

The proof is a chain of games:

1. The real execution has the output distribution of the game `G₀` (`real_to_g0`).
2. The games `G₀` and `G₁` are identical until the bad event `badG`: the pair `(b, r)` of the
   honest committer is in the oracle cache before the opening is revealed
   (`g1_g0_identicalUntilBad`).
3. The game `G₂` is the ideal execution (`g2_to_ideal`) and simulates `G₁` (`g2_simulates_g1`).
4. The bad event has probability at most `(q - 1) / 2 ^ saltBits κ`. This is proved in `G₂`,
   where the salt `r` is sampled only when the simulator records the opening, or by `g2Relate`
   at the end of the run: the pair `(b, r)` is then in the cache with probability at most the
   number of cached queries over `2 ^ saltBits κ`. Along a run this number is at most a
   potential, the cached queries plus the queries that the environment has left, and the
   commitment itself takes one of the `q` queries.

Steps 1 and 2 are proved in `HonestGames.lean`, step 3 in `HonestIdealGame.lean`, step 4 and
the conclusion here. The statement is about this library's call-bounded execution model; see
the scope and model notes of `ROCommitment.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_roCommit_honestCommitter`: for any `C` with `0 ∉ C` and
  environment budget `pZ`, the dummy-adversary distinguishing advantage is at most
  `((pZ.eval κ - 1 : ℕ) : ℝ≥0) / 2 ^ saltBits κ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### Bad-event probability bound in `G₂` -/

/-- A salt `r` whose query `(b, r)` has an entry in an oracle cache is among the cached salts. -/
private theorem mem_salts_of_lookup_isSome {b : Bool} {r : ℕ} {cache : List (ROCommitQuery × ℕ)}
    (h : (cache.lookup (b, r)).isSome = true) : r ∈ cache.map (fun ⟨⟨_, r'⟩, _⟩ => r') := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact List.mem_map.mpr ⟨((b, r), v), List.mem_of_lookup_eq_some hv, rfl⟩

/-- A single `memoize` query increases the random-oracle cache length by at most one. -/
private theorem memoize_length_le {outBits : ℕ → ℕ} {κ : ℕ} {q : ROCommitQuery}
    {cache : List (ROCommitQuery × ℕ)} {v : ℕ} {cache' : List (ROCommitQuery × ℕ)}
    (hm : (v, cache') ∈ (memoize (fun _ => (dyadicSample outBits κ).eval) q cache).support) :
    cache'.length ≤ cache.length + 1 := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hm with ⟨_, rfl⟩ | ⟨_, _, h⟩
  · simp
  · obtain rfl : cache' = (q, v) :: cache := h
    simp

/-- Potential function bounding the bad-event probability of a `G₂` execution in which the
simulator has not recorded an opening, with `n` remaining environment queries. -/
private def g2Pot (s : G2State) (n : ℕ) : ℕ :=
  match s.fcomState with
  | .idle => if n = 0 then 0 else s.sim.cache.length + (n - 1)
  | .active _ _ => s.sim.cache.length + n

/-- If a `G₂` step does not grow the cache, the potential decreases as one query is consumed. -/
private theorem g2Pot_le_of_cache_le {s s' : G2State} {m : ℕ}
    (hlen : s'.sim.cache.length ≤ s.sim.cache.length) :
    g2Pot s' m ≤ g2Pot s (m + 1) := by
  cases h : s.fcomState <;> cases h' : s'.fcomState <;> cases m <;>
    simp only [g2Pot, h, h', Nat.add_one_ne_zero, ↓reduceIte] <;> omega

/-- If a `G₂` step preserves `fcomState` and grows the cache by at most one, the potential does not
increase as one query is consumed. -/
private theorem g2Pot_le_of_fcom_eq {s s' : G2State} {m : ℕ}
    (hf : s'.fcomState = s.fcomState) (hlen : s'.sim.cache.length ≤ s.sim.cache.length + 1) :
    g2Pot s' m ≤ g2Pot s (m + 1) := by
  cases h : s.fcomState <;> cases m <;>
    simp only [g2Pot, hf, h, Nat.add_one_ne_zero, ↓reduceIte] <;> omega

private theorem g2Relate_badProb_le (saltBits outBits : ℕ → ℕ) (κ : ℕ) (s : G2State)
    (hso : s.sim.simOpen = none) :
    (g2Relate saltBits outBits κ s).toOuterMeasure {t | badG t} ≤
      (s.sim.cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  cases hf : s.fcomState with
  | idle =>
    simp [g2Relate, hf, badG, PMF.toOuterMeasure_pure_apply]
  | active b ph =>
    let salts : List ℕ := s.sim.cache.map (fun ⟨⟨_, r'⟩, _⟩ => r')
    have hlookup : ∀ r, (s.sim.cache.lookup (b, r)).isSome = true → r ∈ salts :=
      fun _ => mem_salts_of_lookup_isSome
    cases hsc : s.sim.simCommit with
    | none =>
      simp only [g2Relate, hf, hsc, PMF.toOuterMeasure_bind_apply]
      have hinner : ∀ r,
          PMF.toOuterMeasure ((dyadicSample outBits κ).eval.map (fun h =>
            ({ cache := s.sim.cache, status := .pending b h r,
               opened := ph.opened, recState := .waiting } : HonestState)))
            {t | badG t} ≤
            Set.indicator {r | r ∈ salts} (fun _ => (1 : ℝ≥0∞)) r := by
        intro r
        by_cases hbad : (s.sim.cache.lookup (b, r)).isSome = true
        · simp only [Set.indicator_of_mem (show r ∈ {r | r ∈ salts} from hlookup r hbad)]
          exact PMF.toOuterMeasure_le_one _ _
        · have hzero : PMF.toOuterMeasure ((dyadicSample outBits κ).eval.map (fun h =>
              ({ cache := s.sim.cache, status := .pending b h r,
                 opened := ph.opened, recState := .waiting } : HonestState)))
              {t | badG t} = 0 := by
            rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_zero_iff,
              Set.disjoint_left]
            intro h _ hh
            exact hbad hh
          simp [hzero]
      calc ∑' r, (dyadicSample saltBits κ).eval r *
              PMF.toOuterMeasure ((dyadicSample outBits κ).eval.map (fun h =>
                ({ cache := s.sim.cache, status := .pending b h r,
                   opened := ph.opened, recState := .waiting } : HonestState)))
                {t | badG t}
          ≤ ∑' r, (dyadicSample saltBits κ).eval r *
              Set.indicator {r | r ∈ salts} (fun _ => 1) r :=
            tsum_le_tsum fun r => by gcongr; exact hinner r
        _ = (dyadicSample saltBits κ).eval.toOuterMeasure {r | r ∈ salts} :=
            (PMF.toOuterMeasure_eq_tsum_mul_indicator _ _).symm
        _ ≤ (salts.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
            toOuterMeasure_dyadicSample_mem_list_le saltBits κ salts
        _ = (s.sim.cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by simp [salts]
    | some h =>
      simp only [g2Relate, hf, hsc, hso, PMF.toOuterMeasure_map_apply]
      let f : ℕ → HonestState := fun r =>
        { cache := s.sim.cache, status := .pending b h r,
          opened := ph.opened, recState := simRecToRO b s.sim.recState }
      have hsub : f ⁻¹' {t | badG t} ⊆ {r | r ∈ salts} := fun r hr => hlookup r hr
      calc (dyadicSample saltBits κ).eval.toOuterMeasure (f ⁻¹' {t | badG t})
          ≤ (dyadicSample saltBits κ).eval.toOuterMeasure {r | r ∈ salts} :=
            MeasureTheory.OuterMeasure.mono _ hsub
        _ ≤ (salts.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
            toOuterMeasure_dyadicSample_mem_list_le saltBits κ salts
        _ = (s.sim.cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by simp [salts]

private theorem g2Relate_badProb_of_revealed (saltBits outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {s : G2State} (hinv : G2Inv C s) {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    (g2Relate saltBits outBits κ s).toOuterMeasure {t | badG t} =
      if s.badAtReveal then 1 else 0 := by
  rcases hinv with ⟨hidle, hact⟩
  cases hf : s.fcomState with
  | idle => have := (hidle hf).2.1; simp [hso] at this
  | active b ph =>
    have hsc_some := ((hact b ph hf).2.1 o hso).2
    cases hsc : s.sim.simCommit with
    | none => simp [hsc] at hsc_some
    | some h =>
      cases hbad : s.badAtReveal <;>
        simp [g2Relate, hf, hsc, hso, hbad, badG, PMF.toOuterMeasure_pure_apply]

private theorem g2Step_preserves_revealed {saltBits outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    {s : G2State} {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    ∀ x ∈ (g2Step saltBits outBits κ C q s).support,
      x.2.sim.simOpen = some o ∧ x.2.badAtReveal = s.badAtReveal := by
  intro ⟨a, s'⟩ hm
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x <;> cases hf : s.fcomState <;> (
        simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, rfl⟩)
    · by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        exact ⟨(Prod.mk.inj hm).2 ▸ hso, congrArg G2State.badAtReveal (Prod.mk.inj hm).2⟩
      · cases x <;> cases hf : s.fcomState <;> (
          simp only [g2Step, one_ne_zero, h1c, hf, ↓reduceIte] at hm
          (try split_ifs at hm) <;> (
            rw [PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, rfl⟩))
  · simp only [g2Step, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, rfl⟩
  · cases q with
    | readCommit =>
      cases hsc : s.sim.simCommit with
      | some _ =>
        simp only [g2Step, hsc, PMF.mem_support_pure_iff] at hm; cases hm; exact ⟨hso, rfl⟩
      | none =>
        cases hf : s.fcomState with
        | idle =>
          simp only [g2Step, hsc, hf, PMF.mem_support_pure_iff] at hm; cases hm; exact ⟨hso, rfl⟩
        | active _ _ =>
          simp only [g2Step, hsc, hf, PMF.mem_support_map_iff] at hm
          obtain ⟨_, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact ⟨hso, rfl⟩
    | readOpen =>
      simp only [g2Step, hso, PMF.mem_support_pure_iff] at hm; cases hm; exact ⟨hso, rfl⟩
    | deliverCommit c =>
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        cases hm; exact ⟨hso, rfl⟩
      · cases hrec : s.sim.recState with
        | committed _ | opened =>
          simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          cases hm; exact ⟨hso, rfl⟩
        | waiting =>
          cases hsc : s.sim.simCommit with
          | some h =>
            by_cases hch : c = h <;> (
              simp only [g2Step, h1c, hrec, hsc, hch, ↓reduceIte, PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, rfl⟩)
          | none =>
            cases hf : s.fcomState with
            | idle =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.mem_support_pure_iff] at hm
              cases hm; exact ⟨hso, rfl⟩
            | active _ _ =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.mem_support_map_iff] at hm
              obtain ⟨h, _, heq⟩ := hm
              by_cases hch : c = h <;> (
                simp only [hch, ↓reduceIte] at heq
                obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact ⟨hso, rfl⟩)
    | deliverOpen o' =>
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        cases hm; exact ⟨hso, rfl⟩
      · cases hrec : s.sim.recState with
        | waiting | opened =>
          simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          cases hm; exact ⟨hso, rfl⟩
        | committed _ =>
          by_cases hoo : o' = o <;> (
            simp only [g2Step, h1c, hrec, hso, hoo, ↓reduceIte, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨by simp [hso], rfl⟩)
  · by_cases hi : i ∈ C
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨_, _⟩, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact ⟨hso, rfl⟩
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      cases hm; exact ⟨hso, rfl⟩
  · simp only [g2Step, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨_, _⟩, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact ⟨hso, rfl⟩

private theorem g2_badProb_of_revealed {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (prog : ProbOracleComp ROExecSpec α) {s : G2State} (hinv : G2Inv C s)
    {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) prog s).bind
        (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
      {x | badG x.2} = if s.badAtReveal then 1 else 0 := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    exact g2Relate_badProb_of_revealed saltBits outBits κ hinv hso
  | query_bind q k ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
      PMF.toOuterMeasure_bind_apply]
    have hconst : ∀ x ∈ (g2Step saltBits outBits κ C q s).support,
        ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
            (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
          {y | badG y.2} = if s.badAtReveal then 1 else 0 := by
      intro x hx
      have hinv' := g2Step_preserves_inv saltBits outBits κ C q s hinv x hx
      obtain ⟨hso', hbad'⟩ := g2Step_preserves_revealed q hso x hx
      rw [ih x.1 hinv' hso', hbad']
    rw [PMF.tsum_mul_congr_support _ hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | sample_bind u k ih =>
    rw [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    simp only [ih _ hinv hso, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem g2_step_unrev_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) {s : G2State} {m : ℕ}
    (hinv : G2Inv C s)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹)
    (hdom : ∀ a s', (a, s') ∈ (g2Step saltBits outBits κ C q s).support →
      s'.sim.simOpen = none ∧ g2Pot s' m ≤ g2Pot s (m + 1)) :
    ∑' x, (g2Step saltBits outBits κ C q s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤
    (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  refine PMF.tsum_mul_le_of_support _ fun ⟨a, s'⟩ hx => ?_
  have hinv' := g2Step_preserves_inv saltBits outBits κ C q s hinv (a, s') hx
  obtain ⟨hso', hpot'⟩ := hdom a s' hx
  exact (ih a s' hinv' hso').trans (by gcongr)

private theorem g2_reveal_r_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) {s : G2State} {m : ℕ}
    (hinv : G2Inv C s) (b : Bool) (f : ℕ → ROExecSpec q × G2State)
    (hmem_f : ∀ r, r ∈ (dyadicSample saltBits κ).eval.support →
      f r ∈ (g2Step saltBits outBits κ C q s).support)
    (hf : ∀ r, (f r).2.sim.simOpen = some (b, r) ∧
      (f r).2.badAtReveal = (s.sim.cache.lookup (b, r)).isSome)
    (hlen : s.sim.cache.length ≤ g2Pot s (m + 1)) :
    ∑' r, (dyadicSample saltBits κ).eval r *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k (f r).1) (f r).2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤
    (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  let salts : List ℕ := s.sim.cache.map (fun ⟨⟨_, r'⟩, _⟩ => r')
  calc ∑' r, (dyadicSample saltBits κ).eval r *
          ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k (f r).1) (f r).2).bind
              (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
            {y | badG y.2}
      ≤ ∑' r, (dyadicSample saltBits κ).eval r *
          Set.indicator {r | r ∈ salts} (fun _ => 1) r := by
        refine PMF.tsum_mul_mono_support _ fun r hr => ?_
        have hinv' := g2Step_preserves_inv saltBits outBits κ C q s hinv (f r) (hmem_f r hr)
        obtain ⟨hso', hbad'⟩ := hf r
        rw [g2_badProb_of_revealed saltBits outBits κ C (k (f r).1) hinv' hso', hbad']
        by_cases hb : (s.sim.cache.lookup (b, r)).isSome = true
        · have hm : r ∈ {r | r ∈ salts} := mem_salts_of_lookup_isSome hb
          simp [hb, Set.indicator_of_mem hm]
        · simp [hb]
    _ = (dyadicSample saltBits κ).eval.toOuterMeasure {r | r ∈ salts} :=
        (PMF.toOuterMeasure_eq_tsum_mul_indicator _ _).symm
    _ ≤ (salts.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
        toOuterMeasure_dyadicSample_mem_list_le saltBits κ salts
    _ ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
        simp only [salts, List.length_map]; gcongr

private theorem g2_reveal_map_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) {s : G2State} {m : ℕ}
    (hinv : G2Inv C s) (b : Bool) (f : ℕ → ROExecSpec q × G2State)
    (hmap : g2Step saltBits outBits κ C q s = (dyadicSample saltBits κ).eval.map f)
    (hf : ∀ r, (f r).2.sim.simOpen = some (b, r) ∧
      (f r).2.badAtReveal = (s.sim.cache.lookup (b, r)).isSome)
    (hlen : s.sim.cache.length ≤ g2Pot s (m + 1)) :
    ∑' x, (g2Step saltBits outBits κ C q s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤
    (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  have hrew : ∑' x, (g2Step saltBits outBits κ C q s) x *
        ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
            (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
          {y | badG y.2} =
      ∑' r, (dyadicSample saltBits κ).eval r *
        ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k (f r).1) (f r).2).bind
            (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
          {y | badG y.2} := by
    have := PMF.toOuterMeasure_bind_apply (g2Step saltBits outBits κ C q s)
      (fun x => (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))) {y | badG y.2}
    rw [← this, hmap, PMF.bind_map, PMF.toOuterMeasure_bind_apply]; rfl
  rw [hrew]
  exact g2_reveal_r_bound saltBits outBits κ C q k hinv b f
    (fun r hr => by rw [hmap, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩) hf hlen

private theorem g2_step_pure_same {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) {s : G2State} {m : ℕ}
    (hinv : G2Inv C s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹)
    (a₀ : ROExecSpec q) (hpure : g2Step saltBits outBits κ C q s = PMF.pure (a₀, s)) :
    ∑' x, (g2Step saltBits outBits κ C q s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
  g2_step_unrev_bound saltBits outBits κ C q k hinv ih fun _ _ hm => by
    rw [hpure, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩

private theorem g2_step_readOpen {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (k : ROExecSpec (.inr (.inr (.inl .readOpen))) → ProbOracleComp ROExecSpec α)
    {s : G2State} {m : ℕ} (hinv : G2Inv C s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :
    ∑' x, (g2Step saltBits outBits κ C (.inr (.inr (.inl .readOpen))) s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  cases hf : s.fcomState with
  | idle =>
    exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl .readOpen))) k hinv hso ih
      (.inr (.inl (.openMsg none))) (by simp [g2Step, hso, hf])
  | active b ph =>
    cases hop : ph.opened with
    | false =>
      exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl .readOpen))) k hinv hso ih
        (.inr (.inl (.openMsg none))) (by simp [g2Step, hso, hf, hop])
    | true =>
      cases hsc : s.sim.simCommit with
      | some h =>
        refine g2_reveal_map_bound saltBits outBits κ C (.inr (.inr (.inl .readOpen))) k hinv b
          (fun r => (.inr (.inl (.openMsg (some (b, r)))),
            { s with
              sim := { s.sim with
                cache := ((b, r), h) :: s.sim.cache, simOpen := some (b, r) }
              badAtReveal := (s.sim.cache.lookup (b, r)).isSome }))
          (by simp [g2Step, hso, hf, hop, hsc]) (fun _ => ⟨rfl, rfl⟩) (by simp [g2Pot, hf])
      | none =>
        let stepF (h r : ℕ) : ROExecSpec (.inr (.inr (.inl .readOpen))) × G2State :=
          (.inr (.inl (.openMsg (some (b, r)))),
            { sim := { s.sim with
                cache := ((b, r), h) :: s.sim.cache
                simCommit := some h
                simOpen := some (b, r) }
              fcomState := .active b ph
              badAtReveal := (s.sim.cache.lookup (b, r)).isSome })
        have hrew : ∑' x,
              (g2Step saltBits outBits κ C (.inr (.inr (.inl .readOpen))) s) x *
              PMF.toOuterMeasure
                (PMF.bind
                  (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2)
                  (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
                {y | badG y.2} =
            ∑' h, (dyadicSample outBits κ).eval h *
              ∑' r, (dyadicSample saltBits κ).eval r *
                PMF.toOuterMeasure
                  (PMF.bind
                    (ProbOracleComp.runWith (g2Step saltBits outBits κ C)
                      (k (stepF h r).1) (stepF h r).2)
                    (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
                  {y | badG y.2} := by
          have h1 := PMF.toOuterMeasure_bind_apply
            (g2Step saltBits outBits κ C (.inr (.inr (.inl .readOpen))) s)
            (fun x => PMF.bind
              (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2)
              (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
            {y | badG y.2}
          rw [← h1]
          simp only [g2Step, hso, hf, hop, hsc, ↓reduceIte, PMF.bind_bind, PMF.bind_map,
            PMF.toOuterMeasure_bind_apply, Function.comp_apply]; rfl
        rw [hrew]
        refine PMF.tsum_mul_le_of_support _ fun h hh => ?_
        refine g2_reveal_r_bound saltBits outBits κ C
          (.inr (.inr (.inl .readOpen))) k hinv b (stepF h)
          (fun r hr => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp [g2Pot, hf])
        simp only [g2Step, hso, hf, hop, hsc, ↓reduceIte,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
        exact ⟨h, hh, r, hr, rfl⟩

private theorem g2_step_deliverOpen {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (o : ROCommitQuery)
    (k : ROExecSpec (.inr (.inr (.inl (.deliverOpen o)))) → ProbOracleComp ROExecSpec α)
    {s : G2State} {m : ℕ} (hinv : G2Inv C s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :
    ∑' x, (g2Step saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  by_cases h1c : (1 : Fin 2) ∈ C
  · exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) k hinv hso
      ih (.inr (.inl .ack)) (by simp [g2Step, h1c])
  · cases hrec : s.sim.recState with
    | waiting | opened =>
      exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) k hinv hso
        ih (.inr (.inl .ack)) (by simp [g2Step, h1c, hrec])
    | committed hRec =>
      cases hf : s.fcomState with
      | idle =>
        exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) k hinv
          hso ih (.inr (.inl .ack)) (by simp [g2Step, h1c, hrec, hso, hf])
      | active b ph =>
        cases hop : ph.opened with
        | false =>
          exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) k hinv
            hso ih (.inr (.inl .ack)) (by simp [g2Step, h1c, hrec, hso, hf, hop])
        | true =>
          refine g2_reveal_map_bound saltBits outBits κ C
            (.inr (.inr (.inl (.deliverOpen o)))) k hinv b
            (fun r =>
              let sim₁ : ROCommitSimState :=
                { s.sim with
                  cache := ((b, r), hRec) :: s.sim.cache
                  simOpen := some (b, r) }
              let badF := (s.sim.cache.lookup (b, r)).isSome
              if o = (b, r) then
                let sF' : CommitmentState :=
                  if ph.opened && ph.recDelivered then
                    .active b { ph with openDelivered := true }
                  else .active b ph
                (.inr (.inl .ack),
                  { sim := { sim₁ with recState := .opened }
                    fcomState := sF', badAtReveal := badF })
              else (.inr (.inl .ack), { s with sim := sim₁, badAtReveal := badF }))
            (by simp [g2Step, h1c, hrec, hso, hf, hop])
            (fun r => by by_cases hoo : o = (b, r) <;> simp [hoo])
            (by simp [g2Pot, hf])

private theorem g2_step_nonReveal_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α)
    {s : G2State} {m : ℕ} (hinv : G2Inv C s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :
    ∑' x, (g2Step saltBits outBits κ C q s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · refine g2_step_unrev_bound saltBits outBits κ C (.inl (i, x)) k hinv ih fun a s' hm => ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x <;> cases hf : s.fcomState <;> (
        simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩)
    · by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
      · cases x <;> cases hf : s.fcomState <;> (
          simp only [g2Step, one_ne_zero, h1c, hf, ↓reduceIte] at hm
          (try split_ifs at hm) <;> (
            rw [PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩))
  · exact g2_step_pure_same saltBits outBits κ C (.inr (.inl (i, x))) k hinv hso ih
      (.inl none) (by simp [g2Step])
  · cases q with
    | readCommit =>
      refine g2_step_unrev_bound saltBits outBits κ C (.inr (.inr (.inl .readCommit))) k hinv ih
        fun a s' hm => ?_
      cases hsc : s.sim.simCommit with
      | some h =>
        simp only [g2Step, hsc, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
      | none =>
        cases hf : s.fcomState with
        | idle =>
          simp only [g2Step, hsc, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
        | active _ _ =>
          simp only [g2Step, hsc, hf, PMF.mem_support_map_iff] at hm
          obtain ⟨_, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
    | readOpen => exact g2_step_readOpen saltBits outBits κ C k hinv hso ih
    | deliverCommit c =>
      refine g2_step_unrev_bound saltBits outBits κ C (.inr (.inr (.inl (.deliverCommit c)))) k
        hinv ih fun a s' hm => ?_
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
      · cases hrec : s.sim.recState with
        | committed _ | opened =>
          simp only [g2Step, h1c, ↓reduceIte, hrec, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
        | waiting =>
          cases hsc : s.sim.simCommit with
          | some h =>
            by_cases hch : c = h <;> cases hf : s.fcomState <;> (
              simp only [g2Step, h1c, hrec, hsc, hch, hf, ↓reduceIte,
                PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩)
          | none =>
            cases hf : s.fcomState with
            | idle =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte,
                PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
            | active _ _ =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte,
                PMF.mem_support_map_iff] at hm
              obtain ⟨h, _, heq⟩ := hm
              by_cases hch : c = h <;> (
                simp only [hch, ↓reduceIte] at heq
                obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩)
    | deliverOpen o => exact g2_step_deliverOpen saltBits outBits κ C o k hinv hso ih
  · refine g2_step_unrev_bound saltBits outBits κ C (.inr (.inr (.inr (.inl (i, q))))) k
      hinv ih fun a s' hm => ?_
    by_cases hi : i ∈ C
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨_, cache'⟩, hv, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact ⟨hso, g2Pot_le_of_fcom_eq rfl (memoize_length_le hv)⟩
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
  · refine g2_step_unrev_bound saltBits outBits κ C (.inr (.inr (.inr (.inr q)))) k
      hinv ih fun a s' hm => ?_
    simp only [g2Step, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨_, cache'⟩, hv, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact ⟨hso, g2Pot_le_of_fcom_eq rfl (memoize_length_le hv)⟩

private theorem g2_badProb_le {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {prog : ProbOracleComp ROExecSpec α} {n : ℕ}
    (hbd : ProbOracleComp.IsQueryBounded prog n) :
    ∀ (s : G2State), G2Inv C s → s.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) prog s).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  induction hbd with
  | pure a m =>
    intro s _ hso
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    cases hf : s.fcomState with
    | idle => simp [g2Relate, hf, badG, PMF.toOuterMeasure_pure_apply]
    | active b ph =>
      calc (g2Relate saltBits outBits κ s).toOuterMeasure {t | badG t}
          ≤ (s.sim.cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
            g2Relate_badProb_le saltBits outBits κ s hso
        _ ≤ (g2Pot s m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
            gcongr; simp [g2Pot, hf]
  | liftBind q k m _ ih =>
    cases q with
    | inl u =>
      intro s hinv hso
      have hfree : OracleComp.query (Sum.inl u) >>= k =
          ProbOracleComp.sample (ProbComp.unifFin u) >>= k := by
        rw [ProbOracleComp.sample_unifFin]
      simp only [Sum.elim_inl, Nat.add_zero]
      rw [hfree, ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
      exact PMF.tsum_mul_le_of_support _ fun v _ => ih v s hinv hso
    | inr q =>
      intro s hinv hso
      have hfree : OracleComp.query (Sum.inr q) >>= k = ProbOracleComp.query q >>= k := rfl
      simp only [Sum.elim_inr]
      rw [hfree, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
        PMF.toOuterMeasure_bind_apply]
      exact g2_step_nonReveal_bound saltBits outBits κ C q k hinv hso ih

/-! ### Main theorem for honest committer (`0 ∉ C`) -/

/-- When the committer is honest (`0 ∉ C`, covering both `C = ∅` and `C = {1}`), `roCommitProtocol`
realizes `fcom` via `roCommitSim` with dummy-adversary distinguishing advantage at most
`(pZ.eval κ - 1) / 2 ^ saltBits κ`. -/
theorem advantage_roCommit_honestCommitter (saltBits outBits : ℕ → ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) C Z κ z ≤
      ((pZ.eval κ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ := by
  have hid := g1_g0_identicalUntilBad saltBits outBits κ C
  have hclose : CloseTo
      (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) (Z κ z) {})
      (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {})
      (PMF.toOuterMeasure
        (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {})
        {x | badG x.2}) :=
    (hid.closeTo_run (Z κ z) {}).symm
  have hsim := g2_simulates_g1 saltBits outBits κ C (Z κ z)
  have hbad : PMF.toOuterMeasure
      (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {})
      {x | badG x.2} ≤
      ((pZ.eval κ - 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
    rw [← hsim]
    have hle := g2_badProb_le saltBits outBits κ C (probIsQueryBounded_of_isQueryBounded (hZ κ z))
      {} (g2Inv_init C) rfl
    have hpot0 : g2Pot {} (pZ.eval κ) = pZ.eval κ - 1 := by
      simp only [g2Pot, List.length_nil, Nat.zero_add]
      split_ifs with hq <;> omega
    simpa only [hpot0] using hle
  have hclose' := hclose.mono hbad
  have hadv := advantage_le_of_closeTo_div_two_pow hclose'
  have hreal : PMF.map Prod.fst
      (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) (Z κ z) {}) =
      (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ z).eval := by
    rw [real_to_g0 saltBits outBits h0]
  have hideal : PMF.map Prod.fst
      (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {}) =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ z).eval := by
    have hfst := congrArg (PMF.map Prod.fst) hsim
    rw [← hfst, PMF.map_bind]
    have hdrop : (fun (x : Bool × G2State) =>
        ((g2Relate saltBits outBits κ x.2).map (x.1, ·)).map Prod.fst) =
        fun x => PMF.pure x.1 := by
      funext ⟨a, s'⟩
      rw [PMF.map_comp]
      have hconst : Prod.fst ∘ (fun y : HonestState => (a, y)) = Function.const _ a := rfl
      rw [hconst, PMF.map_const]
    rw [hdrop]
    change PMF.map Prod.fst (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (Z κ z) {}) = _
    exact g2_to_ideal saltBits outBits h0 Z κ z
  rw [hreal, hideal] at hadv
  exact hadv

end Cslib.Crypto.Protocols.UC

end
