/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonDDH
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.FieldSimp

/-!
# Internal Pre-Loop Coupling and Slot-Sum Identity for Salted TRS Anonymity

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
coupling `anonDDHPreLoop` to `anonTagPreLoop` under `lazyPlantOracle` uniformly for both
`real = true` and `real = false` (`couple_preLoop`), and proving the generic finite-support PMF
slot-partitioning identity (`pmf_sum_tag_slots`).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section AnonDDHCoupleLoop

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

private theorem tagPost_not_hit {β : Type} (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (oracle : SaltedTRSTag Issue G n → StateT β PMF (ZMod q))
    (chal : Issue) (j : Fin n) (k : ℕ) (p : Option (Fin n × ℕ) → Bool)
    (hp : p (some (j, k)) = false) :
    ∀ r st c3 ts s,
      (ProbOracleComp.runWith oracle (anonTagPostLoop g a ring H₀ h1s f₁ B chal j k r st c3 ts)
        s).map (fun | ((b, opt), _) => b && p opt) = PMF.pure false
  | r, st, c3, ts, s => by
    rw [anonTagPostLoop_eq]
    simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
    refine (congrArg (PMF.bind _) (funext fun | ((act, (_, _)), s₁) => ?_)).trans
      (PMF.bind_const _ _)
    cases act with
    | guess | challenge => simp [hp]
    | sign =>
      cases r with
      | zero => simp [hp]
      | succ r' =>
        dsimp only
        split_ifs
        · simp [hp]
        · simp [ProbOracleComp.runWith_bind, PMF.map_bind,
            tagPost_not_hit g a ring H₀ h1s f₁ B oracle chal j k p hp r', PMF.bind_const]

private theorem bind2_pure_false {α β : Type} (μ : PMF α) (ν : α → PMF β)
    (f : α → β → PMF Bool) (hf : ∀ a b, f a b = PMF.pure false) :
    μ.bind (fun a => (ν a).bind (f a)) = PMF.pure false := by
  simp only [show f = fun _ _ => PMF.pure false from funext fun a => funext (hf a), PMF.bind_const]

private theorem tagPre_blocked_false {β : Type} (mode side : Bool) (g : G) (a : Salt)
    (ring : Fin n → G) (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {T : ℕ} {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (oracle : SaltedTRSTag Issue G n → StateT β PMF (ZMod q)) (jStar : Fin n) (idx : ℕ) :
    ∀ r seen st c3 ts s,
      (∃ i ∈ seen, (⟨i, ring⟩ : SaltedTRSTag Issue G n) ∈ ts ∧ tagIdx ⟨i, ring⟩ ts = idx) →
      (ProbOracleComp.runWith oracle
        (anonTagPreLoop mode side g a ring H₀ h1s f₁ B r seen st c3 ts) s).map
        (fun | ((b, opt), _) => b && decide (opt = some (jStar, idx))) = PMF.pure false
  | r, seen, st, c3, ts, s, ⟨i₀, hi₀, hmem₀, hidx₀⟩ => by
    rw [anonTagPreLoop_eq]
    simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun ⟨⟨act, c3₁, ts₁⟩, s₁⟩ hx => ?_).trans (PMF.bind_const _ _)
    obtain ⟨hsub, hti, _⟩ := anonTagRoute_support_mono g a H₀ h1s f₁ oracle (hB _) c3 ts s hx
    have h0 (t) := And.intro (mem_insertTag_of_mem (t := t) (hsub _ hmem₀))
      ((tagIdx_insertTag_of_mem (t := t) (hsub _ hmem₀)).trans ((hti _ hmem₀).trans hidx₀))
    cases act with
    | guess => simp [ProbOracleComp.runWith_pure]
    | challenge issue _ _ _ _ =>
      by_cases hseen : issue ∈ seen
      · simp [hseen, ProbOracleComp.runWith_pure]
      simp only [hseen, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.map_bind]
      refine (congrArg (PMF.bind _) (funext fun _ => bind2_pure_false _ _ _ fun _ _ =>
        tagPost_not_hit g a ring H₀ h1s f₁ B oracle issue _ _
          (fun o => decide (o = some (jStar, idx))) (decide_eq_false fun h => hseen ?_)
          r _ _ _ _)).trans (PMF.bind_const _ _)
      cases Option.some.inj h
      exact (congrArg (fun t => SaltedTRSTag.issue t ∈ seen) (tagIdx_injective
        (insertTag_mem_self _ _) (h0 ⟨issue, ring⟩).1 (h0 ⟨issue, ring⟩).2.symm)).mpr hi₀
    | sign issue _ _ _ =>
      cases r with
      | zero => simp [ProbOracleComp.runWith_pure]
      | succ r' =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
          tagPre_blocked_false _ _ _ _ _ _ _ _ hB _ _ _ r' _ _ _ _ _
            ⟨i₀, List.Mem.tail _ hi₀, h0 ⟨issue, ring⟩⟩, PMF.bind_const]

/-- Unified coupling of `anonDDHPreLoop` to `anonTagPreLoop` under `lazyPlantOracle` for both
`real = true` (`Z = (x * y) * g`) and `real = false` (`Z = z * g` for uniform `z`). -/
public theorem couple_preLoop (real : Bool) (hnq : n < q) (side : Bool) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {T : ℕ} {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (jStar : Fin n) (idx : ℕ) (x y : ZMod q) (hring : ring jStar = x • g) :
    ∀ r seen st c3 cs ts, PlantInv idx cs ts →
      ((PMF.uniformOfFintype (ZMod q)).bind fun z =>
        anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idx (y • g)
          (if real then (x * y) • g else z • g) r seen st (c3, cs)) =
        (ProbOracleComp.runWith (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx)
          (anonTagPreLoop real side g a ring H₀ h1s f₁ B r seen st c3 ts) (plantMap y cs)).map
          (fun | ((b, opt), _) => b && decide (opt = some (jStar, idx)))
  | r, seen, st, c3, cs, ts, hinv => by
    rw [show (fun z : ZMod q => _) = _ from funext fun _ => anonDDHPreLoop.eq_1 ..,
      anonTagPreLoop_eq, PMF.bind_comm]
    simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
    refine couple_ddhRoute g a H₀ h1s f₁ idx y (B ⟨a, ring, st⟩) c3 cs ts hinv _ _
      fun act c3₁ cs₁ ts₁ hi₁ _ _ => ?_
    cases act with
    | guess => simp [ProbOracleComp.runWith_pure, PMF.bind_const]
    | challenge issue j₀ j₁ m st' =>
      by_cases hseen : issue ∈ seen
      · simp [hseen, ProbOracleComp.runWith_pure, PMF.bind_const]
      by_cases hj : cond side j₁ j₀ = jStar
      · simp only [hseen, hj, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, PMF.map_bind]
        refine (PMF.bind_comm _ _ _).trans (couple_ddhTagStep g idx y ⟨issue, ring⟩ cs₁ ts₁ hi₁ _ _
          fun rTag o cs₂ hi₂ hnone hsome => ?_)
        rcases o with _ | w
        · obtain ⟨hrT, hti⟩ := hnone rfl
          subst rTag
          have hpost (p : SaltedTRSSig G q n × _) := couple_postLoop g a ring H₀ h1s f₁ B jStar
            idx y issue r (some (st', p.1)) p.2 cs₂ _ hi₂ (insertTag_mem_self _ _) hti
          cases real
          · simp only [hti, anonTagChalSlope, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
              PMF.bind_map, Prod.map_apply, id_eq, runWith_anonTagSimSig, Function.comp_def]
            exact (uniform_affine_equiv hg (trsPoint_ne_zero hnq jStar) _ fun a1 =>
              (simSigPMF _ _ _ _ _ a1 _).bind _).trans
              (congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext hpost)))
          · simp only [hti, anonTagChalSlope, ↓reduceIte,
              show (x * y) • g = y • ring jStar by rw [hring, mul_comm, mul_smul],
              ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.bind_const, runWith_anonTagSimSig,
              PMF.bind_map, Function.comp_def]
            exact congrArg (PMF.bind _) (funext hpost)
        · exact (PMF.bind_const _ _).trans (bind2_pure_false _ _ _ fun _ _ =>
            tagPost_not_hit _ _ _ _ _ _ _ _ _ _ _ (fun o => decide (o = some (jStar, idx)))
              (by simp [(hsome w rfl).2]) _ _ _ _ _).symm
      · simp only [hseen, hj, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          PMF.map_bind, PMF.bind_const]
        exact ((congrArg (PMF.bind _) (funext fun _ => bind2_pure_false _ _ _ fun _ _ =>
          tagPost_not_hit _ _ _ _ _ _ _ _ _ _ _ (fun o => decide (o = some (jStar, idx)))
            (by cases side <;> simp_all) _ _ _ _ _)).trans (PMF.bind_const _ _)).symm
    | sign issue j m st' =>
      cases r with
      | zero => simp [ProbOracleComp.runWith_pure, PMF.bind_const]
      | succ r' =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        refine (PMF.bind_comm _ _ _).trans (couple_ddhTagStep g idx y ⟨issue, ring⟩ cs₁ ts₁ hi₁ _ _
          fun rTag o cs₂ hi₂ hnone hsome => ?_)
        rcases o with _ | w
        · simp only [PMF.bind_const, tagPre_blocked_false _ _ _ _ _ _ _ _ hB _ _ _ r' _ _ _ _ _
            ⟨issue, List.mem_cons_self, insertTag_mem_self _ _, (hnone rfl).2⟩]
        · obtain ⟨rfl, _⟩ := hsome w rfl
          simp only [runWith_anonTagSimSig, PMF.bind_map]
          exact (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ =>
            couple_preLoop _ hnq _ hg _ _ _ _ _ hB _ _ _ _ hring r' _ _ _ _ _ hi₂))

/-- Partition `Pr[mu.map Prod.fst]` into unchallenged (`none`) plus `n * K` times the uniform
slot-matching probability when every `(true, some (j, k))` in support satisfies `k < K`. -/
public theorem pmf_sum_tag_slots {K : ℕ} [NeZero n] [NeZero K]
    (μ : PMF (Bool × Option (Fin n × ℕ)))
    (hlt : ∀ j k, (true, some (j, k)) ∈ μ.support → k < K) :
    Pr[μ.map Prod.fst] =
      Pr[μ.map fun p => p.1 && p.2.isNone] +
      ((n * K : ℕ) : ℝ) *
        Pr[(PMF.uniformOfFintype (Fin n)).bind fun jStar =>
          (PMF.uniformOfFintype (Fin K)).bind fun idxStar =>
            μ.map fun p => p.1 && decide (p.2 = some (jStar, idxStar.val))] := by
  have hsingle (p : Bool × Option (Fin n × ℕ) → Bool) (x₀ : Bool × Option (Fin n × ℕ))
      (h : ∀ x, p x = true ↔ x = x₀) : Pr[μ.map p] = (μ x₀).toReal := by
    rw [PMF.map_apply, tsum_eq_single x₀]
    · simp [(h x₀).mpr rfl]
    · intro x hx
      simp [show true ≠ p x from fun he => hx ((h x).mp he.symm)]
  have h1 (j : Fin n) (k : Fin K) :
      Pr[μ.map fun p => p.1 && decide (p.2 = some (j, k.val))] =
        (μ (true, some (j, k.val))).toReal :=
    hsingle _ _ fun ⟨_, _⟩ => by simp [Prod.mk.injEq]
  have hn : Pr[μ.map fun p => p.1 && p.2.isNone] = (μ (true, none)).toReal :=
    hsingle _ _ fun ⟨_, _⟩ => by simp [Prod.mk.injEq]
  have hsum : (μ.map Prod.fst) true =
      μ (true, none) + ∑ j : Fin n, ∑ k : Fin K, μ (true, some (j, k.val)) := by
    let f : Fin n × Fin K → Bool × Option (Fin n × ℕ) := fun p => (true, some (p.1, p.2.val))
    have hf : Function.Injective f := fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h => by
      simp only [f, Prod.mk.injEq, Option.some.injEq, true_and] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    rw [PMF.map_apply, tsum_eq_sum (s := insert (true, none) (Finset.univ.image f)),
      Finset.sum_insert (by simp [f]), Finset.sum_image (fun _ _ _ _ h => hf h),
      Fintype.sum_prod_type]
    · simp [f]
    · rintro ⟨_ | _, _ | ⟨j, k⟩⟩ hm
      · simp
      · simp
      · exact absurd (Finset.mem_insert_self _ _) hm
      · by_cases hs : (true, some (j, k)) ∈ μ.support
        · exact absurd (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨(j, (⟨k, hlt j k hs⟩ : Fin K)), Finset.mem_univ _, rfl⟩)) hm
        · rw [PMF.mem_support_iff, not_not] at hs
          simp [hs]
  rw [hsum, ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ =>
        ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _),
      ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _, hn]
  congr 1
  simp_rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _,
    Probability.PMF.bind_apply_toReal, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fin, h1, ← Finset.mul_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  push_cast
  field_simp [hn0, hK0]

end AnonDDHCoupleLoop

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
