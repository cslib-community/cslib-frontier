/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonDDH
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonTagProps
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Internal Pre-Loop Coupling and Slot-Sum Identity for Salted TRS Anonymity

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
coupling `anonDDHPreLoop` to `anonTagPreLoop` under `lazyPlantOracle` uniformly for both
`real = true` and `real = false` (`couple_preLoop`), proving `ddh_slot_eq_tag` and
`pmf_sum_tag_slots`, and combining the per-salt HVZK and DDH slot bounds
(`anon_fresh_salt_diff_le`).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section AnonDDHCouple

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
      exact (congrArg (PMF.bind _) (funext fun _ => bind2_pure_false _ _ _ fun _ _ =>
        tagPost_not_hit g a ring H₀ h1s f₁ B oracle issue _ _
          (fun o => decide (o = some (jStar, idx))) (decide_eq_false fun h => hseen <| by
            cases Option.some.inj h
            exact (congrArg (fun t => SaltedTRSTag.issue t ∈ seen) (tagIdx_injective
              (insertTag_mem_self _ _) (h0 ⟨issue, ring⟩).1 (h0 ⟨issue, ring⟩).2.symm)).mpr hi₀)
            r _ _ _ _)).trans (PMF.bind_const _ _)
    | sign issue _ _ _ =>
      cases r with
      | zero => simp [ProbOracleComp.runWith_pure]
      | succ r' =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
          tagPre_blocked_false _ _ _ _ _ _ _ _ hB _ _ _ r' _ _ _ _ _ ⟨i₀, List.Mem.tail _ hi₀,
            h0 ⟨issue, ring⟩⟩, PMF.bind_const]

private theorem couple_preLoop_chal_none (real : Bool) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (jStar : Fin n) (idx : ℕ)
    (x y : ZMod q) (hring : ring jStar = x • g) (issue : Issue) (m : M) (st' : State)
    (r : ℕ) (c3₁ : List (SaltedTRSChalQuery Issue M G n × ZMod q))
    (cs₂ : List (SaltedTRSTag Issue G n × Option (ZMod q))) (ts₁ : List (SaltedTRSTag Issue G n))
    (hi₂ : PlantInv idx cs₂ (insertTag ⟨issue, ring⟩ ts₁))
    (hti : tagIdx ⟨issue, ring⟩ (insertTag ⟨issue, ring⟩ ts₁) = idx) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun z =>
      (simSigPMF g ⟨issue, ring⟩ m (y • g) (trsMsgBase H₀ a ⟨issue, ring⟩ m)
        ((trsPoint q jStar)⁻¹ • ((if real then (x * y) • g else z • g) -
          trsMsgBase H₀ a ⟨issue, ring⟩ m)) c3₁).bind fun p =>
        anonDDHPostLoop g a ring H₀ h1s f₁ B idx (y • g) issue r (some (st', p.1)) (p.2, cs₂)) =
      (ProbOracleComp.runWith (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx)
        (anonTagChalSlope real g jStar y (ring jStar) (trsMsgBase H₀ a ⟨issue, ring⟩ m))
        (plantMap y cs₂)).bind fun (a1, s₁) =>
        (ProbOracleComp.runWith (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx)
          (anonTagSimSig g ⟨issue, ring⟩ m (y • g) (trsMsgBase H₀ a ⟨issue, ring⟩ m) a1 c3₁)
          s₁).bind fun ((sig, c3₂), s₂) =>
          (ProbOracleComp.runWith (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx)
            (anonTagPostLoop g a ring H₀ h1s f₁ B issue jStar idx r (some (st', sig)) c3₂
              (insertTag ⟨issue, ring⟩ ts₁)) s₂).map
            (fun | ((b, opt), _) => b && decide (opt = some (jStar, idx))) := by
  have hpost (p : SaltedTRSSig G q n × _) :=
    couple_postLoop g a ring H₀ h1s f₁ B jStar idx y issue r (some (st', p.1)) p.2 cs₂ _
      hi₂ (insertTag_mem_self _ _) hti
  cases real with
  | true =>
    simp only [anonTagChalSlope, ↓reduceIte, show (x * y) • g = y • ring jStar by
      rw [hring, mul_comm, mul_smul], ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.bind_const,
      runWith_anonTagSimSig, PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext hpost)
  | false =>
    simp only [anonTagChalSlope, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.bind_map, Prod.map_apply, id_eq,
      runWith_anonTagSimSig, Function.comp_def]
    refine (uniform_affine_equiv hg (trsPoint_ne_zero hnq jStar) _ fun a1 =>
      (simSigPMF _ _ _ _ _ a1 _).bind _).trans ?_
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext hpost))

/-- Unified coupling of `anonDDHPreLoop` to `anonTagPreLoop` under `lazyPlantOracle` for both
`real = true` (`Z = (x * y) * g`) and `real = false` (`Z = z * g` for uniform `z`). -/
private theorem couple_preLoop (real : Bool) (hnq : n < q) (side : Bool) {g : G}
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
          simpa only [hti] using couple_preLoop_chal_none real hnq hg a ring H₀ h1s f₁ B jStar
            idx x y hring issue m st' r c3₁ cs₂ ts₁ hi₂ hti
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

private theorem ddh_inner_eq [Fintype Issue] [Fintype G]
    (hnq : n < q) {g : G} (hg : Function.Bijective fun w : ZMod q => w • g) {T : ℕ}
    (qSign : ℕ) (real side : Bool)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (jStar : Fin n) (idx : ℕ) (x : ZMod q) (rRing : Fin n → ZMod q)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    let ring : Fin n → G := Function.update (fun j => rRing j • g) jStar (x • g)
    ((uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
      (ProbComp.eval ((anonTagPreLoop real side g a ring H₀ h1s f₁ B qSign [] none [] []).run
        fun t => pure (h1 t))).map (fun | (b, opt) => b && decide (opt = some (jStar, idx)))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        (PMF.uniformOfFintype (ZMod q)).bind fun z =>
          anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idx (y • g)
            (if real then (x * y) • g else z • g) qSign [] none ([], []) := by
  intro ring
  let prog := anonTagPreLoop real side g a ring H₀ h1s f₁ B qSign [] none [] []
  rw [← PMF.map_bind, bind_uniform_eq_memoize prog,
    ← bind_lazyPlant_eq_memoize (PMF.uniformOfFintype (ZMod q)) idx prog []]
  simp only [PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  have hinv0 : PlantInv (q := q) (n := n) (Issue := Issue) (G := G) idx [] [] :=
    ⟨rfl, List.nodup_nil, fun _ _ h => absurd h List.not_mem_nil⟩
  rw [PMF.map_comp]
  exact (couple_preLoop real hnq side hg a ring H₀ h1s f₁ hB jStar idx x y
    (Function.update_self jStar (x • g) (fun j => rRing j • g)) qSign [] none [] [] [] hinv0).symm

/-- Exact slot-by-slot identity between `anonTagPreLoop` filtered to `(jStar, idxStar)` and
`anonDDHOfSalt`. -/
private theorem ddh_slot_eq_tag [Fintype Salt] [Fintype Issue] [Fintype M] [Fintype G]
    (hnq : n < q) {g : G} (hg : Function.Bijective fun w : ZMod q => w • g) {P T : ℕ}
    (qSign : ℕ) (real side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (jStar : Fin n) (idxStar : Fin (anonTagSlots qSign T)) :
    ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sk =>
      O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
              (ProbComp.eval ((anonTagPreLoop real side g a (fun j => sk j • g) H₀ h1s f₁ B
                qSign [] none [] []).run fun t => pure (h1 t))).map
                (fun | (b, opt) => b && decide (opt = some (jStar, idxStar.val)))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y =>
          (PMF.uniformOfFintype (ZMod q)).bind fun z =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rRing =>
              O.toPMF.bind fun H₀ =>
                (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
                  (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
                    anonDDHPreLoop g side a (Function.update (fun j => rRing j • g) jStar (x • g))
                      H₀ h1s f₁ B jStar idxStar.val (y • g)
                      (if real then (x * y) • g else z • g) qSign [] none ([], []) := by
  rw [← uniform_update_coord jStar]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  have hpush (rRing : Fin n → ZMod q) (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) :
      ((uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
          (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
            (ProbComp.eval ((anonTagPreLoop real side g a
              (fun j => Function.update rRing jStar x j • g) H₀ h1s f₁ B qSign [] none [] []).run
              fun t => pure (h1 t))).map
              (fun | (b, opt) => b && decide (opt = some (jStar, idxStar.val)))) =
      (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
        (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype (ZMod q)).bind fun z =>
              anonDDHPreLoop g side a (Function.update (fun j => rRing j • g) jStar (x • g))
                H₀ h1s f₁ B jStar idxStar.val (y • g)
                (if real then (x * y) • g else z • g) qSign [] none ([], []) := by
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun h1s => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun f₁ => ?_)
    rw [show (fun j : Fin n => Function.update rRing jStar x j • g) =
      Function.update (fun j => rRing j • g) jStar (x • g) from
        funext fun j => Function.apply_update (fun _ w => w • g) rRing jStar x j]
    exact ddh_inner_eq hnq hg qSign real side hB a jStar idxStar.val x rRing H₀ h1s f₁
  simp_rw [hpush]
  symm
  rw [bind_comm_2x2]
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    bind_comm_2x2 _ _ _ _ _))

/-- Partition `Pr[mu.map Prod.fst]` into unchallenged (`none`) plus `n * K` times the uniform
slot-matching probability when every `(true, some (j, k))` in support satisfies `k < K`. -/
private theorem pmf_sum_tag_slots {K : ℕ} [NeZero n] [NeZero K]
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
    let S : Finset (Bool × Option (Fin n × ℕ)) :=
      insert (true, none) (Finset.univ.biUnion fun j : Fin n =>
        Finset.univ.image fun k : Fin K => (true, some (j, k.val)))
    rw [PMF.map_apply, tsum_eq_sum (s := S)]
    · rw [Finset.sum_insert (by simp), Finset.sum_biUnion]
      · simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_image (by
          rintro ⟨a, _⟩ _ ⟨b, _⟩ _ h
          simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
          exact Fin.ext h)]
        simp
      · intro j₁ _ j₂ _ hne _ h₁ h₂ x hx
        obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp (h₁ hx)
        obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp (h₂ hx)
        have h := hk₁.trans hk₂.symm
        simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
        exact False.elim (hne h.1)
    · rintro ⟨_ | _, _ | ⟨j, k⟩⟩ hm
      · simp
      · simp
      · exact absurd (Finset.mem_insert_self _ _) hm
      · by_cases hs : (true, some (j, k)) ∈ μ.support
        · exact absurd (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨(⟨k, hlt j k hs⟩ : Fin K), Finset.mem_univ _, rfl⟩⟩)) hm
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

/-! ### Per-Salt Anonymity HVZK + DDH Combining Bound -/

private noncomputable def anonTagMix [Fintype Salt] [Fintype Issue] [Fintype M] [Fintype G]
    {P : ℕ} (g : G) (qSign : ℕ) (real side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (a : Salt) :
    PMF (Bool × Option (Fin n × ℕ)) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sk =>
    O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
          (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
            ProbComp.eval ((anonTagPreLoop real side g a (fun j => sk j • g) H₀ h1s f₁ B
              qSign [] none [] []).run fun t => pure (h1 t))

private theorem anon_hvzk_salt_le [Fintype Salt] [Fintype Issue] [Fintype M] [Fintype G]
    {P T : ℕ} (hnq : n < q) {g : G} (hg : Function.Bijective fun w : ZMod q => w • g)
    (qSign : ℕ) (side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) :
    |Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g side qSign B a)] -
      Pr[(anonTagMix g qSign true side O B a).map Prod.fst]| ≤
      (((qSign + 1) * (qSign + 1 + (qSign + 2) * T) : ℕ) : ℝ) / (q : ℝ) := by
  have hb {α : Type} [Fintype α] (μ : PMF α) (f₁ f₂ : α → PMF Bool) {ε : ℝ}
      (h : ∀ x, |Pr[f₁ x] - Pr[f₂ x]| ≤ ε) : |Pr[μ.bind f₁] - Pr[μ.bind f₂]| ≤ ε :=
    (Probability.PMF.abs_bind_sub_le_meanAbsDiffAt μ true f₁ f₂).trans
      (Probability.PMF.sum_mul_le μ _ ε h)
  simp only [evalAgainstOracle, saltedTrsAnonBody, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, anonTagMix, PMF.map_bind]
  rw [PMF.bind_comm]
  refine hb _ _ _ fun sk => ?_
  rw [bind_resample_tag_chal hg O ha]
  refine hb _ _ _ fun H₀ => hb _ _ _ fun h1 => hb _ _ _ fun h1s => hb _ _ _ fun f₁ => ?_
  have h := adv_anonReal_anonTag_le hnq hg side a sk H₀ h1 h1s f₁ hB qSign
  dsimp only at h
  rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h

private theorem anonTagMix_diff_eq [Fintype Salt] [Fintype Issue] [Fintype M] [Fintype G]
    {P T : ℕ} [NeZero n] (hnq : n < q) {g : G} (hg : Function.Bijective fun w : ZMod q => w • g)
    (qSign : ℕ) (side : Bool)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) :
    Pr[(anonTagMix g qSign true side O B a).map Prod.fst] -
      Pr[(anonTagMix g qSign false side O B a).map Prod.fst] =
      ((n * anonTagSlots qSign T : ℕ) : ℝ) *
        (Pr[anonDDHOfSalt g qSign T true side O B a] -
          Pr[anonDDHOfSalt g qSign T false side O B a]) := by
  have hlt (real : Bool) (j : Fin n) (k : ℕ)
      (hm : (true, some (j, k)) ∈ (anonTagMix g qSign real side O B a).support) :
      k < anonTagSlots qSign T := by
    simp only [anonTagMix, PMF.mem_support_bind_iff] at hm
    obtain ⟨sk, -, H₀, -, h1, -, h1s, -, f₁, -, hs⟩ := hm
    simpa [anonTagSlots] using
      anonTagPre_idx_lt real side g a _ H₀ h1 h1s f₁ hB qSign [] none [] [] hs
  have hslot (real : Bool) :
      ((PMF.uniformOfFintype (Fin n)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin (anonTagSlots qSign T))).bind fun idxStar =>
          (anonTagMix g qSign real side O B a).map
            (fun | (b, opt) => b && decide (opt = some (jStar, idxStar.val)))) =
        anonDDHOfSalt g qSign T real side O B a :=
    congrArg (PMF.bind _) (funext fun jStar => congrArg (PMF.bind _) (funext fun idxStar => by
      simpa only [anonTagMix, PMF.map_bind] using
        ddh_slot_eq_tag hnq hg qSign real side O hB a jStar idxStar))
  have hnone : (anonTagMix g qSign true side O B a).map (fun | (b, opt) => b && opt.isNone) =
      (anonTagMix g qSign false side O B a).map (fun | (b, opt) => b && opt.isNone) := by
    simp only [anonTagMix, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun _ =>
          anonTagPre_none_eq side g a _ _ _ _ _ _ qSign [] none [] [])))))
  have hs1 := pmf_sum_tag_slots (anonTagMix g qSign true side O B a) (hlt true)
  have hs0 := pmf_sum_tag_slots (anonTagMix g qSign false side O B a) (hlt false)
  rw [hslot true] at hs1
  rw [hslot false, ← hnone] at hs0
  linarith

/-- Per-fresh-salt combining inequality relating the real anonymity gap to the `DDH` slot gaps. -/
public theorem anon_fresh_salt_diff_le [Fintype Salt] [Fintype Issue] [Fintype M] [Fintype G]
    {P T : ℕ} [NeZero n] (hnq : n < q) {g : G} (hg : Function.Bijective fun w : ZMod q => w • g)
    (qSign : ℕ) (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) :
    |(Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g false qSign B a)] -
        Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g true qSign B a)]) -
      ((n * anonTagSlots qSign T : ℕ) : ℝ) *
        ((Pr[anonDDHOfSalt g qSign T true false O B a] -
            Pr[anonDDHOfSalt g qSign T false false O B a]) -
          (Pr[anonDDHOfSalt g qSign T true true O B a] -
            Pr[anonDDHOfSalt g qSign T false true O B a]))| ≤
      2 * ((((qSign + 1) * (qSign + 1 + (qSign + 2) * T) : ℕ) : ℝ) / (q : ℝ)) := by
  have hideal : Pr[(anonTagMix g qSign false false O B a).map Prod.fst] =
      Pr[(anonTagMix g qSign false true O B a).map Prod.fst] :=
    congrArg (fun μ : PMF Bool => (μ true).toReal) (by
      simp only [anonTagMix, PMF.map_bind]
      simp_rw [fun sk H₀ h1 h1s f₁ =>
        anonTagPre_false_indep g a sk H₀ h1 h1s f₁ B qSign [] none [] []])
  have h0 := anon_hvzk_salt_le hnq hg qSign false O hB ha
  have h1 := anon_hvzk_salt_le hnq hg qSign true O hB ha
  have hd0 := anonTagMix_diff_eq hnq hg qSign false O hB a
  have hd1 := anonTagMix_diff_eq hnq hg qSign true O hB a
  rw [show Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g false qSign B a)] -
        Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g true qSign B a)] -
      ((n * anonTagSlots qSign T : ℕ) : ℝ) *
        ((Pr[anonDDHOfSalt g qSign T true false O B a] -
            Pr[anonDDHOfSalt g qSign T false false O B a]) -
          (Pr[anonDDHOfSalt g qSign T true true O B a] -
            Pr[anonDDHOfSalt g qSign T false true O B a])) =
      (Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g false qSign B a)] -
        Pr[(anonTagMix g qSign true false O B a).map Prod.fst]) -
      (Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g true qSign B a)] -
        Pr[(anonTagMix g qSign true true O B a).map Prod.fst]) by linarith]
  linarith [abs_sub
    (Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g false qSign B a)] -
      Pr[(anonTagMix g qSign true false O B a).map Prod.fst])
    (Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g true qSign B a)] -
      Pr[(anonTagMix g qSign true true O B a).map Prod.fst])]

end AnonDDHCouple

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
