/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonDDH
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp

/-!
# Internal Pre-Loop Coupling and Slot-Sum Identity for Salted TRS Anonymity

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
coupling `anonDDHPreLoop` to `anonTagPreLoop` under `lazyPlantOracle` for both `real = true` and
`real = false`, and proving `ddh_slot_eq_tag` and `pmf_sum_tag_slots`.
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
    | sign issue _ _ _ =>
      cases r with
      | zero => simp [hp]
      | succ r' =>
        dsimp only; split_ifs
        · simp [hp]
        · simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
          simp_rw [tagPost_not_hit g a ring H₀ h1s f₁ B oracle chal j k p hp r']
          simp [PMF.bind_const]

private theorem pmf_bind_const_of_support {α β : Type} (μ : PMF α) (f : α → PMF β) (c : β)
    (h : ∀ x ∈ μ.support, f x = PMF.pure c) : μ.bind f = PMF.pure c := by
  ext y
  rw [PMF.bind_apply]
  have hrew : ∀ x, μ x * f x y = μ x * PMF.pure c y := fun x => by
    by_cases hx : x ∈ μ.support
    · rw [h x hx]
    · rw [PMF.mem_support_iff, not_not] at hx
      rw [hx, zero_mul, zero_mul]
  simp_rw [hrew]
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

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
    refine pmf_bind_const_of_support _ _ false fun x hx => ?_
    rcases x with ⟨⟨act, c3₁, ts₁⟩, s₁⟩
    obtain ⟨hsub, hti, _⟩ := anonTagRoute_support_mono g a H₀ h1s f₁ oracle (hB _) c3 ts s hx
    cases act with
    | guess => simp [ProbOracleComp.runWith_pure]
    | challenge issue j₀ j₁ m st' =>
      dsimp only; split_ifs with hseen
      · simp [ProbOracleComp.runWith_pure]
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        refine pmf_bind_const_of_support _ _ false fun _ _ =>
          pmf_bind_const_of_support _ _ false fun _ _ =>
            pmf_bind_const_of_support _ _ false fun _ _ => ?_
        refine tagPost_not_hit g a ring H₀ h1s f₁ B oracle issue _ _
          (fun o => decide (o = some (jStar, idx))) ?_ r _ _ _ _
        have hne : tagIdx ⟨issue, ring⟩ (insertTag ⟨issue, ring⟩ ts₁) ≠ idx := fun he => by
          have h0 := (tagIdx_insertTag_of_mem (t := ⟨issue, ring⟩)
            (hsub ⟨i₀, ring⟩ hmem₀)).trans ((hti ⟨i₀, ring⟩ hmem₀).trans hidx₀)
          have ht := tagIdx_injective (insertTag_mem_self _ _)
            (mem_insertTag_of_mem (hsub ⟨i₀, ring⟩ hmem₀)) (he.trans h0.symm)
          exact hseen (by cases ht; exact hi₀)
        simp [hne]
    | sign issue j m st' => cases r with
      | zero => simp [ProbOracleComp.runWith_pure]
      | succ r' =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        refine pmf_bind_const_of_support _ _ false fun _ _ =>
          pmf_bind_const_of_support _ _ false fun _ _ => ?_
        exact tagPre_blocked_false mode side g a ring H₀ h1s f₁ hB oracle jStar idx r' _ _ _ _ _
          ⟨i₀, List.mem_cons_of_mem _ hi₀, mem_insertTag_of_mem (hsub ⟨i₀, ring⟩ hmem₀),
            (tagIdx_insertTag_of_mem (t := ⟨issue, ring⟩) (hsub ⟨i₀, ring⟩ hmem₀)).trans
              ((hti ⟨i₀, ring⟩ hmem₀).trans hidx₀)⟩

private theorem couple_preLoop_true (side : Bool) (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {T : ℕ} {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (jStar : Fin n) (idx : ℕ) (x y : ZMod q) (hring : ring jStar = x • g) :
    ∀ r seen st c3 cs ts, PlantInv idx cs ts →
      anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idx (y • g) ((x * y) • g) r seen st (c3, cs) =
        (ProbOracleComp.runWith (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx)
          (anonTagPreLoop true side g a ring H₀ h1s f₁ B r seen st c3 ts) (plantMap y cs)).map
          (fun | ((b, opt), _) => b && decide (opt = some (jStar, idx)))
  | r, seen, st, c3, cs, ts, hinv => by
    rw [anonDDHPreLoop, anonTagPreLoop_eq]
    simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
    refine couple_ddhRoute g a H₀ h1s f₁ idx y (B ⟨a, ring, st⟩) c3 cs ts hinv _ _
      fun act c3₁ cs₁ ts₁ hi₁ _ _ => ?_
    cases act with
    | guess => simp [ProbOracleComp.runWith_pure]
    | challenge issue j₀ j₁ m st' =>
      dsimp only; split_ifs with hseen hj
      · simp [ProbOracleComp.runWith_pure]
      · simp only [anonTagChalSlope, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_bind,
          PMF.map_bind]
        refine couple_ddhTagStep g idx y ⟨issue, ring⟩ cs₁ ts₁ hi₁ _ _
          fun rTag o cs₂ hi₂ hnone hsome => ?_
        cases o with
        | none =>
          obtain ⟨hrT, hti⟩ := hnone rfl
          subst rTag
          have hZ : (x * y) • g = y • ring jStar := by rw [hring, mul_comm, mul_smul]
          simp only [hj, hZ, runWith_anonTagSimSig, PMF.bind_map, hti]
          exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ =>
            couple_postLoop g a ring H₀ h1s f₁ B jStar idx y issue r _ _ cs₂ _ hi₂
              (insertTag_mem_self _ _) hti)
        | some w =>
          exact (pmf_bind_const_of_support _ _ false fun _ _ =>
            tagPost_not_hit g a ring H₀ h1s f₁ B _ issue _ _
              (fun o => decide (o = some (jStar, idx))) (by simp [(hsome w rfl).2]) r _ _ _ _).symm
      · symm
        simp only [anonTagChalSlope, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.map_bind]
        exact pmf_bind_const_of_support _ _ false fun _ _ =>
          pmf_bind_const_of_support _ _ false fun _ _ =>
            tagPost_not_hit g a ring H₀ h1s f₁ B _ issue _ _
              (fun o => decide (o = some (jStar, idx)))
              (decide_eq_false fun h => hj (Prod.mk.inj (Option.some.inj h)).1) r _ _ _ _
    | sign issue j m st' => cases r with
      | zero => simp [ProbOracleComp.runWith_pure]
      | succ r' =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        refine couple_ddhTagStep g idx y ⟨issue, ring⟩ cs₁ ts₁ hi₁ _ _
          fun rTag o cs₂ hi₂ hnone hsome => ?_
        cases o with
        | none =>
          symm
          exact pmf_bind_const_of_support _ _ false fun _ _ =>
            tagPre_blocked_false true side g a ring H₀ h1s f₁ hB _ jStar idx r' _ _ _ _ _
              ⟨issue, List.mem_cons_self, insertTag_mem_self _ _, (hnone rfl).2⟩
        | some w =>
          obtain ⟨rfl, _⟩ := hsome w rfl
          simp only [runWith_anonTagSimSig, PMF.bind_map]
          exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ =>
            couple_preLoop_true side g a ring H₀ h1s f₁ hB jStar idx x y hring r' _ _ _ cs₂ _ hi₂)

omit [DecidableEq G] in
private theorem uniform_slope_equiv (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (j : Fin n) (a0 : G) {β : Type}
    (φ : G → PMF β) :
    (PMF.uniformOfFintype (ZMod q)).bind (fun z => φ ((trsPoint q j)⁻¹ • (z • g - a0))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun u => φ (u • g) := by
  let α := trsPoint q j
  have hα : α ≠ 0 := trsPoint_ne_zero hnq j
  let eg := Equiv.ofBijective (fun w : ZMod q => w • g) hg
  let c := eg.symm a0
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun u => α * u + c
      invFun := fun z => α⁻¹ * (z - c)
      left_inv := fun u => by simp [add_sub_cancel_right, inv_mul_cancel_left₀ hα]
      right_inv := fun z => by simp [mul_inv_cancel_left₀ hα, sub_add_cancel] }
  conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun u => congrArg φ ?_)
  simp only [e, Equiv.coe_fn_mk]
  rw [add_smul, show c • g = a0 from eg.apply_symm_apply a0, add_sub_cancel_right, mul_smul,
    smul_smul, inv_mul_cancel₀ hα, one_smul]

private theorem pmf_bind2_pure_false {α β : Type} (μ : PMF α) (ν : α → PMF β)
    (f : β → PMF Bool) (hf : ∀ a ∈ μ.support, ∀ b ∈ (ν a).support, f b = PMF.pure false) :
    μ.bind (fun a => (ν a).bind f) = PMF.pure false :=
  pmf_bind_const_of_support μ _ false fun a ha => pmf_bind_const_of_support (ν a) _ false (hf a ha)

private theorem couple_preLoop_false (hnq : n < q) (side : Bool) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {T : ℕ} {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (jStar : Fin n) (idx : ℕ) (y : ZMod q) :
    ∀ r seen st c3 cs ts, PlantInv idx cs ts →
      ((PMF.uniformOfFintype (ZMod q)).bind fun z =>
        anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idx (y • g) (z • g) r seen st (c3, cs)) =
        (ProbOracleComp.runWith (lazyPlantOracle (PMF.uniformOfFintype (ZMod q)) y idx)
          (anonTagPreLoop false side g a ring H₀ h1s f₁ B r seen st c3 ts) (plantMap y cs)).map
          (fun | ((b, opt), _) => b && decide (opt = some (jStar, idx)))
  | r, seen, st, c3, cs, ts, hinv => by
    conv_lhs =>
      enter [2, z]
      rw [anonDDHPreLoop]
    rw [anonTagPreLoop_eq, PMF.bind_comm]
    simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
    refine couple_ddhRoute g a H₀ h1s f₁ idx y (B ⟨a, ring, st⟩) c3 cs ts hinv _ _
      fun act c3₁ cs₁ ts₁ hi₁ _ _ => ?_
    cases act with
    | guess => simp [ProbOracleComp.runWith_pure, PMF.bind_const]
    | challenge issue j₀ j₁ m st' =>
      by_cases hseen : issue ∈ seen
      · simp [hseen, ProbOracleComp.runWith_pure, PMF.bind_const]
      · by_cases hj : cond side j₁ j₀ = jStar
        · simp only [hseen, hj, anonTagChalSlope, ↓reduceIte, Bool.false_eq_true,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
          rw [PMF.bind_comm]
          exact couple_ddhTagStep g idx y ⟨issue, ring⟩ cs₁ ts₁ hi₁ _ _
            fun rTag o cs₂ hi₂ hnone hsome => by cases o with
            | none =>
              obtain ⟨_, hti⟩ := hnone rfl
              subst rTag
              simp only [hti, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
                ProbComp.eval_uniform, PMF.bind_map, runWith_anonTagSimSig, Function.comp_def]
              let φ : G → PMF Bool := fun a1 => (simSigPMF g ⟨issue, ring⟩ m (y • g)
                (trsMsgBase H₀ a ⟨issue, ring⟩ m) a1 c3₁).bind fun p =>
                  anonDDHPostLoop g a ring H₀ h1s f₁ B idx (y • g) issue r (some (st', p.1))
                    (p.2, cs₂)
              exact (uniform_slope_equiv hnq hg jStar _ φ).trans
                (congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun p =>
                  couple_postLoop g a ring H₀ h1s f₁ B jStar idx y issue r (some (st', p.1)) p.2
                    cs₂ _ hi₂ (insertTag_mem_self _ _) hti)))
            | some w =>
              exact (PMF.bind_const _ _).trans (pmf_bind2_pure_false _ _ _ fun _ _ _ _ =>
                tagPost_not_hit g a ring H₀ h1s f₁ B _ issue _ _
                  (fun o => decide (o = some (jStar, idx)))
                  (by simp [(hsome w rfl).2]) r _ _ _ _).symm
        · simp only [hseen, hj, ↓reduceIte, PMF.bind_const,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
          exact (pmf_bind_const_of_support _ _ false fun _ _ => pmf_bind2_pure_false _ _ _
            fun _ _ _ _ => tagPost_not_hit g a ring H₀ h1s f₁ B _ issue _ _
              (fun o => decide (o = some (jStar, idx)))
              (decide_eq_false fun h => hj (Prod.mk.inj (Option.some.inj h)).1) r _ _ _ _).symm
    | sign issue j m st' => cases r with
      | zero => simp [ProbOracleComp.runWith_pure, PMF.bind_const]
      | succ r' =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        rw [PMF.bind_comm]
        exact couple_ddhTagStep g idx y ⟨issue, ring⟩ cs₁ ts₁ hi₁ _ _
          fun rTag o cs₂ hi₂ hnone hsome => by cases o with
          | none =>
            exact (PMF.bind_const _ _).trans (pmf_bind_const_of_support _ _ false fun _ _ =>
              tagPre_blocked_false false side g a ring H₀ h1s f₁ hB _ jStar idx r' _ _ _ _ _
                ⟨issue, List.mem_cons_self, insertTag_mem_self _ _, (hnone rfl).2⟩).symm
          | some w =>
            obtain ⟨rfl, _⟩ := hsome w rfl
            simp only [runWith_anonTagSimSig, PMF.bind_map]
            rw [PMF.bind_comm]
            exact congrArg (PMF.bind _) (funext fun _ =>
              couple_preLoop_false hnq side hg a ring H₀ h1s f₁ hB jStar idx y r' _ _ _ cs₂ _ hi₂)

private theorem uniform_update_sk {β : Type} (jStar : Fin n)
    (φ : (Fin n → ZMod q) → PMF β) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun r => φ (Function.update r jStar x)) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind φ := by
  let e : ZMod q × (Fin n → ZMod q) ≃ ZMod q × (Fin n → ZMod q) :=
    { toFun := fun (x, r) => (r jStar, Function.update r jStar x)
      invFun := fun (y, sk) => (sk jStar, Function.update sk jStar y)
      left_inv := fun (x, r) => Prod.ext (Function.update_self jStar x r) (by
        ext j; by_cases h : j = jStar <;> simp [h])
      right_inv := fun (y, sk) => Prod.ext (Function.update_self jStar y sk) (by
        ext j; by_cases h : j = jStar <;> simp [h]) }
  have hL : ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun r => φ (Function.update r jStar x)) =
      (PMF.uniformOfFintype (ZMod q × (Fin n → ZMod q))).bind (fun p => φ (e p).2) := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, e]
    rfl
  rw [hL]
  conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e.symm]
  simp only [PMF.bind_map, Function.comp_def, Equiv.apply_symm_apply]
  rw [← Probability.PMF.uniformOfFintype_prod_map_snd (α := ZMod q) (β := Fin n → ZMod q),
    PMF.bind_map]
  rfl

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
  have hring : ring jStar = x • g := Function.update_self jStar (x • g) (fun j => rRing j • g)
  rw [PMF.map_comp]
  cases real with
  | true =>
    simp only [↓reduceIte, PMF.bind_const]
    exact (couple_preLoop_true side g a ring H₀ h1s f₁ hB jStar idx x y hring qSign [] none
      [] [] [] hinv0).symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (couple_preLoop_false hnq side hg a ring H₀ h1s f₁ hB jStar idx y qSign [] none
      [] [] [] hinv0).symm

/-- Exact slot-by-slot identity between `anonTagPreLoop` filtered to `(jStar, idxStar)` and
`anonDDHOfSalt`. -/
public theorem ddh_slot_eq_tag [Fintype Salt] [Fintype Issue] [Fintype M] [Fintype G]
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
  have : NeZero n := ⟨Nat.ne_of_gt (Fin.pos jStar)⟩
  rw [← uniform_update_sk jStar]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  have hpush : ∀ (rRing : Fin n → ZMod q) H₀,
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
    intro rRing H₀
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
  have hp2 : ∀ {α β γ : Type} (μ₁ : PMF α) (μ₂ : PMF β) (ν : PMF γ) (f : α → β → γ → PMF Bool),
      (μ₁.bind fun a => μ₂.bind fun b => ν.bind fun c => f a b c) =
        ν.bind fun c => μ₁.bind fun a => μ₂.bind fun b => f a b c := fun μ₁ μ₂ ν f => by
    simp_rw [PMF.bind_comm μ₂ ν]
    exact PMF.bind_comm μ₁ ν _
  rw [hp2]; refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [hp2]; refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [hp2]; refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact hp2 _ _ _ _

/-- Partition `Pr[mu.map Prod.fst]` into unchallenged (`none`) plus `n * K` times the uniform
slot-matching probability when every `some (j, k)` in support satisfies `k < K`. -/
public theorem pmf_sum_tag_slots {K : ℕ} [NeZero n] [NeZero K]
    (μ : PMF (Bool × Option (Fin n × ℕ)))
    (hlt : ∀ b j k, (b, some (j, k)) ∈ μ.support → k < K) :
    ((μ.map Prod.fst) true).toReal =
      ((μ.map fun | (b, opt) => b && opt.isNone) true).toReal +
      ((n * K : ℕ) : ℝ) *
        (((PMF.uniformOfFintype (Fin n)).bind fun jStar =>
          (PMF.uniformOfFintype (Fin K)).bind fun idxStar =>
            μ.map fun | (b, opt) =>
                      b && decide (opt = some (jStar, idxStar.val))) true).toReal := by
  have hsingle (p : Bool × Option (Fin n × ℕ) → Bool) (x₀ : Bool × Option (Fin n × ℕ))
      (h : ∀ x, p x = true ↔ x = x₀) : ((μ.map p) true).toReal = (μ x₀).toReal := by
    rw [PMF.map_apply, tsum_eq_single x₀]
    · simp [(h x₀).mpr rfl]
    · intro x hx
      simp [show true ≠ p x from fun he => hx ((h x).mp he.symm)]
  have h1 (j : Fin n) (k : Fin K) :
      ((μ.map fun | (b, opt) => b && decide (opt = some (j, k.val))) true).toReal =
        (μ (true, some (j, k.val))).toReal :=
    hsingle _ _ fun ⟨_, _⟩ => by simp [Prod.mk.injEq]
  have hn : ((μ.map fun | (b, opt) => b && opt.isNone) true).toReal = (μ (true, none)).toReal :=
    hsingle _ _ fun ⟨_, _⟩ => by simp [Prod.mk.injEq]
  have hf : ((μ.map Prod.fst) true).toReal = (μ (true, none)).toReal +
      ∑ j : Fin n, ∑ k : Fin K, (μ (true, some (j, k.val))).toReal := by
    rw [PMF.map_apply]
    refine (congrArg ENNReal.toReal (a₂ := μ (true, none) +
        ∑ j : Fin n, ∑ k : Fin K, μ (true, some (j, k.val))) ?_).trans ?_
    · let S : Finset (Bool × Option (Fin n × ℕ)) :=
        insert (true, none) (Finset.univ.biUnion fun j : Fin n =>
          Finset.univ.image fun k : Fin K => (true, some (j, k.val)))
      rw [tsum_eq_sum (s := S)]
      · rw [Finset.sum_insert (by simp), Finset.sum_biUnion]
        · simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_image fun _ _ _ _ h =>
            Fin.ext (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).2]
          simp
        · intro j₁ _ j₂ _ hne _ h₁ h₂ x hx
          obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp (h₁ hx)
          obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp (h₂ hx)
          exact False.elim (hne (Prod.mk.inj (Option.some.inj
            (Prod.mk.inj (hk₁.trans hk₂.symm)).2)).1)
      · rintro ⟨_ | _, _ | ⟨j, k⟩⟩ hm
        · simp
        · simp
        · exact absurd (Finset.mem_insert_self _ _) hm
        · by_cases hs : (true, some (j, k)) ∈ μ.support
          · have hmem : (true, some (j, k)) ∈ S :=
              Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨Fin.mk k (hlt true j k hs), Finset.mem_univ _, rfl⟩⟩)
            exact absurd hmem hm
          · rw [PMF.mem_support_iff, not_not] at hs
            simp [hs]
    · rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ =>
          ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _),
        ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _
  rw [hf, hn]
  congr 1
  simp_rw [Probability.PMF.bind_apply_toReal, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fin, h1, ← Finset.mul_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  push_cast
  field_simp [hn0, hK0]

end AnonDDHCouple

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
