/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonDDH
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonDDHCoupleLoop
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonTagProps
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Internal Per-Salt Anonymity HVZK + DDH Combining Bound for Salted TRS

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
deriving the slot-by-slot identity (`ddh_slot_eq_tag`) from `AnonDDHCoupleLoop.couple_preLoop` and
`AnonDDHCoupleLoop.pmf_sum_tag_slots`, and combining the per-salt HVZK and DDH slot bounds
(`anon_fresh_salt_diff_le`).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp

section AnonDDHCouple

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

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
  have hinner (x : ZMod q) (rRing : Fin n → ZMod q)
      (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
      (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G) :
      let ring : Fin n → G := Function.update (fun j => rRing j • g) jStar (x • g)
      ((uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (ProbComp.eval ((anonTagPreLoop real side g a ring H₀ h1s f₁ B qSign [] none [] []).run
          fun t => pure (h1 t))).map
          (fun | (b, opt) => b && decide (opt = some (jStar, idxStar.val)))) =
        (PMF.uniformOfFintype (ZMod q)).bind fun y =>
          (PMF.uniformOfFintype (ZMod q)).bind fun z =>
            anonDDHPreLoop g side a ring H₀ h1s f₁ B jStar idxStar.val (y • g)
              (if real then (x * y) • g else z • g) qSign [] none ([], []) := by
    intro ring
    let prog := anonTagPreLoop real side g a ring H₀ h1s f₁ B qSign [] none [] []
    rw [← PMF.map_bind, bind_uniform_eq_memoize prog,
      ← bind_lazyPlant_eq_memoize (PMF.uniformOfFintype (ZMod q)) idxStar.val prog []]
    simp only [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    rw [PMF.map_comp]
    exact (couple_preLoop real hnq side hg a ring H₀ h1s f₁ hB jStar idxStar.val x y
      (Function.update_self jStar (x • g) (fun j => rRing j • g)) qSign [] none [] [] []
      ⟨rfl, List.nodup_nil, fun _ _ h => absurd h List.not_mem_nil⟩).symm
  rw [Probability.PMF.bind_uniformOfFintype_update jStar]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  conv_lhs =>
    arg 2
    ext rRing
    arg 2
    ext H₀
    rw [PMF.bind_comm]
    arg 2
    ext h1s
    rw [PMF.bind_comm]
    arg 2
    ext f₁
    rw [show (fun j : Fin n => Function.update rRing jStar x j • g) =
        Function.update (fun j => rRing j • g) jStar (x • g) from
      funext fun j => Function.apply_update (fun _ w => w • g) rRing jStar x j, hinner]
  symm
  rw [bind_comm_2x2]
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    bind_comm_2x2 _ _ _ _ _))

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
    simp_rw [anonTagPre_none_eq side g a _ _ _ _ _ _ qSign [] none [] []]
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
  set pR0 := Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g false qSign B a)]
  set pR1 := Pr[evalAgainstOracle O.toPMF (saltedTrsAnonBody g true qSign B a)]
  set pT0 := Pr[(anonTagMix g qSign true false O B a).map Prod.fst]
  set pT1 := Pr[(anonTagMix g qSign true true O B a).map Prod.fst]
  have hideal : Pr[(anonTagMix g qSign false false O B a).map Prod.fst] =
      Pr[(anonTagMix g qSign false true O B a).map Prod.fst] :=
    congrArg (fun μ : PMF Bool => (μ true).toReal) (by
      simp only [anonTagMix, PMF.map_bind]
      simp_rw [fun sk H₀ h1 h1s f₁ =>
        anonTagPre_false_indep g a sk H₀ h1 h1s f₁ B qSign [] none [] []])
  have h0 : |pR0 - pT0| ≤ _ := anon_hvzk_salt_le hnq hg qSign false O hB ha
  have h1 : |pR1 - pT1| ≤ _ := anon_hvzk_salt_le hnq hg qSign true O hB ha
  have hd0 := anonTagMix_diff_eq hnq hg qSign false O hB a
  have hd1 := anonTagMix_diff_eq hnq hg qSign true O hB a
  rw [show pR0 - pR1 - ((n * anonTagSlots qSign T : ℕ) : ℝ) *
        ((Pr[anonDDHOfSalt g qSign T true false O B a] -
            Pr[anonDDHOfSalt g qSign T false false O B a]) -
          (Pr[anonDDHOfSalt g qSign T true true O B a] -
            Pr[anonDDHOfSalt g qSign T false true O B a])) =
      (pR0 - pT0) - (pR1 - pT1) by linarith]
  linarith [abs_sub (pR0 - pT0) (pR1 - pT1)]

end AnonDDHCouple

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
