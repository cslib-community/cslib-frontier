/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimHop
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Collision Bound for the Salted FROST Real-to-Sim Hop

Bounds the probability that a simulated signing session collides with an already cached
binding-factor or challenge entry on salt `a` by `q * (q * (T + |Party| + 1)) / |F|`: resampling
the response scalar `z_i` of an honest signer `i` in `quorum \ I` moves the session's commitment
list and group commitment injectively, so at most `tableCard tbl` values of `z_i` collide.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.prob_frostSlice_le_sim_add_bad`: bounds the real forgery
  probability on salt `a` by the unflagged simulated win probability plus
  `q * (q * (T + |Party| + 1)) / |F|`.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.Probability Cslib.Probability.PMF Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal ENNReal

/-- Resampling coordinate `iStar` of a uniform `z`: if at most `K` values of that coordinate make
`bad` true, and `rest z` puts at most `B` mass on `y` whenever `bad z` is false, the whole draw
puts at most `K / |F| + B` mass on `y`. -/
private theorem bind_uniform_bad_le {F Party β : Type} [Fintype F] [Nonempty F]
    [Fintype Party] [DecidableEq Party] (iStar : Party) {K : ℕ}
    (bad : (Party → F) → Bool)
    (hK : ∀ z0, (Finset.univ.filter fun v : F => bad (Function.update z0 iStar v) = true).card ≤ K)
    (bot : β) (rest : (Party → F) → PMF β) (y : β) {B : ℝ≥0∞}
    (hrest : ∀ z, bad z = false → rest z y ≤ B) :
    ((PMF.uniformOfFintype (Party → F)).bind fun z => if bad z then PMF.pure bot else rest z) y ≤
      (K : ℝ≥0∞) / Fintype.card F + B := by
  classical
  rw [← uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => iStar) fun _ _ => rfl]
  refine bind_apply_le_on_support _ fun z0 _ => ?_
  rw [PMF.bind_apply, div_eq_mul_inv]
  refine (tsum_mul_le_card_mul_add _ (fun v => (PMF.uniformOfFintype_apply v).le)
    (Finset.univ.filter fun v : F => bad (Function.update z0 iStar v) = true) fun v => ?_).trans
    (add_le_add (mul_le_mul_left (Nat.cast_le.mpr (hK z0)) _) le_rfl)
  cases hv : bad (Function.update z0 iStar v)
  · simpa [hv] using hrest _ hv
  · simp only [hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (PMF.coe_le_one _ _).trans le_self_add

section RealSim

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-! ### Collision Cardinality Bound -/

private theorem card_sessionBad_le {F Party G M : Type}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [Fintype G] [Fintype M]
    (params : Shamir.Params F Party) (I : Finset Party)
    {g : G} (hg : g ≠ 0) (tbl : FrostTable Party G M F) (quorum : Finset Party)
    (pk : G) (m : M) (vk : Party → G) (corruptCommits : Party → CommitPair G)
    (c : F) (rho e : Party → F) {iStar : Party} (hiQ : iStar ∈ quorum) (hiI : iStar ∉ I)
    (z0 : Party → F) :
    let commitsOf (v : F) := mergeCommits I
      (fun i =>
        let z := Function.update z0 iStar v
        ⟨z i • g - rho i • (e i • g) - (c * shamirWeight params quorum i) • vk i, e i • g⟩)
      corruptCommits
    (Finset.univ.filter fun v : F =>
      sessionBad tbl quorum pk m (toCommitList quorum (commitsOf v))
        (groupCommit quorum (commitsOf v) rho) = true).card ≤ tableCard tbl := by
  classical
  intro commitsOf
  have hB_inj : Function.Injective fun v : F => toCommitList quorum (commitsOf v) := fun _ _ h =>
    smul_left_injective F hg (by
      simpa [toCommitList, hiQ, commitsOf, mergeCommits, hiI] using
        congrArg (Option.map CommitPair.D) (congrFun h iStar))
  have hR_inj : Function.Injective fun v : F => groupCommit quorum (commitsOf v) rho :=
    fun v1 v2 h => by
    simp only [groupCommit] at h
    rw [← Finset.add_sum_erase _ _ hiQ, ← Finset.add_sum_erase _ _ hiQ,
      Finset.sum_congr rfl fun j hj => show boundCommit (commitsOf v1 j) (rho j) =
        boundCommit (commitsOf v2 j) (rho j) by
        simp only [commitsOf, mergeCommits, Function.update_of_ne (Finset.mem_erase.mp hj).1]] at h
    exact smul_left_injective F hg (by
      simpa [boundCommit, commitsOf, mergeCommits, hiI] using add_right_cancel h)
  let key (v : F) : FrostROInput Party G M :=
    if h : ∃ i ∈ quorum, (tbl (.rho i m (toCommitList quorum (commitsOf v)))).isSome then
      .rho h.choose m (toCommitList quorum (commitsOf v))
    else .sig pk (groupCommit quorum (commitsOf v) rho) m
  rw [tableCard]
  refine Finset.card_le_card_of_injOn key (fun v hv => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, key] at hv ⊢
      split_ifs with h <;> first | exact (Exists.choose_spec h).2 | simpa [sessionBad, h] using hv)
    fun _ _ _ _ heq => by
      simp only [key] at heq
      split_ifs at heq
      · exact match FrostROInput.rho.inj heq with | ⟨_, _, hB⟩ => hB_inj hB
      · exact match FrostROInput.sig.inj heq with | ⟨_, hR, _⟩ => hR_inj hR

private theorem prob_simBadLoop_bad_le
    (params : Shamir.Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    {g : G} (hg : g ≠ 0) (pk : G) (C : Fin (params.threshold + 1) → G) (cs : I → F)
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F) {T : ℕ}
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (reply : Option (FrostSignReply Party G F State))
      (tbl : FrostTable Party G M F),
      frostSimBadLoop params I g pk C cs a H0 Badv rem log reply tbl (false, true) ≤
        ((rem * (tableCard tbl + rem * (T + Fintype.card Party + 1)) : ℕ) : ℝ≥0∞) /
          Fintype.card F
  | rem, log, reply, tbl => by
    rw [frostSimBadLoop]
    refine bind_apply_le_on_support _ fun ⟨resp, tbl1⟩ hmem => ?_
    have hcard := tableCard_le_of_mem_support_runWith_lazyReal a H0 (hB _) hmem
    cases resp with
    | forge => simp
    | sign quorum m cc _ =>
      cases rem with
      | zero => simp
      | succ rem' =>
        by_cases hauth : params.threshold + 1 ≤ quorum.card
        · obtain ⟨iStar, hiQ, hiI⟩ := Finset.not_subset.mp fun hsub => not_lt_of_ge
            (Finset.card_le_card hsub) (lt_of_le_of_lt hI (Nat.lt_of_succ_le hauth))
          simp only [hauth, ↓reduceIte]
          refine bind_apply_le_on_support _ fun c _ => bind_apply_le_on_support _ fun rho _ =>
            bind_apply_le_on_support _ fun e _ => ?_
          refine (bind_uniform_bad_le iStar (K := tableCard tbl1) _ (fun z0 => ?_) _ _ _
            (B := ((rem' * (tableCard tbl1 + Fintype.card Party + 1 +
              rem' * (T + Fintype.card Party + 1)) : ℕ) : ℝ≥0∞) / Fintype.card F)
            fun _ _ => (prob_simBadLoop_bad_le params I hI hg pk C cs a H0 hB rem' _ _ _).trans
              (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _
                (Nat.add_le_add_right (tableCard_writeSession_le _ _ _ _ _ _ _ _) _))) _)).trans ?_
          · exact card_sessionBad_le params I hg tbl1 quorum pk m _ cc c rho e hiQ hiI z0
          · rw [ENNReal.div_add_div_same, ← Nat.cast_add]
            exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by
              nlinarith [Nat.mul_le_mul_left rem' hcard])) _
        · simp [hauth]

/-- **Real-to-Sim Hop for Salted FROST**: on any fixed `(sk, r, a, H0)`, the single-round
sequential `EUF-CMA` win probability over a uniform salt-`a` oracle slice is at most the unflagged
trapdoor-free simulated win probability plus `q * (q * (T + |Party| + 1)) / |F|`. -/
public theorem prob_frostSlice_le_sim_add_bad {q T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    {g : G} (hg : g ≠ 0) (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (Fintype.card (FrostROInput Party G M → F) : ℝ)⁻¹ *
        ∑ h : FrostROInput Party G M → F,
          Pr[(frostLoop params I g sk r a (Finset.univ : Finset Party).toList
              Badv q [] none).run fun x => pure (plantFrostSlice a H0 h x)] ≤
      (frostSimBadLoop params I g (sk • g) (Shamir.Feldman.commit params g r sk)
        (fun i => Shamir.share params r sk i.val) a H0 Badv q [] none
        (fun _ => none) (true, false)).toReal +
      ((q * (q * (T + Fintype.card Party + 1))) : ℝ) / (Fintype.card F : ℝ) := by
  let ps := (Finset.univ : Finset Party).toList
  let t0 : FrostTable Party G M F := fun _ => none
  have hlazy := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (runWith_lazyReal_eq_uniform a H0 (frostLoop params I g sk r a ps Badv q [] none) t0)
  simp_rw [show ∀ h : FrostROInput Party G M → F, mergeFrostTable t0 h = h from fun _ => rfl,
    bind_apply_toReal, uniformOfFintype_apply_toReal, ← Finset.mul_sum] at hlazy
  rw [← hlazy]
  have hle := (realBadLoop_eq_simBadLoop params I g sk r a H0 ps (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)) Badv q [] none t0) ▸
    realLoop_le_realBadLoop params I g sk r a H0 ps Badv q [] none t0
  have hr := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (by exact_mod_cast Fintype.card_ne_zero (α := F)))
    (prob_simBadLoop_bad_le params I hI hg (sk • g) (Shamir.Feldman.commit params g r sk)
      (fun i => Shamir.share params r sk i.val) a H0 hB q [] none t0)
  simp only [show tableCard t0 = 0 by simp [tableCard, t0], zero_add, ENNReal.toReal_div,
    ENNReal.toReal_natCast] at hr
  push_cast at hr
  ennreal_to_real at hle
  linarith

end RealSim

end Cslib.Crypto.AIROM.SaltedFROST.Internal
