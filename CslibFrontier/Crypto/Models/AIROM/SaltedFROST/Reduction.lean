/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.TargetGames
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.ReductionAux
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimBad
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimLink
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimSpec
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.ZeroQuery
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `(P, T)`-`BF-ROM` Reductions for Salted FROST

Combines the Real-to-Sim hop (`prob_frostSlice_le_sim_add_bad`), the simulator-to-counting links
(`prob_simBadLoop_le_countingUniform`, `prob_frostKoaSlice_le_countingUniform`), and the shared
generic step `Internal.bfrom_fork_sqrt_le` (good-salt decoupling with per-`(a, H0)` square-root
bounds generalizing `bfrom_frost_salt_split_le`, Shamir-share reparameterisation, the forking
lemma `Cslib.OracleComp.toReal_le_add_sqrt_fork_of_le`, and Jensen's inequality for `Real.sqrt`)
to prove `bfrom_frost_le` and `bfrom_frostKoa_le` (handling `T = 0` unconditionally via
`ZeroQuery.lean`).
-/

namespace Cslib.Crypto.AIROM.SaltedFROST

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.AIROM.SaltedFROST.Internal
open scoped NNReal ENNReal Probability

/-! ### `BF-ROM` Reductions -/

section BFROM

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- `frostDLogGame` (for `T > 0`) is the average of `Internal.forkExtractGame`. -/
private theorem frostDLogGame_eq_forkExtract {P q T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    frostDLogGame params I J hIJ g q T O Badv =
      (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H0 => (PMF.uniformOfFintype (J → F)).bind fun σ_J =>
          Internal.forkExtractGame g ((sk : F) • g)
            (coinLaw (frostSimProg params I J hIJ g ((sk : F) • g) a H0 σ_J q Badv))
            ((q + 1) * T + 1)
            fun ω => fixCoins (frostSimProg params I J hIJ g ((sk : F) • g) a H0 σ_J q Badv) ω := by
  rw [frostDLogGame]
  split_ifs
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun H0 => congrArg (PMF.bind _) (funext fun σ_J =>
      congrArg (PMF.bind _) (funext fun ω => congrArg (PMF.bind _) (funext fun h =>
        congrArg (PMF.bind _) (funext fun h' => ?_)))))))
  split
  all_goals next heq => rw [heq]

/-- `frostKoaDLogGame` (for `T > 0`) is the average of `Internal.forkExtractGame`. -/
private theorem frostKoaDLogGame_eq_forkExtract {P T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (Badv : SaltedFrostKoaOnline F Party G Salt M params I) :
    frostKoaDLogGame params I J hIJ g T O Badv =
      (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H0 => (PMF.uniformOfFintype (J → F)).bind fun σ_J =>
          Internal.forkExtractGame g ((sk : F) • g)
            (coinLaw (frostKoaSimProg params I J hIJ g ((sk : F) • g) a H0 σ_J Badv)) (T + 1)
            fun ω =>
              fixCoins (frostKoaSimProg params I J hIJ g ((sk : F) • g) a H0 σ_J Badv) ω := by
  rw [frostKoaDLogGame]
  split_ifs
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun H0 => congrArg (PMF.bind _) (funext fun σ_J =>
      congrArg (PMF.bind _) (funext fun ω => congrArg (PMF.bind _) (funext fun h =>
        congrArg (PMF.bind _) (funext fun h' => ?_)))))))
  split
  all_goals next heq => rw [heq]

/-- **Concrete `(P, T)`-`BF-ROM` Adaptive `EUF-CMA` Bound for Salted FROST.**
When `T = 0`, gives the unconditional bound `P / |Salt| + 1 / |F|` (no discrete-log term).
When `T >= 1`, gives `P / |Salt| + q * (q * (T + |Party| + 1)) / |F| + Q / |F| +
sqrt(Q * Pr[frostDLogGame])` with `Q = (q + 1) * T + 1`. -/
public theorem bfrom_frost_le {P q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (frostExp params I g q) Badv) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        if T = 0 then 1 / (Fintype.card F : ℝ)
        else
          let Q : ℕ := (q + 1) * T + 1
          ((q * (q * (T + Fintype.card Party + 1))) : ℝ) / (Fintype.card F : ℝ) +
            (Q : ℝ) / (Fintype.card F : ℝ) +
            Real.sqrt ((Q : ℝ) *
              (Game.succProbability (frostDLogGame params I J hIJ g q T O Badv) : ℝ)) := by
  by_cases hT0 : T = 0
  · subst hT0
    simpa only [↓reduceIte] using bfrom_frost_zero_le params I hg O hB
  have hI : I.card ≤ params.threshold := hJ ▸ Finset.card_le_card hIJ
  simp only [hT0, ↓reduceIte]
  rw [Game.coe_succProbability, Game.coe_succProbability]
  have h := Internal.bfrom_fork_sqrt_le O
    (fun (sk : Fˣ) r a =>
      frostLoop params I g (sk : F) r a (Finset.univ : Finset Party).toList Badv q [] none)
    (fun (sk : Fˣ) r (l : J) => Shamir.share params r (sk : F) l.val)
    (fun sk => Shamir.uniformOfFintype_map_restrict_share params J hJ.le (sk : F))
    _ (frostDLogGame_eq_forkExtract (Nat.pos_of_ne_zero hT0) params I J hIJ g O Badv (q := q))
    (c := ((q * (q * (T + Fintype.card Party + 1))) : ℝ) / (Fintype.card F : ℝ) +
      (((q + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (Q := (((q + 1) * T + 1 : ℕ) : ℝ)) (by positivity) (Nat.cast_nonneg _)
    fun sk r a H0 => by
      rw [Probability.PMF.bind_apply_toReal]
      simp only [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
      have hacc := prob_simBadLoop_le_countingUniform params I J hIJ g ((sk : F) • g) a H0
        (fun l : J => Shamir.share params r (sk : F) l.val) (q := q) hB
      rw [Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g hJ.ge (sk : F) r] at hacc
      have hfk := Internal.toReal_le_fork_extract g ((sk : F) • g) _ _
        (fun ω => isQueryBounded_fixCoins
          (isQueryBounded_frostSimProg params I J hIJ g _ a H0 _ hB) ω)
        (fun ω h _ _ _ _ _ heq => frostSimProg_spec 0 params I J hIJ g _ a H0 _ Badv ω h heq)
        hacc
      linarith [prob_frostSlice_le_sim_add_bad params I hI hg sk r a H0 hB (q := q)]
  refine le_of_le_of_eq h ?_
  push_cast
  ring

/-- **Concrete `(P, T)`-`BF-ROM` Key-Only (`EUF-KOA`) Bound for Salted FROST.**
When `T = 0`, gives `P / |Salt| + 1 / |F|`. When `T >= 1`, gives
`P / |Salt| + (T + 1) / |F| + sqrt((T + 1) * Pr[frostKoaDLogGame])` (zero signing-simulation
loss). -/
public theorem bfrom_frostKoa_le {P T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    {Badv : SaltedFrostKoaOnline F Party G Salt M params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (frostKoaExp params I g) Badv) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        if T = 0 then 1 / (Fintype.card F : ℝ)
        else
          ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            Real.sqrt (((T + 1 : ℕ) : ℝ) *
              (Game.succProbability (frostKoaDLogGame params I J hIJ g T O Badv) : ℝ)) := by
  by_cases hT0 : T = 0
  · subst hT0
    simpa only [↓reduceIte] using bfrom_frostKoa_zero_le params I hg O hB
  simp only [hT0, ↓reduceIte]
  rw [Game.coe_succProbability, Game.coe_succProbability]
  have h := Internal.bfrom_fork_sqrt_le O
    (fun (sk : Fˣ) r a => do
      let C := Shamir.Feldman.commit params g r (sk : F)
      let cs : I → F := fun i => Shamir.share params r (sk : F) i.val
      let (m, sig) ← Badv ⟨C, cs, a⟩
      let c ← ProbOracleComp.query (a, FrostROInput.sig ((sk : F) • g) sig.R m)
      return decide (sig.salt = a ∧ sig.z • g = sig.R + c • ((sk : F) • g)))
    (fun (sk : Fˣ) r (l : J) => Shamir.share params r (sk : F) l.val)
    (fun sk => Shamir.uniformOfFintype_map_restrict_share params J hJ.le (sk : F))
    _ (frostKoaDLogGame_eq_forkExtract (Nat.pos_of_ne_zero hT0) params I J hIJ g O Badv)
    (c := ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) (Q := ((T + 1 : ℕ) : ℝ)) (by positivity)
    (Nat.cast_nonneg _) fun sk r a H0 => by
      have hacc := prob_frostKoaSlice_le_countingUniform params I J hIJ g ((sk : F) • g) a H0
        (fun l : J => Shamir.share params r (sk : F) l.val) hB
      rw [Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g hJ.ge (sk : F) r] at hacc
      exact Internal.toReal_le_fork_extract g ((sk : F) • g) _ _
        (fun ω => isQueryBounded_fixCoins
          (isQueryBounded_frostKoaSimProg params I J hIJ g _ a H0 _ hB) ω)
        (fun ω h _ _ _ _ _ heq => frostKoaSimProg_spec 0 params I J hIJ g _ a H0 _ Badv ω h heq)
        hacc
  refine le_of_le_of_eq h ?_
  ring

end BFROM

end Cslib.Crypto.AIROM.SaltedFROST
