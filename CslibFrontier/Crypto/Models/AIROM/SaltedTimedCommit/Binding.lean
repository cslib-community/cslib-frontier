/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Salted Timed Commitments: Binding via Wesolowski Adaptive Roots in `BF-ROM` and `AI-ROM`

This module proves that forced-vs-fast opening consistency (binding) of the salted timed
commitment of `CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Defs` reduces exactly to the
Wesolowski adaptive-root experiment `saltedTcRootExperiment`: an accepted fast opening that
disagrees with forced opening must claim a wrong puzzle output `y != eval x t` and carry an
accepted Wesolowski proof for it (`saltedTcRootWin_of_verify_of_ne`).

**Scope disclosure (intermediate reduction steps).** Except for the exact reductions
(`bfrom_saltedTcBind_le_root`, `airom_saltedTcBind_le_root`) and the divisor-hit soundness
results, every theorem assumes a bound on the adaptive-root experiment against bit-fixing oracles
(the random-oracle form of Wesolowski's adaptive root assumption). That assumption is a
computational hardness assumption on the group and is not derived here; for groups of known order
it is false in general (`WesolowskiVDF.forge_of_order_dvd`).

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedTcBind_le_root`, `Cslib.Crypto.AIROM.airom_saltedTcBind_le_root`:
  exact `BF-ROM` and `AI-ROM` reductions from binding to the adaptive-root experiment.
* `Cslib.Crypto.AIROM.bfrom_saltedTcBind_le_of_root_le`: `(P, T)`-`BF-ROM` binding step.
* `Cslib.Crypto.AIROM.airom_saltedTcBind_zero_le_of_root_le`: junk-free pure-ROM (`S = 0`) step.
* `Cslib.Crypto.AIROM.airom_saltedTcBind_le_of_root_le`,
  `Cslib.Crypto.AIROM.airom_saltedTcBind_le_two_of_root_le`,
  `Cslib.Crypto.AIROM.airom_saltedTcBind_balanced_of_root_le`: `(S, T)`-`AI-ROM` steps in the
  exponential (`1 <= P`, `0 < slack`), factor-two, and balanced `P = (S + k) * (T + 1)` regimes.
* `Cslib.Crypto.AIROM.negligible_airom_saltedTcBind_of_root_le`: sharp `Filter.Eventually`
  asymptotic step.
* `Cslib.Crypto.AIROM.saltedTcRootWin_eq_false_of_card_dvd`,
  `Cslib.Crypto.AIROM.saltedTcBindGame_eq_zero_of_card_dvd`: divisor-hit soundness: when every
  challenge is a multiple of `|G|`, no adaptive-root win and no binding break exists.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.PietrzakVDF (eval)
open Cslib.Crypto.Protocols.WesolowskiVDF (prove verify verify_iff)
open scoped NNReal Probability

/-! ### Oracle-Level Reduction -/

section Helpers

private theorem prob_bind_unifFin_tc {γ : Type} (m : ℕ) (f : Fin (m + 1) → ProbComp γ)
    (g : γ → ProbComp Bool) :
    Pr[(OracleComp.query m >>= f) >>= g] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[f c >>= g] := by
  change Pr[ProbComp.unifFin m >>= fun c => f c >>= g] = _
  rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem prob_bind_le_tc {γ : Type} (p : ProbComp γ) (f g : γ → ProbComp Bool)
    (hle : ∀ x, Pr[f x] ≤ Pr[g x]) : Pr[p >>= f] ≤ Pr[p >>= g] := by
  induction p using OracleComp.induction with
  | pure x => exact hle x
  | query_bind m cont ih =>
    change Pr[(OracleComp.query m >>= cont) >>= f] ≤ Pr[(OracleComp.query m >>= cont) >>= g]
    rw [prob_bind_unifFin_tc, prob_bind_unifFin_tc]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)

private theorem prob_pmf_bind_le {α : Type} (μ : PMF α) {k₁ k₂ : α → PMF Bool}
    (hle : ∀ v, (k₁ v true).toReal ≤ (k₂ v true).toReal) :
    ((μ.bind k₁) true).toReal ≤ ((μ.bind k₂) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun v => ?_
  have h := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp (hle v)
  gcongr

end Helpers

section Reduction

variable {Salt G R : Type} [CommGroup G] [DecidableEq G] [AddCommGroup R] [DecidableEq R]

private theorem run_saltedTcBindCheck (chal : R → ℕ) (t : ℕ) (a : Salt)
    (H : SaltedTCDomain Salt G → R) (com : SaltedTCCommitment G R) (op : SaltedTCOpening G R) :
    (saltedTcBindCheck chal t a com op).run (fun q => pure (H q)) =
      pure (saltedTcVerify chal t a H com op &&
        !decide (saltedTcForceOpen t a H com = op.msg)) := by
  simp only [saltedTcBindCheck, run_bind, run_query, pure_bind, run_pure]
  rfl

omit [AddCommGroup R] [DecidableEq R] in
private theorem run_saltedTcRootCheck (chal : R → ℕ) (t : ℕ) (a : Salt)
    (H : SaltedTCDomain Salt G → R) (com : SaltedTCCommitment G R) (op : SaltedTCOpening G R) :
    (saltedTcRootCheck chal t a com op).run (fun q => pure (H q)) =
      pure (saltedTcRootWin chal t a H com op) := by
  simp [saltedTcRootCheck, saltedTcRootWin]

variable [Fintype Salt] [Nonempty Salt]

/-- Pointwise oracle-level reduction: against every fixed oracle `H`, the binding experiment
succeeds at most as often as the adaptive-root experiment. -/
private theorem prob_run_saltedTcBind_le_root (chal : R → ℕ) (t : ℕ)
    (B : SaltedTCBindOnline Salt G R) (H : SaltedTCDomain Salt G → R) :
    Pr[(saltedTcBindExperiment chal t B).run fun q => pure (H q)] ≤
      Pr[(saltedTcRootExperiment chal t B).run fun q => pure (H q)] := by
  simp only [saltedTcBindExperiment, saltedTcRootExperiment, run_bind, run_sample,
    run_saltedTcBindCheck, run_saltedTcRootCheck]
  refine prob_bind_le_tc _ _ _ fun a => prob_bind_le_tc _ _ _ fun z => ?_
  rw [ProbComp.probability_pure, ProbComp.probability_pure]
  cases hb : (saltedTcVerify chal t a H z.1 z.2 && !decide (saltedTcForceOpen t a H z.1 = z.2.msg))
  · positivity
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hb
    rw [saltedTcRootWin_of_verify_of_ne hb.left hb.right]

variable [DecidableEq Salt] [Fintype G] [Fintype R] [Nonempty R]

/-- **Exact `BF-ROM` reduction.** Against every bit-fixing oracle, binding success is at most the
adaptive-root success of the same online adversary. -/
public theorem bfrom_saltedTcBind_le_root {P : ℕ} (chal : R → ℕ) (t : ℕ)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (B : SaltedTCBindOnline Salt G R) :
    (Game.succProbability (bfromGame O (saltedTcBindExperiment chal t) B) : ℝ) ≤
      Game.succProbability (bfromGame O (saltedTcRootExperiment chal t) B) := by
  rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame, bfromGame]
  exact prob_pmf_bind_le O.toPMF fun H => prob_run_saltedTcBind_le_root chal t B H

/-- **Exact `AI-ROM` reduction.** For every `(S, T)`-`AI-ROM` adversary, binding success is at
most adaptive-root success, with no presampling loss. -/
public theorem airom_saltedTcBind_le_root {S : ℕ} (chal : R → ℕ) (t : ℕ)
    (A : SaltedTCBindAdversary Salt G R S) :
    (Game.succProbability (saltedTcBindGame chal t A) : ℝ) ≤
      Game.succProbability (saltedTcRootGame chal t A) := by
  rw [Game.coe_succProbability, Game.coe_succProbability, saltedTcBindGame, saltedTcRootGame,
    airomGame, airomGame]
  exact prob_pmf_bind_le _ fun H => prob_run_saltedTcBind_le_root chal t _ H

end Reduction

/-! ### Concrete `BF-ROM` and `AI-ROM` Binding Steps -/

section Concrete

variable {Salt G R : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [CommGroup G]
  [Fintype G] [DecidableEq G] [AddCommGroup R] [Fintype R] [Nonempty R] [DecidableEq R]

/-- Intermediate reduction step (not a standalone security theorem): `(P, T)`-`BF-ROM` binding
from an assumed adaptive-root bound `hRoot` on the same online adversary. -/
public theorem bfrom_saltedTcBind_le_of_root_le {P : ℕ} (chal : R → ℕ) (t : ℕ)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (B : SaltedTCBindOnline Salt G R) {ε : ℝ}
    (hRoot : (Game.succProbability (bfromGame O (saltedTcRootExperiment chal t) B) : ℝ) ≤ ε) :
    (Game.succProbability (bfromGame O (saltedTcBindExperiment chal t) B) : ℝ) ≤ ε :=
  (bfrom_saltedTcBind_le_root chal t O B).trans hRoot

/-- Intermediate reduction step (not a standalone security theorem): junk-free pure-ROM
(`S = 0`) binding from an assumed adaptive-root bound against bit-fixing oracles with no fixed
points. No `2 ^ (-slack)` or presampling term appears. -/
public theorem airom_saltedTcBind_zero_le_of_root_le (chal : R → ℕ) (t : ℕ)
    (A : SaltedTCBindAdversary Salt G R 0) {ε : ℝ}
    (hRoot : ∀ (O : BitFixingOracle (SaltedTCDomain Salt G) R 0) (σ : BitString 0),
      (Game.succProbability (bfromGame O (saltedTcRootExperiment chal t) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.succProbability (saltedTcBindGame chal t A) : ℝ) ≤ ε := by
  let v₀ : SaltedTCDomain Salt G → R := fun _ => Classical.arbitrary R
  have h := hRoot ⟨∅, Nat.zero_le 0, v₀⟩ fun _ => false
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)] at h
  exact (airom_saltedTcBind_le_root chal t A).trans h

/-- Intermediate reduction step (not a standalone security theorem): `(S, T)`-`AI-ROM` binding in
the exponential presampling regime, valid for every `1 <= P` and `0 < slack`, from an assumed
adaptive-root bound `hRoot` against every `P`-bit-fixing oracle and advice string. -/
public theorem airom_saltedTcBind_le_of_root_le {S T P : ℕ} (chal : R → ℕ) (t : ℕ)
    (A : SaltedTCBindAdversary Salt G R S) (hA : A.IsQueryBounded T) (hP : 1 ≤ P)
    {slack ε : ℝ} (hslack : 0 < slack)
    (hRoot : ∀ (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedTcRootExperiment chal t) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.succProbability (saltedTcBindGame chal t A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) * ε +
        (2 : ℝ) ^ (-slack) :=
  (airom_saltedTcBind_le_root chal t A).trans
    (airom_to_bfrom_search_of_le (saltedTcRootExperiment chal t)
      (fun _ hB => isQueryBounded_saltedTcRootExperiment chal t hB) A hA hP hslack hRoot)

/-- Intermediate reduction step (not a standalone security theorem): `(S, T)`-`AI-ROM` binding in
the factor-two regime `(S + slack) * (T + 1) <= P`, from an assumed adaptive-root bound. -/
public theorem airom_saltedTcBind_le_two_of_root_le {S T P : ℕ} (chal : R → ℕ) (t : ℕ)
    (A : SaltedTCBindAdversary Salt G R S) (hA : A.IsQueryBounded T) {slack ε : ℝ}
    (hslack : 0 < slack) (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hRoot : ∀ (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedTcRootExperiment chal t) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.succProbability (saltedTcBindGame chal t A) : ℝ) ≤ 2 * ε + (2 : ℝ) ^ (-slack) :=
  (airom_saltedTcBind_le_root chal t A).trans
    (airom_to_bfrom_search_two_of_le (saltedTcRootExperiment chal t)
      (fun _ hB => isQueryBounded_saltedTcRootExperiment chal t hB) A hA hslack hregime hRoot)

/-- Intermediate reduction step (not a standalone security theorem): balanced `(S, T)`-`AI-ROM`
binding at the presampling budget `P = (S + k) * (T + 1)` with integer slack `k`, from an assumed
adaptive-root bound at that budget. -/
public theorem airom_saltedTcBind_balanced_of_root_le {S T k : ℕ} (chal : R → ℕ) (t : ℕ)
    (A : SaltedTCBindAdversary Salt G R S) (hA : A.IsQueryBounded T) (hk : 0 < k) {ε : ℝ}
    (hRoot : ∀ (O : BitFixingOracle (SaltedTCDomain Salt G) R ((S + k) * (T + 1)))
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedTcRootExperiment chal t) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.succProbability (saltedTcBindGame chal t A) : ℝ) ≤ 2 * ε + ((2 : ℝ) ^ k)⁻¹ := by
  have h := airom_saltedTcBind_le_two_of_root_le chal t A hA (slack := (k : ℝ))
    (by exact_mod_cast hk) (by push_cast; exact le_rfl) hRoot
  rwa [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h

end Concrete

/-! ### Asymptotic Binding -/

section Asymptotic

variable {Salt G R : ℕ → Type} {S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, AddCommGroup (R n)] [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]

/-- Intermediate reduction step (not a standalone security theorem): sharp asymptotic `AI-ROM`
binding from an assumed `Filter.Eventually` adaptive-root bound `hRoot` by a negligible `eps` at
the budget `P n = (S n + n + 1) * (T n + 1)`. No growth condition on `S`, `T`, `|Salt n|`, or
`|G n|` is needed beyond `hRoot`. -/
public theorem negligible_airom_saltedTcBind_of_root_le (chal : ∀ n, R n → ℕ) (t : ℕ → ℕ)
    {eps : ℕ → ℝ≥0} (hEps : Negligible eps)
    (A : ∀ n, SaltedTCBindAdversary (Salt n) (G n) (R n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hRoot : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedTCDomain (Salt n) (G n)) (R n) ((S n + (n + 1)) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedTcRootExperiment (chal n) (t n)) ((A n).online σ)) ≤ eps n) :
    Negligible fun n => Game.succProbability (saltedTcBindGame (chal n) (t n) (A n)) := by
  have hB : Negligible fun n => 2 * eps n + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
    negligible
  refine negligible_of_eventually_le hB ?_
  filter_upwards [hA, hRoot] with n hAn hRootn
  have h := airom_saltedTcBind_balanced_of_root_le (chal n) (t n) (A n) hAn (k := n + 1)
    (Nat.succ_pos n) fun O σ => NNReal.coe_le_coe.mpr (hRootn O σ)
  exact_mod_cast h

end Asymptotic

/-! ### Divisor-Hit Soundness -/

section DivisorHit

variable {Salt G R : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Divisor-hit soundness.** If every oracle-derived challenge is a multiple of `|G|`, then no
adaptive-root win exists: an accepted proof forces `y = eval x t`. -/
public theorem saltedTcRootWin_eq_false_of_card_dvd {chal : R → ℕ}
    (hdvd : ∀ r, Fintype.card G ∣ chal r) (t : ℕ) (a : Salt) (H : SaltedTCDomain Salt G → R)
    (com : SaltedTCCommitment G R) (op : SaltedTCOpening G R) :
    saltedTcRootWin chal t a H com op = false := by
  rw [saltedTcRootWin, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
    not_not]
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hver⟩ := hcon
  obtain ⟨c, hc⟩ := hdvd (H (a, .chal, com.point, op.out))
  have hone : (op.proof * (prove com.point t (chal (H (a, .chal, com.point, op.out))))⁻¹) ^
      chal (H (a, .chal, com.point, op.out)) = 1 := by
    rw [hc, pow_mul, pow_card_eq_one, one_pow]
  rw [verify_iff.mp hver, mul_inv_eq_one] at hone
  exact hne hone

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [AddCommGroup R] [Fintype R]
  [Nonempty R] [DecidableEq R]

omit [AddCommGroup R] [DecidableEq R] in
/-- **Divisor-hit adaptive-root soundness in `BF-ROM`.** If every oracle-derived challenge is a
multiple of `|G|`, the adaptive-root experiment never succeeds against any oracle distribution. -/
public theorem bfrom_saltedTcRoot_eq_zero_of_card_dvd {P : ℕ} {chal : R → ℕ}
    (hdvd : ∀ r, Fintype.card G ∣ chal r) (t : ℕ)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (B : SaltedTCBindOnline Salt G R) :
    Game.succProbability (bfromGame O (saltedTcRootExperiment chal t) B) = 0 := by
  have h : (Game.succProbability (bfromGame O (saltedTcRootExperiment chal t) B) : ℝ) = 0 := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_eq_zero fun H _ => ?_
    simp [saltedTcRootExperiment, run_saltedTcRootCheck,
      saltedTcRootWin_eq_false_of_card_dvd hdvd]
  exact_mod_cast h

/-- **Divisor-hit binding.** If every oracle-derived challenge is a multiple of `|G|`, then every
`(S, T)`-`AI-ROM` adversary breaks binding with probability `0`, unconditionally. -/
public theorem saltedTcBindGame_eq_zero_of_card_dvd {S : ℕ} {chal : R → ℕ}
    (hdvd : ∀ r, Fintype.card G ∣ chal r) (t : ℕ) (A : SaltedTCBindAdversary Salt G R S) :
    Game.succProbability (saltedTcBindGame chal t A) = 0 := by
  have hroot : (Game.succProbability (saltedTcRootGame chal t A) : ℝ) = 0 := by
    rw [Game.coe_succProbability, saltedTcRootGame, airomGame, Probability.PMF.bind_apply_toReal]
    refine Finset.sum_eq_zero fun H _ => ?_
    simp [saltedTcRootExperiment, run_saltedTcRootCheck,
      saltedTcRootWin_eq_false_of_card_dvd hdvd]
  have h := airom_saltedTcBind_le_root chal t A
  rw [hroot] at h
  exact_mod_cast le_antisymm h (NNReal.coe_nonneg _)

end DivisorHit

end Cslib.Crypto.AIROM
