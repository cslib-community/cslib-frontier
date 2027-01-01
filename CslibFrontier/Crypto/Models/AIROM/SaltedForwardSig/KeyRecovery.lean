/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.BFROM
import CslibFrontier.Probability.PMF.Expect

/-!
# Salted Symmetric Forward-Secure Signatures (MACs): Epoch-Key Forward Secrecy

This module proves epoch-key forward secrecy under state compromise for the symmetric (secret-key /
MAC-style, verified under the past epoch secret key `sk_i`) forward-secure signature scheme: after
learning the salt, the honest epoch tags/signatures of `L` epochs, and the current key `sk_L`, no
adversary recovers any past epoch key `sk_i` (`i < L`) except with small probability. The proof
reduces key recovery to past-epoch symmetric forgery: a recovered key signs a fresh message with
one extra oracle query.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedForwardSig.fsAltMsg`: a message different from a given one.
* `Cslib.Crypto.AIROM.SaltedForwardSig.fsForgeFromKey`, `fsKeyToForge`: the forger built from a
  key-recovery adversary.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.prob_fsKeyExp_le_fsForgeExp`: key recovery implies
  symmetric past-epoch forgery against every oracle distribution.
* `Cslib.Crypto.AIROM.SaltedForwardSig.bfrom_fsKey_le`: concrete `(P, T)`-`BF-ROM` bound
  `L * P / (|Salt| * |K|) + L * (T + L + 2) / |K|`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.rom_fsKey_le`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsKey_zero_advice_le`: junk-free pure-`ROM` and
  `S = 0` `AI-ROM` bounds `L * (T + L + 2) / |K|`.
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K E M : Type}

/-- A message different from `m`. -/
@[expose] public noncomputable def fsAltMsg [Nontrivial M] (m : M) : M :=
  Classical.choose (exists_ne m)

/-- `fsAltMsg m` differs from `m`. -/
public theorem fsAltMsg_ne [Nontrivial M] (m : M) : fsAltMsg m ≠ m :=
  Classical.choose_spec (exists_ne m)

/-- Turn a key guess `(i, k)` into a forgery: sign the fresh message `fsAltMsg (msg i)` with `k`
for epoch `i`. -/
@[expose] public noncomputable def fsForgeFromKey [Nontrivial M] (a : Salt) {L : ℕ}
    (ep : Fin L → E) (msg : Fin L → M) :
    Option (Fin L × K) →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × M × K))
  | none => pure none
  | some (i, k) => do
    let s ← ProbOracleComp.query (a, tagSign (ep i) k (fsAltMsg (msg i)))
    pure (some (i, fsAltMsg (msg i), s))

/-- Forger obtained from a key-recovery adversary with one extra oracle query. -/
@[expose] public noncomputable def fsKeyToForge [Nontrivial M] {L : ℕ} (ep : Fin L → E)
    (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K))) :
    FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × M × K))
  | (a, sigs, skL) => B (a, sigs, skL) >>= fsForgeFromKey a ep msg

/-- `fsKeyToForge` adds at most one oracle query. -/
public theorem isQueryBounded_fsKeyToForge [Nontrivial M] {L T : ℕ} (ep : Fin L → E)
    (msg : Fin L → M)
    {B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K))}
    (hB : ∀ c, (B c).IsQueryBounded T) : ∀ c, (fsKeyToForge ep msg B c).IsQueryBounded (T + 1)
  | (a, sigs, skL) => (hB (a, sigs, skL)).bind fun out => by
    rcases out with _ | ⟨i, k⟩
    · exact .pure _ 1
    · exact (IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

/-- Monotonicity of success probabilities under a common finite first stage. -/
public theorem prob_bind_mono {α : Type} [Finite α] (p : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ v, Pr[f v] ≤ Pr[g v]) : Pr[p >>= f] ≤ Pr[p >>= g] := by
  have := Fintype.ofFinite α
  rw [ProbComp.probability_bind, ProbComp.probability_bind]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) ENNReal.toReal_nonneg

private theorem prob_fsKeyCheck_le [DecidableEq K] [DecidableEq M] [Nontrivial M] (a : Salt)
    {L : ℕ} (ep : Fin L → E) (msg : Fin L → M) (H : FSDomain Salt K E M → K)
    (keys : Fin (L + 1) → K) (out : Option (Fin L × K)) :
    Pr[(pure (fsKeyCheck keys out) : ProbComp Bool)] ≤
      Pr[(fsForgeFromKey a ep msg out >>= fsVerifyM a ep msg keys).run fun q => pure (H q)] := by
  rcases out with _ | ⟨i, k⟩
  · simp [fsKeyCheck]
  · by_cases hk : keys i.castSucc = k
    · simp [fsKeyCheck, fsForgeFromKey, fsVerifyM, hk, fsAltMsg_ne, run_bind, run_query]
    · simp only [fsKeyCheck, hk, decide_false, ProbComp.probability_pure, Bool.false_eq_true,
        ↓reduceIte]
      exact ENNReal.toReal_nonneg

/-- **Key recovery implies symmetric forgery.** Against every oracle distribution, the key-recovery
success probability of `B` is at most the past-epoch symmetric forgery success probability of
`fsKeyToForge ep msg B`. -/
public theorem prob_fsKeyExp_le_fsForgeExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [DecidableEq K] [Finite E] [Finite M] [DecidableEq M] [Nontrivial M] {L : ℕ}
    (μ : PMF (FSDomain Salt K E M → K)) (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K))) :
    (Game.succProbability (evalAgainstOracle μ (fsKeyExp ep msg B)) : ℝ) ≤
      (Game.succProbability (evalAgainstOracle μ (fsForgeExp ep msg (fsKeyToForge ep msg B))) :
        ℝ) := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite M
  rw [Game.coe_succProbability, Game.coe_succProbability, evalAgainstOracle, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [fsKeyExp, fsForgeExp, fsKeyToForge, run_bind, run_sample, run_fsChainM, pure_bind,
    bind_assoc, run_pure]
  exact prob_bind_mono _ _ _ fun a => prob_bind_mono _ _ _ fun sk =>
    prob_bind_mono _ _ _ fun out => by
      simpa only [run_bind] using prob_fsKeyCheck_le a ep msg H (fsKeys H a sk ep) out

section Bounds

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Nontrivial M]

/-- **BF-ROM Epoch-Key Forward Secrecy.** Against any `P`-bit-fixing oracle, every `T`-query
adversary that sees the salt, the honest symmetric tags/signatures of `L` epochs, and the
compromised key `sk_L` recovers some past epoch key with probability at most
`L * P / (|Salt| * |K|) + L * (T + L + 2) / |K|`. -/
public theorem bfrom_fsKey_le {P L T : ℕ} (O : BitFixingOracle (FSDomain Salt K E M) K P)
    (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (fsKeyExp ep msg) B) : ℝ) ≤
      ((L * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((L * (T + L + 2) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have h := bfrom_fsForge_le O ep msg (fsKeyToForge ep msg B)
    (isQueryBounded_fsKeyToForge ep msg hB)
  rw [show T + 1 + L + 1 = T + L + 2 by omega] at h
  exact (prob_fsKeyExp_le_fsForgeExp O.toPMF ep msg B).trans h

/-- **Pure-ROM Epoch-Key Forward Secrecy.** Junk-free bound `L * (T + L + 2) / |K|`. -/
public theorem rom_fsKey_le {L T : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (evalAgainstOracle (uniformOracle (FSDomain Salt K E M) K)
        (fsKeyExp ep msg B)) : ℝ) ≤
      ((L * (T + L + 2) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have h := rom_fsForge_le ep msg (fsKeyToForge ep msg B) (isQueryBounded_fsKeyToForge ep msg hB)
  rw [show T + 1 + L + 1 = T + L + 2 by omega] at h
  exact (prob_fsKeyExp_le_fsForgeExp _ ep msg B).trans h

/-- **Zero-Advice (`S = 0`) `AI-ROM` Epoch-Key Forward Secrecy.** Junk-free bound without `P` or
`slack`, reduced via `airomGame_zero_advice_eq_bfromGame`. -/
public theorem airom_fsKey_zero_advice_le {L T : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (A : AIROMAdversary (FSDomain Salt K E M) K 0 (FSView Salt K L) (Option (Fin L × K)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (fsKeyGame ep msg A) : ℝ) ≤
      ((L * (T + L + 2) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let v₀ : FSDomain Salt K E M → K := fun _ => Classical.choice ‹Nonempty K›
  rw [fsKeyGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add, Nat.mul_zero] using
    bfrom_fsKey_le (P := 0) ⟨∅, le_rfl, v₀⟩ ep msg (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0)

end Bounds

end Cslib.Crypto.AIROM.SaltedForwardSig
