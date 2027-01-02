/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.Transport
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Split

/-!
# Salted Symmetric Forward-Secure Signatures (MACs): Epoch-Key Forward Secrecy

This module proves epoch-key forward secrecy under state compromise for the symmetric (secret-key /
MAC-style, verified under the past epoch secret key `sk_i`) forward-secure signature scheme: after
learning the salt, the honest epoch tags/signatures of `L` epochs, and the current key `sk_L`, no
adversary recovers any past epoch key `sk_i` (`i < L`) except with small probability, for every
message type `M` (including `|M| <= 1`). The proof embeds `M` into `Sum Bool M` (lifting the
bit-fixing oracle and the adversary along the domain embedding) and reduces key recovery to
past-epoch symmetric forgery there: a recovered key signs the fresh message `Sum.inl false` with
one extra oracle query.

## Main results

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

/-! ### Embedding `M` into `Sum Bool M` -/

/-- Decidable equality on the `Bool ⊕ M` oracle domain (beyond the default instance-search size). -/
private instance [DecidableEq Salt] [DecidableEq K] [DecidableEq E] [DecidableEq M] :
    DecidableEq (FSDomain Salt K E (Bool ⊕ M)) :=
  instDecidableEqProd

/-- Embed the oracle domain over `M` into the domain over `Bool ⊕ M` (messages `m ↦ Sum.inr m`). -/
private def fsEmbed : FSDomain Salt K E M → FSDomain Salt K E (Bool ⊕ M)
  | (a, Sum.inl t) => (a, Sum.inl t)
  | (a, Sum.inr (k, e, m)) => (a, Sum.inr (k, e, Sum.inr m))

private theorem fsEmbed_injective :
    Function.Injective (fsEmbed : FSDomain Salt K E M → FSDomain Salt K E (Bool ⊕ M)) := by
  rintro ⟨a, t | ⟨k, e, m⟩⟩ ⟨a', t' | ⟨k', e', m'⟩⟩ h <;> simp_all [fsEmbed]

/-- Lift a bit-fixing oracle along `fsEmbed`: fix the image coordinates and leave the
fresh-message coordinates uniform. -/
private noncomputable def fsLiftOracle [Nonempty K] {P : ℕ}
    (O : BitFixingOracle (FSDomain Salt K E M) K P) :
    BitFixingOracle (FSDomain Salt K E (Bool ⊕ M)) K P where
  fixed := O.fixed.map ⟨fsEmbed, fsEmbed_injective⟩
  card_le := (Finset.card_map _).trans_le O.card_le
  vals := Function.extend fsEmbed O.vals fun _ => Classical.choice ‹Nonempty K›

private theorem toPMF_map_fsLiftOracle [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] {P : ℕ}
    (O : BitFixingOracle (FSDomain Salt K E M) K P) :
    (fsLiftOracle O).toPMF.map (fun H' q => H' (fsEmbed q)) = O.toPMF := by
  rw [BitFixingOracle.toPMF_eq_pi, BitFixingOracle.toPMF_eq_pi,
    Probability.PMF.pi_map_comp_injective _ fsEmbed_injective]
  refine congrArg Probability.PMF.pi (funext fun q => ?_)
  simp [fsLiftOracle, fsEmbed_injective.extend_apply]

/-- Lift an adversary along `fsEmbed` by reindexing its oracle queries. -/
private noncomputable def fsLiftAdv {α : Type} {L : ℕ}
    (B : FSView Salt K L → ProbOracleComp (fun _ : FSDomain Salt K E M => K) α) :
    FSView Salt K L → ProbOracleComp (fun _ : FSDomain Salt K E (Bool ⊕ M) => K) α :=
  fun c => ProbOracleComp.simulate (fun q => ProbOracleComp.query (fsEmbed q)) (B c)

private theorem run_fsLiftAdv {α : Type} {L : ℕ}
    (B : FSView Salt K L → ProbOracleComp (fun _ : FSDomain Salt K E M => K) α)
    (H' : FSDomain Salt K E (Bool ⊕ M) → K) (c : FSView Salt K L) :
    (fsLiftAdv B c).run (fun q => pure (H' q)) = (B c).run fun q => pure (H' (fsEmbed q)) := by
  simp [fsLiftAdv]

/-- Evaluating the key-recovery experiment against `μ` equals evaluating the lifted experiment
on `Bool ⊕ M` against any `μ'` whose pullback along `fsEmbed` is `μ`. -/
private theorem evalAgainstOracle_fsKeyExp_lift [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [DecidableEq K] {L : ℕ} (μ : PMF (FSDomain Salt K E M → K))
    (μ' : PMF (FSDomain Salt K E (Bool ⊕ M) → K))
    (hμ : μ'.map (fun H' q => H' (fsEmbed q)) = μ) (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K))) :
    evalAgainstOracle μ (fsKeyExp ep msg B) =
      evalAgainstOracle μ' (fsKeyExp ep (Sum.inr ∘ msg) (fsLiftAdv B)) := by
  rw [← hμ, evalAgainstOracle, evalAgainstOracle, PMF.bind_map]
  refine congrArg (μ'.bind ·) (funext fun H' => ?_)
  simp only [Function.comp_apply, fsKeyExp, run_bind, run_sample, run_fsChainM, pure_bind,
    run_fsLiftAdv, run_pure]
  rfl

/-! ### Key Recovery Implies Forgery on `Sum Bool M` -/

/-- Turn a key guess `(i, k)` into a forgery: sign the fresh message `Sum.inl false` with `k` for
epoch `i`. -/
private noncomputable def fsForgeFromKey (a : Salt) {L : ℕ} (ep : Fin L → E) :
    Option (Fin L × K) →
      ProbOracleComp (fun _ : FSDomain Salt K E (Bool ⊕ M) => K) (Option (Fin L × (Bool ⊕ M) × K))
  | none => pure none
  | some (i, k) => do
    let s ← ProbOracleComp.query (a, tagSign (ep i) k (Sum.inl false))
    pure (some (i, Sum.inl false, s))

/-- Forger obtained from a key-recovery adversary with one extra oracle query. -/
private noncomputable def fsKeyToForge {L : ℕ} (ep : Fin L → E)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E (Bool ⊕ M) => K) (Option (Fin L × K))) :
    FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E (Bool ⊕ M) => K) (Option (Fin L × (Bool ⊕ M) × K))
  | (a, sigs, skL) => B (a, sigs, skL) >>= fsForgeFromKey a ep

/-- `fsKeyToForge` adds at most one oracle query. -/
private theorem isQueryBounded_fsKeyToForge {L T : ℕ} (ep : Fin L → E)
    {B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E (Bool ⊕ M) => K) (Option (Fin L × K))}
    (hB : ∀ c, (B c).IsQueryBounded T) : ∀ c, (fsKeyToForge ep B c).IsQueryBounded (T + 1)
  | (a, sigs, skL) => (hB (a, sigs, skL)).bind fun out => by
    rcases out with _ | ⟨i, k⟩
    · exact .pure _ 1
    · exact (IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

private theorem prob_fsKeyCheck_le [DecidableEq K] [DecidableEq M] (a : Salt) {L : ℕ}
    (ep : Fin L → E) (msg : Fin L → M) (H : FSDomain Salt K E (Bool ⊕ M) → K)
    (keys : Fin (L + 1) → K) (out : Option (Fin L × K)) :
    Pr[(pure (fsKeyCheck keys out) : ProbComp Bool)] ≤
      Pr[(fsForgeFromKey a ep out >>= fsVerifyM a ep (Sum.inr ∘ msg) keys).run
        fun q => pure (H q)] := by
  rcases out with _ | ⟨i, k⟩
  · simp [fsKeyCheck]
  · by_cases hk : keys i.castSucc = k
    · simp [fsKeyCheck, fsForgeFromKey, fsVerifyM, hk, run_bind, run_query]
    · simp only [fsKeyCheck, hk, decide_false, ProbComp.probability_pure, Bool.false_eq_true,
        ↓reduceIte]
      exact ENNReal.toReal_nonneg

/-- **Key recovery implies symmetric forgery.** Against every oracle distribution on the
`Bool ⊕ M` domain, the key-recovery success probability of `B` on the messages `Sum.inr ∘ msg` is
at most the past-epoch symmetric forgery success probability of `fsKeyToForge ep B`. -/
private theorem prob_fsKeyExp_le_fsForgeExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [DecidableEq K] [Finite E] [Finite M] [DecidableEq M] {L : ℕ}
    (μ : PMF (FSDomain Salt K E (Bool ⊕ M) → K)) (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E (Bool ⊕ M) => K) (Option (Fin L × K))) :
    (Game.succProbability (evalAgainstOracle μ (fsKeyExp ep (Sum.inr ∘ msg) B)) : ℝ) ≤
      (Game.succProbability
        (evalAgainstOracle μ (fsForgeExp ep (Sum.inr ∘ msg) (fsKeyToForge ep B))) : ℝ) := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite M
  rw [Game.coe_succProbability, Game.coe_succProbability, evalAgainstOracle, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [fsKeyExp, fsForgeExp, fsKeyToForge, run_bind, run_sample, run_fsChainM, pure_bind,
    bind_assoc, run_pure]
  exact prob_bind_le _ _ _ fun a => prob_bind_le _ _ _ fun sk =>
    prob_bind_le _ _ _ fun out => by
      simpa only [run_bind] using prob_fsKeyCheck_le a ep msg H (fsKeys H a sk ep) out

section Bounds

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]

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
  have h := bfrom_fsForge_le (fsLiftOracle O) ep (Sum.inr ∘ msg) (fsKeyToForge ep (fsLiftAdv B))
    (isQueryBounded_fsKeyToForge ep fun c =>
      IsQueryBounded.simulate (fun q => IsQueryBounded.query (fsEmbed q)) (hB c))
  rw [show T + 1 + L + 1 = T + L + 2 by omega] at h
  rw [bfromGame_eq, evalAgainstOracle_fsKeyExp_lift O.toPMF _ (toPMF_map_fsLiftOracle O)]
  exact (prob_fsKeyExp_le_fsForgeExp _ ep msg _).trans h

/-- **Pure-ROM Epoch-Key Forward Secrecy.** Junk-free bound `L * (T + L + 2) / |K|`. -/
public theorem rom_fsKey_le {L T : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (evalAgainstOracle (uniformOracle (FSDomain Salt K E M) K)
        (fsKeyExp ep msg B)) : ℝ) ≤
      ((L * (T + L + 2) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let O0 : BitFixingOracle (FSDomain Salt K E M) K 0 :=
    ⟨∅, le_rfl, fun _ => Classical.choice ‹Nonempty K›⟩
  simpa [bfromGame_eq, toPMF_emptyOracle O0 rfl] using bfrom_fsKey_le O0 ep msg B hB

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
