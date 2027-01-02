/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketDefs
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedAE.IndCpa
import CslibFrontier.Crypto.Models.AIROM.SaltedAE.IntCtxt
import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketBridge
import CslibFrontier.Crypto.Models.AIROM.Transport
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ticket Integrity and Secrecy in `BF-ROM`, `ROM`, and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM`, junk-free pure-`ROM` and `S = 0` `AI-ROM`, general
`(S, T)`-`AI-ROM`, and asymptotic `Negligible` security bounds for stateless session tickets:

* `INT-CTXT` (`bfrom_ticketIntCtxt_le`, `rom_ticketIntCtxt_le`,
  `airom_ticketIntCtxt_zero_advice_le`, `airom_ticketIntCtxt_le`, `negligible_airom_ticketIntCtxt`),
* `IND$-CPA` (`bfrom_ticketCpa_le`, `rom_ticketCpa_le`, `airom_ticketCpa_zero_advice_le`,
  `airom_ticketCpa_le`, `negligible_airom_ticketCpa`),
* `IND-CCA` (`bfrom_ticketCca_le`, `rom_ticketCca_le`, `airom_ticketCca_zero_advice_le`,
  `airom_ticketCca_le`, `negligible_airom_ticketCca`).

All bounds are obtained by projecting `ResumpDomain` onto `SaltedAEDomain` via
`CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.OracleBridge` and `TicketBridge`.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Ticket `INT-CTXT`, `IND$-CPA`, and `IND-CCA` Security Theorems -/

section BFBounds

variable {Salt K N RNonce State : Type} {n P q T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype N] [Nonempty N] [DecidableEq N]
  [Fintype RNonce] [DecidableEq RNonce]

omit [Nonempty Salt] [Nonempty K] [Nonempty N] in
private theorem bfromGame_split_eq {I₁ O₁ I₂ O₂ : Type}
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (exp₁ : (I₁ → ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) O₁) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool)
    (B₁ : I₁ → ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) O₁)
    (exp₂ : (I₂ → ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) O₂) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool)
    (B₂ : (ResKdfDomain Salt RNonce n → BitString n) →
      I₂ → ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) O₂)
    (h : ∀ H_res H_ae,
      ProbComp.eval ((exp₁ B₁).run fun d => pure (combineOracle H_ae H_res d)) =
      ProbComp.eval ((exp₂ (B₂ H_res)).run fun x => pure (H_ae x))) :
    bfromGame O exp₁ B₁ = (splitRes O).toPMF.bind fun H_res =>
      bfromGame (splitAE O) exp₂ (B₂ H_res) := by
  unfold bfromGame
  rw [evalAgainstOracle, toPMF_split_eq O, PMF.bind_bind]
  simp_rw [PMF.bind_map]
  rw [PMF.bind_comm]
  exact congrArg ((splitRes O).toPMF.bind ·) (funext fun H_res =>
    congrArg ((splitAE O).toPMF.bind ·) (funext fun H_ae => h H_res H_ae))

/-- **BF-ROM Ticket `INT-CTXT` Bound.** -/
public theorem bfrom_ticketIntCtxt_le
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : TicketOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (ticketIntCtxtExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ n : ℝ) := by
  have hsplit := bfromGame_split_eq O (ticketIntCtxtExp q) B (saltedAEIntCtxtExp q)
    (fun H_res => toAETicketOnline H_res B) fun H_res H_ae => congrArg ProbComp.eval <| by
      unfold ticketIntCtxtExp saltedAEIntCtxtExp
      simp only [run_bind, run_sample]
      exact congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun k_s =>
        run_ticketIntCtxtLoop_eq H_ae H_res a k_s B q [] none false))
  rw [hsplit, ← Game.advantage_pure_false, ← PMF.bind_const (splitRes O).toPMF (PMF.pure false)]
  refine Game.advantage_bind_le (splitRes O).toPMF _ _ fun H_res => ?_
  rw [Game.advantage_pure_false]
  exact bfrom_saltedAE_intCtxt_le (splitAE O) (toAETicketOnline H_res B)
    (isQueryBounded_toAETicketOnline H_res hB)

/-- **Pure-ROM Ticket `INT-CTXT` Bound.** -/
public theorem rom_ticketIntCtxt_le
    (B : TicketOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (evalAgainstOracle (uniformOracle (ResumpDomain Salt K N RNonce n)
      (BitString n)) (ticketIntCtxtExp q B)) : ℝ) ≤
      ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ n : ℝ) := by
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  simpa [bfromGame, toPMF_emptyOracle O0 rfl] using bfrom_ticketIntCtxt_le O0 B hB

/-- **BF-ROM Ticket `IND-CCA` Secrecy Bound.** -/
public theorem bfrom_ticketCca_le
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : TicketOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (ticketCcaRealExp q) B)
      (bfromGame O (ticketCcaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  have hr := bfromGame_split_eq O (ticketCcaRealExp q) B (saltedAECcaRealExp q)
    (fun H_res => toAETicketOnline H_res B) fun H_res H_ae => congrArg ProbComp.eval <| by
      unfold ticketCcaRealExp saltedAECcaRealExp
      simp only [run_bind, run_sample]
      exact congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun k_s =>
        run_ticketCcaRealLoop_eq H_ae H_res a k_s B q [] none))
  have hi := bfromGame_split_eq O (ticketCcaIdealExp q) B (saltedAECcaIdealExp q)
    (fun H_res => toAETicketOnline H_res B) fun H_res H_ae => by
      unfold ticketCcaIdealExp saltedAECcaIdealExp
      simp only [run_bind, run_sample, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun a =>
        eval_ticketCcaIdealLoop_eq H_ae H_res a B q none)
  rw [hr, hi]
  exact Game.advantage_bind_le (splitRes O).toPMF _ _ fun H_res =>
    bfrom_saltedAE_indCca_le (splitAE O) (toAETicketOnline H_res B)
      (isQueryBounded_toAETicketOnline H_res hB)

/-- **Pure-ROM Ticket `IND-CCA` Secrecy Bound.** -/
public theorem rom_ticketCca_le
    (B : TicketOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (evalAgainstOracle (uniformOracle (ResumpDomain Salt K N RNonce n)
        (BitString n)) (ticketCcaRealExp q B))
      (evalAgainstOracle (uniformOracle (ResumpDomain Salt K N RNonce n) (BitString n))
        (ticketCcaIdealExp q B)) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  simpa [bfromGame, toPMF_emptyOracle O0 rfl] using bfrom_ticketCca_le O0 B hB

/-- **BF-ROM Ticket `IND$-CPA` Secrecy Bound.** -/
public theorem bfrom_ticketCpa_le
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (ticketCpaRealExp q) B)
      (bfromGame O (ticketCpaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  have hr := bfromGame_split_eq O (ticketCpaRealExp q) B (saltedAECpaRealExp q)
    (fun H_res => toAETicketCpaOnline H_res B) fun H_res H_ae => congrArg ProbComp.eval <| by
      unfold ticketCpaRealExp ticketCcaRealExp saltedAECpaRealExp saltedAECcaRealExp
      simp only [run_bind, run_sample, ← toAETicketOnline_embed_eq H_res B]
      exact congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun k_s =>
        run_ticketCcaRealLoop_eq H_ae H_res a k_s (embedTicketCpaOnline B) q [] none))
  have hi := bfromGame_split_eq O (ticketCpaIdealExp q) B (saltedAECpaIdealExp q)
    (fun H_res => toAETicketCpaOnline H_res B) fun H_res H_ae => by
      unfold ticketCpaIdealExp ticketCcaIdealExp saltedAECpaIdealExp saltedAECcaIdealExp
      simp only [run_bind, run_sample, ProbComp.eval_bind, ← toAETicketOnline_embed_eq H_res B]
      exact congrArg (PMF.bind _) (funext fun a =>
        eval_ticketCcaIdealLoop_eq H_ae H_res a (embedTicketCpaOnline B) q none)
  rw [hr, hi]
  exact Game.advantage_bind_le (splitRes O).toPMF _ _ fun H_res =>
    bfrom_saltedAE_indCpa_le (splitAE O) (toAETicketCpaOnline H_res B)
      (isQueryBounded_toAETicketCpaOnline H_res hB)

/-- **Pure-ROM Ticket `IND$-CPA` Secrecy Bound.** -/
public theorem rom_ticketCpa_le
    (B : Salt × Option (State × SessionTicket N n) →
      ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n)
        ((BitString n × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (evalAgainstOracle (uniformOracle (ResumpDomain Salt K N RNonce n)
        (BitString n)) (ticketCpaRealExp q B))
      (evalAgainstOracle (uniformOracle (ResumpDomain Salt K N RNonce n) (BitString n))
        (ticketCpaIdealExp q B)) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  simpa [bfromGame, toPMF_emptyOracle O0 rfl] using bfrom_ticketCpa_le O0 B hB

end BFBounds

section AIROMBounds

variable {Salt K N RNonce State : Type} {n P q T : ℕ}
  [Fintype Salt] [Nonempty Salt]
  [Fintype K] [Nonempty K]
  [Fintype N] [Nonempty N]
  [Fintype RNonce]

/-- **Zero-Advice (`S = 0`) `AI-ROM` Ticket `INT-CTXT` Corollary.** -/
public theorem airom_ticketIntCtxt_zero_advice_le
    (A : TicketAdversary Salt K N RNonce State n 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (ticketIntCtxtGame q A) : ℝ) ≤
      ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ n : ℝ) := by
  classical
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  have h := bfrom_ticketIntCtxt_le O0 (q := q) (A.online fun _ => false) (hA.online_bounded _)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) (ticketIntCtxtExp q) A
    (fun _ => 0) (fun _ => false)] at h
  unfold ticketIntCtxtGame
  rw [airomGame_congr_decEq]
  simpa using h

/-- **AI-ROM Ticket `INT-CTXT` Bound.** Valid unconditionally for all real `slack`. -/
public theorem airom_ticketIntCtxt_le {S : ℕ}
    (A : TicketAdversary Salt K N RNonce State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} :
    (Game.succProbability (ticketIntCtxtGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ n : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · classical
    have h := airom_to_bfrom_search_of_le (ticketIntCtxtExp q)
      (fun _ hB => isQueryBounded_ticketIntCtxtExp hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_ticketIntCtxt_le O (A.online σ) (hA.online_bounded σ)
    unfold ticketIntCtxtGame
    refine (le_of_eq (congrArg NNReal.toReal (congrArg Game.succProbability ?_))).trans h
    exact airomGame_congr_decEq _ _ _ _
  · have h1 : (Game.succProbability (ticketIntCtxtGame q A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow one_le_two (by linarith)
    have hnn : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ n : ℝ)) := by positivity
    linarith

omit [Nonempty Salt] [Nonempty K] [Nonempty N] in
private theorem advantage_airom_zero_advice_le {I O_out : Type}
    {inst instB : DecidableEq (ResumpDomain Salt K N RNonce n)}
    (exp₀ exp₁ :
      (I → ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) O_out) →
        ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) Bool)
    (A : AIROMAdversary (ResumpDomain Salt K N RNonce n) (BitString n) 0 I O_out) {b : ℝ}
    (hb : (Game.advantage
        (@bfromGame _ _ _ _ _ instB _ _ 0 ⟨∅, le_rfl, fun _ => 0⟩
          exp₀ (A.online fun _ => false))
        (@bfromGame _ _ _ _ _ instB _ _ 0 ⟨∅, le_rfl, fun _ => 0⟩
          exp₁ (A.online fun _ => false)) : ℝ) ≤ b) :
    (Game.advantage (@airomGame _ _ _ _ _ inst _ _ 0 exp₀ A)
      (@airomGame _ _ _ _ _ inst _ _ 0 exp₁ A) : ℝ) ≤ b := by
  let _ := instB
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) exp₀ A (fun _ => 0) (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0) exp₁ A (fun _ => 0) (fun _ => false)] at hb
  rwa [airomGame_congr_decEq inst instB exp₀ A,
    airomGame_congr_decEq inst instB exp₁ A]

/-- **Zero-Advice (`S = 0`) `AI-ROM` Ticket `IND-CCA` Corollary.** -/
public theorem airom_ticketCca_zero_advice_le
    (A : TicketAdversary Salt K N RNonce State n 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (ticketCcaRealGame q A) (ticketCcaIdealGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  classical
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  exact advantage_airom_zero_advice_le (ticketCcaRealExp q) (ticketCcaIdealExp q) A
    (by simpa using bfrom_ticketCca_le O0 (q := q) (A.online fun _ => false) (hA.online_bounded _))

/-- **AI-ROM Ticket `IND-CCA` Secrecy Bound.** -/
public theorem airom_ticketCca_le {S : ℕ}
    (A : TicketAdversary Salt K N RNonce State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (ticketCcaRealGame q A) (ticketCcaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  unfold ticketCcaRealGame ticketCcaIdealGame
  rw [airomGame_congr_decEq _ inferInstance, airomGame_congr_decEq _ inferInstance]
  exact airom_to_bfrom_distinguish_of_le (ticketCcaRealExp q) (ticketCcaIdealExp q)
    (fun _ hB => isQueryBounded_ticketCcaRealExp hB)
    (fun _ hB => (isQueryBounded_ticketCcaIdealExp hB).mono
      (Nat.mul_le_mul_left _ (Nat.le_add_right T 2)))
    A hA hP hslack (fun O σ => bfrom_ticketCca_le O (A.online σ) (hA.online_bounded σ))

/-- **Zero-Advice (`S = 0`) `AI-ROM` Ticket `IND$-CPA` Corollary.** -/
public theorem airom_ticketCpa_zero_advice_le
    (A : AIROMAdversary (ResumpDomain Salt K N RNonce n) (BitString n) 0
      (Salt × Option (State × SessionTicket N n)) ((BitString n × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (ticketCpaRealGame q A) (ticketCpaIdealGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  classical
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  exact advantage_airom_zero_advice_le (ticketCpaRealExp q) (ticketCpaIdealExp q) A
    (by simpa using bfrom_ticketCpa_le O0 (q := q) (A.online fun _ => false) (hA.online_bounded _))

/-- **AI-ROM Ticket `IND$-CPA` Secrecy Bound.** -/
public theorem airom_ticketCpa_le {S : ℕ}
    (A : AIROMAdversary (ResumpDomain Salt K N RNonce n) (BitString n) S
      (Salt × Option (State × SessionTicket N n)) ((BitString n × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (ticketCpaRealGame q A) (ticketCpaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  unfold ticketCpaRealGame ticketCpaIdealGame
  rw [airomGame_congr_decEq _ inferInstance, airomGame_congr_decEq _ inferInstance]
  exact airom_to_bfrom_distinguish_of_le (ticketCpaRealExp q) (ticketCpaIdealExp q)
    (fun _ hB => isQueryBounded_ticketCcaRealExp (isQueryBounded_embedTicketCpaOnline hB))
    (fun _ hB => (isQueryBounded_ticketCcaIdealExp (isQueryBounded_embedTicketCpaOnline hB)).mono
      (Nat.mul_le_mul_left _ (Nat.le_add_right T 2)))
    A hA hP hslack (fun O σ => bfrom_ticketCpa_le O (A.online σ) (hA.online_bounded σ))

end AIROMBounds

/-! ### Asymptotic Ticket `INT-CTXT`, `IND$-CPA`, and `IND-CCA` Security -/

section Asymptotic

variable {Salt K N RNonce State : ℕ → Type} {len S q T : ℕ → ℕ}
  [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
  [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
  [∀ lam, Fintype (N lam)] [∀ lam, Nonempty (N lam)]
  [∀ lam, Fintype (RNonce lam)]

private theorem ticketIntCtxt_sum_le (S q T SKCard KCard len lam : ℕ)
    (hKn : 2 ^ lam ≤ KCard) (hSKCard : KCard ≤ SKCard) (hLenn : lam ≤ len) :
    (((S + (lam + 1)) * (q * (T + 2)) : ℕ) : ℝ) / (SKCard : ℝ) +
        ((q * T : ℕ) : ℝ) / (KCard : ℝ) + (q : ℝ) / (2 ^ len : ℝ) ≤
      (q : ℝ) * ((T : ℝ) + 2) * ((S : ℝ) / (SKCard : ℝ)) +
        (((lam : ℝ) + 1) * ((q : ℝ) * ((T : ℝ) + 2)) + (q : ℝ) * (T : ℝ) + (q : ℝ)) /
          (2 : ℝ) ^ lam := by
  have hpow : (2 : ℝ) ^ lam ≤ (SKCard : ℝ) := by exact_mod_cast hKn.trans hSKCard
  have ht1 : (((S + (lam + 1)) * (q * (T + 2)) : ℕ) : ℝ) / (SKCard : ℝ) ≤
      (q : ℝ) * ((T : ℝ) + 2) * ((S : ℝ) / (SKCard : ℝ)) +
        ((lam : ℝ) + 1) * ((q : ℝ) * ((T : ℝ) + 2)) / (2 : ℝ) ^ lam := by
    rw [show (((S + (lam + 1)) * (q * (T + 2)) : ℕ) : ℝ) / (SKCard : ℝ) =
      (q : ℝ) * ((T : ℝ) + 2) * ((S : ℝ) / (SKCard : ℝ)) +
        ((lam : ℝ) + 1) * ((q : ℝ) * ((T : ℝ) + 2)) / (SKCard : ℝ) by push_cast; ring]
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow) _
  have ht2 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (q * T))
    (by positivity) (by exact_mod_cast hKn : (2 : ℝ) ^ lam ≤ KCard)
  have ht3 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) q) (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right two_pos hLenn : (2 : ℝ) ^ lam ≤ (2 ^ len : ℝ))
  push_cast at ht1 ht2 ⊢
  rw [add_div, add_div]
  linarith

/-- **Asymptotic `AI-ROM` Ticket `INT-CTXT` Security.** -/
public theorem negligible_airom_ticketIntCtxt
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    (A : ∀ lam, TicketAdversary (Salt lam) (K lam) (N lam) (RNonce lam) (State lam)
      (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam => Game.succProbability (ticketIntCtxtGame (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam => 2 * ((lam + 1) * (q lam * (T lam + 2)) + q lam * T lam + q lam)
  let qPoly : ℕ → ℕ := fun lam => 2 * (q lam * (T lam + 2))
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hqPoly : PolynomiallyBounded qPoly := by fun_prop
  have hδ : Negligible fun lam =>
      (qPoly lam : ℝ≥0) *
        ((S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0))) +
      ((poly lam : ℝ≥0) / (2 : ℝ≥0) ^ lam + ((2 : ℝ≥0) ^ (lam + 1))⁻¹) :=
    (hSK.polynomiallyBounded_mul hqPoly).add (by negligible)
  refine negligible_of_eventually_le hδ ?_
  filter_upwards [hK, hLen, hA] with lam hKn hLenn hAn
  rw [← NNReal.coe_le_coe]
  by_cases hq0 : q lam = 0
  · rw [hq0, show Game.succProbability (ticketIntCtxtGame 0 (A lam)) = 0 by
      simp [ticketIntCtxtGame, airomGame, ticketIntCtxtExp, ticketIntCtxtLoop,
        Game.succProbability]]
    positivity
  · set P : ℕ := (S lam + (lam + 1)) * (q lam * (T lam + 2))
    have hP : 1 ≤ P := Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _))
      (Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Nat.succ_pos _))
    have hb := airom_ticketIntCtxt_le (q := q lam) (P := P) (A lam) hAn hP
      (slack := ((lam + 1 : ℕ) : ℝ))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    refine hb.trans ?_
    have hexp : Real.exp (Real.log 2 * ((S lam : ℝ) + ((lam : ℝ) + 1)) *
        ((q lam : ℝ) * ((T lam : ℝ) + 2)) / (P : ℝ)) ≤ 2 :=
      (Real.exp_le_exp.mpr <| (div_le_iff₀ (by exact_mod_cast hP)).mpr (by
        dsimp [P]
        push_cast
        ring_nf
        rfl)).trans_eq (Real.exp_log two_pos)
    have hsum := ticketIntCtxt_sum_le (S lam) (q lam) (T lam)
      (Fintype.card (Salt lam) * Fintype.card (K lam)) (Fintype.card (K lam)) (len lam) lam
      hKn (Nat.le_mul_of_pos_left _ Fintype.card_pos) hLenn
    dsimp only [poly, qPoly]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    push_cast at hsum ⊢
    have hP_cast : (P : ℝ) = ((S lam : ℝ) + ((lam : ℝ) + 1)) *
        ((q lam : ℝ) * ((T lam : ℝ) + 2)) := by
      dsimp only [P]
      push_cast
      ring
    rw [← hP_cast] at hsum
    refine (add_le_add (mul_le_mul hexp hsum (by positivity) (by positivity))
      (le_refl ((2 : ℝ) ^ (lam + 1))⁻¹)).trans_eq ?_
    ring

private theorem ticketCpa_err_le (q T K N : ℕ) (lam : ℕ)
    (hKn : 2 ^ lam ≤ K) (hNn : 2 ^ lam ≤ N) :
    (((q + 1) * T : ℕ) : ℝ) / (K : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (N : ℝ) ≤
      (((q + 1) * T + q * q : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
  have ht1 : (((q + 1) * T : ℕ) : ℝ) / (K : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hKn)
  have ht3 : ((q.choose 2 : ℕ) : ℝ) / (N : ℝ) ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
    (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.choose_two_right q ▸
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
      (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hNn))
  push_cast at ht1 ht3 ⊢
  rw [add_div]
  linarith

private theorem ticketCca_err_le (q T K N : ℕ) (len lam : ℕ)
    (hKn : 2 ^ lam ≤ K) (hNn : 2 ^ lam ≤ N) (hLenn : lam ≤ len) :
    (((q + 1) * T : ℕ) : ℝ) / (K : ℝ) + (q : ℝ) / (2 ^ len : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (N : ℝ) ≤
      (((q + 1) * T + q + q * q : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
  have hcpa := ticketCpa_err_le q T K N lam hKn hNn
  have ht2 : (q : ℝ) / (2 ^ len : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ lam :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right two_pos hLenn)
  push_cast at hcpa ht2 ⊢
  rw [add_div, add_div]
  rw [add_div] at hcpa
  linarith

omit [∀ lam, Nonempty (Salt lam)] [∀ lam, Nonempty (K lam)] in
private theorem negligible_airom_ticket_poly {D R I O : ℕ → Type}
    {polyErr : ℕ → ℕ} (hpolyErr : PolynomiallyBounded polyErr)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)))
    (A : ∀ lam, AIROMAdversary (D lam) (R lam) (S lam) (I lam) (O lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam))
    (adv : ∀ lam s, AIROMAdversary (D lam) (R lam) s (I lam) (O lam) → ℝ≥0)
    (h0 : ∀ᶠ lam in Filter.atTop, ∀ (An : AIROMAdversary (D lam) (R lam) 0 (I lam) (O lam)),
      An.IsQueryBounded (T lam) → (adv lam 0 An : ℝ) ≤ (polyErr lam : ℝ) / (2 : ℝ) ^ lam)
    (hpos : ∀ᶠ lam in Filter.atTop, ∀ (P : ℕ), 1 ≤ P →
      (adv lam (S lam) (A lam) : ℝ) ≤
        (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) +
          (polyErr lam : ℝ) / (2 : ℝ) ^ lam +
          2 * Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
            (((q lam + 1) * (T lam + 2) : ℕ) : ℝ) / (P : ℝ) +
          (2 : ℝ) ^ (-((lam + 1 : ℕ) : ℝ))) :
    Negligible (fun lam => adv lam (S lam) (A lam)) := by
  let ε : ℕ → ℕ → ℝ≥0 := fun _ lam => (polyErr lam : ℝ≥0) / (2 : ℝ≥0) ^ lam
  refine negligible_of_airom_poly (T_exp := fun lam => (q lam + 1) * (T lam + 2))
    (denom := fun lam => (Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0))
    (ε := ε) (c := 1) (by fun_prop) (fun lam => Nat.mul_pos (Nat.succ_pos _) (by omega))
    hSK (fun _ => by simp only [ε]; negligible) (fun d => ?_) (fun d => ?_)
  · filter_upwards [h0, hA] with lam h0n hAn hS0
    have hstep {s : ℕ} (hs : s = 0) (An : AIROMAdversary (D lam) (R lam) s (I lam) (O lam))
        (hAn' : An.IsQueryBounded (T lam)) :
        (adv lam s An : ℝ) ≤ ((1 : ℝ≥0) : ℝ) * (ε d lam : ℝ) := by
      subst hs
      simpa only [ε, NNReal.coe_one, one_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
        NNReal.coe_ofNat] using h0n An hAn'
    exact hstep hS0 (A lam) hAn
  · filter_upwards [hpos] with lam hposn _
    set P : ℕ := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * ((q lam + 1) * (T lam + 2))
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.mul_pos (Nat.succ_pos _) (by omega))
    have hb := hposn P hP
    dsimp only [P] at hb ⊢
    simp only [ε, NNReal.coe_one, one_mul, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    push_cast at hb ⊢
    linarith

/-- **Asymptotic `AI-ROM` Ticket `IND-CCA` Secrecy.** Uses `PolyLift.negligible_of_airom_poly`
with sharp `Filter.Eventually` hypotheses (requiring only `Negligible (S / (|Salt| * |K|))`). -/
public theorem negligible_airom_ticketCca
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hN : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (N lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    (A : ∀ lam, TicketAdversary (Salt lam) (K lam) (N lam) (RNonce lam) (State lam)
      (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (ticketCcaRealGame (q lam) (A lam)) (ticketCcaIdealGame (q lam) (A lam))) := by
  refine negligible_airom_ticket_poly
    (polyErr := fun lam => (q lam + 1) * T lam + q lam + q lam * q lam) (by fun_prop) hq hT hSK A hA
    (fun lam _ An => Game.advantage (ticketCcaRealGame (q lam) An) (ticketCcaIdealGame (q lam) An))
    ?_ ?_
  · filter_upwards [hK, hN, hLen] with lam hKn hNn hLenn An hAn
    linarith [airom_ticketCca_zero_advice_le (q := q lam) An hAn,
      ticketCca_err_le (q lam) (T lam) (Fintype.card (K lam)) (Fintype.card (N lam))
        (len lam) lam hKn hNn hLenn]
  · filter_upwards [hK, hN, hLen, hA] with lam hKn hNn hLenn hAn P hP
    linarith [airom_ticketCca_le (q := q lam) (P := P) (A lam) hAn hP
        (slack := ((lam + 1 : ℕ) : ℝ)) (by positivity),
      ticketCca_err_le (q lam) (T lam) (Fintype.card (K lam)) (Fintype.card (N lam))
        (len lam) lam hKn hNn hLenn]

/-- **Asymptotic `AI-ROM` Ticket `IND$-CPA` Secrecy.** -/
public theorem negligible_airom_ticketCpa
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hN : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (N lam))
    (A : ∀ lam, AIROMAdversary (ResumpDomain (Salt lam) (K lam) (N lam) (RNonce lam) (len lam))
      (BitString (len lam)) (S lam)
      (Salt lam × Option (State lam × SessionTicket (N lam) (len lam)))
      ((BitString (len lam) × State lam) ⊕ Bool))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (ticketCpaRealGame (q lam) (A lam)) (ticketCpaIdealGame (q lam) (A lam))) := by
  refine negligible_airom_ticket_poly
    (polyErr := fun lam => (q lam + 1) * T lam + q lam * q lam) (by fun_prop) hq hT hSK A hA
    (fun lam _ An => Game.advantage (ticketCpaRealGame (q lam) An) (ticketCpaIdealGame (q lam) An))
    ?_ ?_
  · filter_upwards [hK, hN] with lam hKn hNn An hAn
    linarith [airom_ticketCpa_zero_advice_le (q := q lam) An hAn,
      ticketCpa_err_le (q lam) (T lam) (Fintype.card (K lam)) (Fintype.card (N lam)) lam hKn hNn]
  · filter_upwards [hK, hN, hA] with lam hKn hNn hAn P hP
    linarith [airom_ticketCpa_le (q := q lam) (P := P) (A lam) hAn hP
        (slack := ((lam + 1 : ℕ) : ℝ)) (by positivity),
      ticketCpa_err_le (q lam) (T lam) (Fintype.card (K lam)) (Fintype.card (N lam)) lam hKn hNn]

end Asymptotic

end Cslib.Crypto.AIROM.SaltedSessionResump
