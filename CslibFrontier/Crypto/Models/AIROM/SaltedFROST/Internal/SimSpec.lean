/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimProg
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimSupport

/-!
# Extraction Invariants of the Salted FROST Forking Simulators

Every fixed-coin run of `frostSimProg` or `frostKoaSimProg` on a list of answers that names a
query index `j` has asked the challenge query `.sig pk R m` at position `j` and returns a
response `z` with `z * g = R + answers[j] * pk`. The proof views the fixed-coin run as one
outcome of the stateful handler that answers the `k`-th query with the `k`-th list entry, so the
invariant `FrostSimInv` propagates through `simRunAdv_support_induction` without any coin
bookkeeping.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.frostSimProg_spec`, `frostKoaSimProg_spec`: extraction
  invariants for `Cslib.OracleComp.mem_support_fork`.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Fixed-Coin Runs as Handler Outcomes -/

section AnswerList

variable {Query H α : Type}

/-- Answer the `k`-th external query with the `k`-th entry of `answers`, logging the queries. -/
private noncomputable def answerAt (default : H) (answers : List H) (x : Query)
    (log : List Query) : PMF (H × List Query) :=
  PMF.pure (answers.getD log.length default, log ++ [x])

private theorem runWith_answerAt (default : H) (answers : List H)
    (p : OracleComp (fun _ : Query => H) α) (log : List Query) :
    OracleComp.runWith (answerAt default answers) p log =
      PMF.pure ((OracleComp.runWithAnswers default p (answers.drop log.length)).1,
        log ++ (OracleComp.runWithAnswers default p (answers.drop log.length)).2) := by
  induction p using OracleComp.induction generalizing log with
  | pure v => simp
  | query_bind q cont ih =>
    have hhead : (answers.drop log.length).headD default = answers.getD log.length default := by
      simp [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD]
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.runWith_bind, OracleComp.runWith_query, answerAt,
      PMF.pure_bind, ih,
      OracleComp.runWithAnswers_query_bind, hhead, List.tail_drop]
    simp

private theorem mem_support_coinLaw [Fintype H] :
    ∀ (prog : ProbOracleComp (fun _ : Query => H) α) (ω : Coins prog), ω ∈ (coinLaw prog).support
  | .pure v, _ => by
    rw [show coinLaw (PFunctor.FreeM.pure v) = PMF.pure PUnit.unit from coinLaw_pure v]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  | .liftBind (.inl k) cont, ⟨c, ω⟩ => by
    rw [coinLaw_liftBind_inl]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨c, by simp [ProbComp.unifOracle],
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, mem_support_coinLaw (cont c) ω, rfl⟩⟩
  | .liftBind (.inr _) cont, ω => by
    rw [coinLaw_liftBind_inr]
    exact (Probability.PMF.mem_support_pi_iff _ _).mpr fun y => mem_support_coinLaw (cont y) (ω y)

/-- A fixed-coin run on a list of answers is an outcome of the `answerAt` handler run. -/
private theorem mem_support_answerAt_of_fixCoins [Finite H] (default : H) (answers : List H)
    (prog : ProbOracleComp (fun _ : Query => H) α) (ω : Coins prog) :
    OracleComp.runWithAnswers default (fixCoins prog ω) answers ∈
      (ProbOracleComp.runWith (answerAt default answers) prog []).support := by
  have := Fintype.ofFinite H
  rw [← coinLaw_bind_runWith_fixCoins, PMF.mem_support_bind_iff]
  exact ⟨ω, mem_support_coinLaw prog ω, by simp [runWith_answerAt]⟩

end AnswerList

/-! ### Extraction Invariant -/

section Spec

variable {F Party G Salt M State : Type}
  [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq Salt] [DecidableEq M]

/-- Handler runs of `simRunAdv` against `answerAt` preserve `FrostSimInv`. -/
private theorem frostSimInv_of_mem_support (default : F) (answers : List F) {α : Type}
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (prog : ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α)
    {st : FrostSimState Party G M F} {log : List (FrostROInput Party G M)}
    (hinv : FrostSimInv default answers log st) {v : α} {st' : FrostSimState Party G M F}
    {log' : List (FrostROInput Party G M)}
    (hmem : ((v, st'), log') ∈ (ProbOracleComp.runWith (answerAt default answers)
      (simRunAdv a H0 prog st) log).support) :
    FrostSimInv default answers log' st' ∧ st'.log = st.log := by
  refine simRunAdv_support_induction _ (fun st log => FrostSimInv default answers log st)
    (fun st log x w log' hP _ hw => ?_) a H0 prog st log hinv v st' log' hmem
  simp only [answerAt, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  rw [← hP.nextIdx_eq]
  exact frostSimInv_step_fresh default answers hP

variable [Field F] [AddCommGroup G] [Module F G]

/-- A challenge query named by its index is logged at that index and answered from `answers`. -/
private theorem forge_spec (default : F) (answers : List F) (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F) {st1 : FrostSimState Party G M F}
    {log1 : List (FrostROInput Party G M)} (hinv1 : FrostSimInv default answers log1 st1)
    (g pk : G) (m : M) (sig : SaltedFrostSig Salt G F) (ok : F → Bool)
    (hok : ∀ c, ok c = true → sig.z • g = sig.R + c • pk) {j : ℕ} {R : G} {z : F} {m' : M}
    {log' : List (FrostROInput Party G M)}
    (hmem : ((some j, (R, z, m')), log') ∈ (ProbOracleComp.runWith (answerAt default answers)
      (simRunAdv a H0 (ProbOracleComp.query (a, .sig pk sig.R m)) st1 >>= fun (c, st2) =>
        pure (if ok c then st2.idx (.sig pk sig.R m) else none, (sig.R, sig.z, m)))
      log1).support) :
    log'[j]? = some (.sig pk R m') ∧ z • g = R + answers.getD j default • pk := by
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨c, st2⟩, log2⟩, h2, hret⟩ := hmem
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hret
  obtain ⟨⟨hidx, rfl, rfl, rfl⟩, rfl⟩ := hret
  cases hc : ok c
  · simp [hc] at hidx
  simp only [hc, ↓reduceIte] at hidx
  obtain ⟨hinv2, -⟩ := frostSimInv_of_mem_support default answers a H0 _ hinv1 h2
  obtain ⟨hq, htbl⟩ := hinv2.idx_spec _ j hidx.symm
  have hcv := tbl_eq_of_mem_support_simRunAdv_query _ a H0 _ st1 h2
  rw [hcv, Option.some.injEq] at htbl
  exact ⟨hq, htbl ▸ hok c hc⟩

/-- **Extraction invariant for `frostKoaSimProg`**. -/
public theorem frostKoaSimProg_spec [Finite F] {Q : ℕ} (default : F)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (σ_J : J → F)
    (Badv : SaltedFrostKoaOnline F Party G Salt M params I)
    (ω : Coins (frostKoaSimProg params I J hIJ g pk a H0 σ_J Badv)) (h : Fin Q → F)
    {j : Fin Q} {R : G} {z : F} {m : M} {qs : List (FrostROInput Party G M)}
    (hout : OracleComp.runWithAnswers default
      (fixCoins (frostKoaSimProg params I J hIJ g pk a H0 σ_J Badv) ω) (List.ofFn h) =
        ((some j.val, (R, z, m)), qs)) :
    qs[j.val]? = some (.sig pk R m) ∧ z • g = R + h j • pk := by
  have hmem := mem_support_answerAt_of_fixCoins default (List.ofFn h) _ ω
  rw [hout, frostKoaSimProg, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨⟨m0, sig⟩, st1⟩, log1⟩, h1, h2⟩ := hmem
  have hinv1 := (frostSimInv_of_mem_support default (List.ofFn h) a H0 _
    (frostSimInv_empty default (List.ofFn h)) h1).1
  simpa [List.getD_eq_getElem?_getD] using forge_spec default (List.ofFn h) a H0 hinv1 g pk m0
    sig (fun c => decide (sig.salt = a ∧ sig.z • g = sig.R + c • pk))
    (fun c hc => (of_decide_eq_true hc).2) h2

variable [Fintype F]

private theorem frostSimLoop_spec (default : F) (answers : List F)
    (params : Shamir.Params F Party) (I : Finset Party) (g pk : G)
    (C : Fin (params.threshold + 1) → G) (cs : I → F) (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ∀ (rem : ℕ) (reply : Option (FrostSignReply Party G F State))
      (st : FrostSimState Party G M F) (log : List (FrostROInput Party G M)),
      FrostSimInv default answers log st → ∀ (j : ℕ) (R : G) (z : F) (m : M)
        (log' : List (FrostROInput Party G M)),
        ((some j, (R, z, m)), log') ∈ (ProbOracleComp.runWith (answerAt default answers)
          (frostSimLoop params I g pk C cs a H0 Badv rem reply st) log).support →
        log'[j]? = some (.sig pk R m) ∧ z • g = R + answers.getD j default • pk
  | rem, reply, st, log, hinv, j, R, z, m, log', hmem => by
    rw [frostSimLoop, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨⟨resp, st1⟩, log1⟩, h1, h2⟩ := hmem
    have hinv1 := (frostSimInv_of_mem_support default answers a H0 _ hinv h1).1
    cases resp with
    | forge m0 sig =>
      exact forge_spec default answers a H0 hinv1 g pk m0 sig
        (fun c => decide (m0 ∉ st1.log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • pk))
        (fun c hc => match of_decide_eq_true hc with | ⟨_, _, hEq⟩ => hEq) h2
    | sign quorum m0 corruptCommits nextState =>
      cases rem with
      | zero => simp at h2
      | succ rem' =>
        by_cases hauth : params.threshold + 1 ≤ quorum.card
        · simp only [hauth, ↓reduceIte, ProbOracleComp.runWith_sample_bind,
            PMF.mem_support_bind_iff] at h2
          obtain ⟨c, -, rho, -, e, -, z', -, h2⟩ := h2
          split_ifs at h2 with hbad
          · simp at h2
          · exact frostSimLoop_spec default answers params I g pk C cs a H0 Badv rem' _ _ _
              (frostSimInv_writeSession default answers hinv1 (Bool.eq_false_iff.mpr hbad) rho c)
              j R z m log' h2
        · simp [hauth] at h2

/-- **Extraction invariant for `frostSimProg`**: whenever a fixed-coin run on `List.ofFn h`
returns `(some j, (R, z, m))`, the `j`-th external query is `.sig pk R m` and
`z * g = R + h j * pk`. -/
public theorem frostSimProg_spec {q Q : ℕ} (default : F)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (σ_J : J → F)
    (Badv : SaltedFrostOnline F Party G Salt M State params I)
    (ω : Coins (frostSimProg params I J hIJ g pk a H0 σ_J q Badv)) (h : Fin Q → F)
    {j : Fin Q} {R : G} {z : F} {m : M} {qs : List (FrostROInput Party G M)}
    (hout : OracleComp.runWithAnswers default
      (fixCoins (frostSimProg params I J hIJ g pk a H0 σ_J q Badv) ω) (List.ofFn h) =
        ((some j.val, (R, z, m)), qs)) :
    qs[j.val]? = some (.sig pk R m) ∧ z • g = R + h j • pk := by
  have hmem := mem_support_answerAt_of_fixCoins default (List.ofFn h) _ ω
  rw [hout] at hmem
  simpa [List.getD_eq_getElem?_getD] using frostSimLoop_spec default (List.ofFn h) params I g pk
    _ _ a H0 Badv q none FrostSimState.empty [] (frostSimInv_empty default (List.ofFn h))
    j R z m qs hmem

end Spec

end Cslib.Crypto.AIROM.SaltedFROST.Internal
