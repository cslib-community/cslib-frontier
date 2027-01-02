/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimHop
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimProg
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimSupport

/-!
# Linking Salted FROST Simulator Loops to `countingUniform`

Connects the lazy-table simulator loop `frostSimBadLoop` and the key-only salt-`a` slice to
`OracleComp.countingUniform` accepting executions of `frostSimProg` and `frostKoaSimProg`: running
`simRunAdv` against `countingUniform` and forgetting the index bookkeeping is the lazy salt-`a`
run, and every accepted forgery names one of the indexed fresh queries.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.prob_simBadLoop_le_countingUniform`: `EUF-CMA` link.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.prob_frostKoaSlice_le_countingUniform`: `EUF-KOA` link.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Counting Runs of `simRunAdv` -/

section CountingRuns

variable {Party G Salt M F α : Type}
  [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M] [DecidableEq Salt]
  [Fintype F] [Nonempty F]

/-- Under `countingUniform`, the counter grows by at most the external query budget. -/
private theorem le_of_mem_support_runWith_countingUniform {Query H β : Type} [Fintype H]
    [Nonempty H] {n : ℕ} {prog : ProbOracleComp (fun _ : Query => H) β}
    (hprog : prog.IsQueryBounded n) :
    ∀ {k : ℕ} {v : β} {k' : ℕ},
      (v, k') ∈ (ProbOracleComp.runWith OracleComp.countingUniform prog k).support →
        k' ≤ k + n := by
  induction hprog with
  | pure v m =>
    intro k v' k' hm
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    omega
  | liftBind q cont m _ hih =>
    intro k v' k' hm
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨c, k1⟩, hk1, hrest⟩ := hm
    have hk := hih c hrest
    cases q with
    | inl j =>
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample,
        PMF.mem_support_map_iff] at hk1
      obtain ⟨_, _, hc⟩ := hk1
      simp only [Prod.mk.injEq] at hc
      simp only [Sum.elim_inl]
      omega
    | inr x =>
      change (c, k1) ∈ (ProbOracleComp.runWith OracleComp.countingUniform
        (ProbOracleComp.query x) k).support at hk1
      rw [ProbOracleComp.runWith_query] at hk1
      simp only [OracleComp.countingUniform, PMF.mem_support_map_iff, Prod.mk.injEq] at hk1
      obtain ⟨_, _, _, hk1⟩ := hk1
      simp only [Sum.elim_inr]
      omega

/-- Forgetting the index bookkeeping, a counting run of `simRunAdv` is the lazy salt-`a` run. -/
private theorem map_runWith_countingUniform_simRunAdv (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    (prog : ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α) :
    ∀ (st : FrostSimState Party G M F) (n : ℕ),
      (ProbOracleComp.runWith OracleComp.countingUniform (simRunAdv a H0 prog st) n).map
          (fun ⟨⟨v, st'⟩, _⟩ => (v, st'.tbl)) =
        ProbOracleComp.runWith (lazyRealHandler a H0) prog st.tbl := by
  induction prog using ProbOracleComp.induction with
  | pure v =>
    intro st n
    rw [simRunAdv_pure]
    simp
  | sample_bind k cont ih =>
    intro st n
    rw [simRunAdv_sample_bind, ProbOracleComp.runWith_sample_bind,
      ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun c => ih c st n)
  | query_bind q cont ih =>
    obtain ⟨a', x⟩ := q
    intro st n
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    by_cases ha : a' = a
    · subst ha
      cases htx : st.tbl x with
      | some v =>
        rw [simRunAdv_query_bind_of_some a' H0 cont htx, ih v st n]
        simp [lazyRealHandler, htx]
      | none =>
        rw [simRunAdv_query_bind_of_none a' H0 cont htx, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, PMF.map_bind]
        simp only [OracleComp.countingUniform, lazyRealHandler, htx, ↓reduceIte, PMF.bind_map,
          Function.comp_def]
        exact congrArg _ (funext fun v => ih v _ (n + 1))
    · rw [simRunAdv_query_bind_of_ne a H0 ha x cont st, ih _ st n]
      simp [lazyRealHandler, ha]

/-- Counting runs of `simRunAdv` from a well-formed state keep the counter equal to the next query
index, leave the log unchanged, and stay well formed. -/
private theorem mem_support_runWith_countingUniform_simRunAdv (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    (prog : ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α)
    (st : FrostSimState Party G M F) (hst : st.WF) (v : α) (st' : FrostSimState Party G M F)
    (n' : ℕ) (hmem : ((v, st'), n') ∈ (ProbOracleComp.runWith OracleComp.countingUniform
      (simRunAdv a H0 prog st) st.nextIdx).support) :
    n' = st'.nextIdx ∧ st'.log = st.log ∧ st'.WF := by
  refine (fun h => ⟨h.1.1, h.2, h.1.2⟩) (simRunAdv_support_induction OracleComp.countingUniform
    (fun st n => n = st.nextIdx ∧ st.WF) (fun st n x w n' hP _ hw => ⟨?_, hP.2.fresh x w⟩)
    a H0 prog st st.nextIdx ⟨rfl, hst⟩ v st' n' hmem)
  simp only [OracleComp.countingUniform, PMF.mem_support_map_iff, Prod.mk.injEq] at hw
  obtain ⟨_, _, _, rfl⟩ := hw
  exact congrArg (· + 1) hP.1

/-- Couple a lazy salt-`a` run with the counting run of `simRunAdv` on the same program. -/
private theorem bind_lazy_le_bind_counting {β γ : Type} (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    (prog : ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α)
    (st : FrostSimState Party G M F) (n : ℕ) (μ : α × FrostTable Party G M F → PMF β)
    (ν : (α × FrostSimState Party G M F) × ℕ → PMF γ) (b : β) (b' : γ)
    (h : ∀ v st' n', ((v, st'), n') ∈ (ProbOracleComp.runWith OracleComp.countingUniform
      (simRunAdv a H0 prog st) n).support → μ (v, st'.tbl) b ≤ ν ((v, st'), n') b') :
    ((ProbOracleComp.runWith (lazyRealHandler a H0) prog st.tbl).bind μ) b ≤
      ((ProbOracleComp.runWith OracleComp.countingUniform (simRunAdv a H0 prog st) n).bind ν)
        b' := by
  rw [← map_runWith_countingUniform_simRunAdv a H0 prog st n, PMF.bind_map, PMF.bind_apply,
    PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨v, st'⟩, n'⟩ => ?_
  by_cases hmem : ((v, st'), n') ∈ (ProbOracleComp.runWith OracleComp.countingUniform
      (simRunAdv a H0 prog st) n).support
  · exact mul_le_mul_of_nonneg_left (h v st' n' hmem) zero_le
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [hmem]

/-- A verified forgery on a fresh message names a valid indexed query. -/
private theorem forge_step_le {γ β : Type} {Q : ℕ} (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F) {st1 : FrostSimState Party G M F} (hst1 : st1.WF)
    (x : FrostROInput Party G M) (ok : F → Bool) (hok : ∀ c, ok c = true → x.msg ∉ st1.log)
    (hQ : st1.nextIdx + 1 ≤ Q) (out : β) (μ : F × FrostTable Party G M F → PMF γ) (b : γ)
    (hμ : ∀ c t, μ (c, t) b ≤ if ok c then 1 else 0) :
    ((ProbOracleComp.runWith (lazyRealHandler a H0) (ProbOracleComp.query (a, x)) st1.tbl).bind
        μ) b ≤
      ((ProbOracleComp.runWith OracleComp.countingUniform
          (simRunAdv a H0 (ProbOracleComp.query (a, x)) st1 >>= fun p =>
            pure (if ok p.1 then p.2.idx x else none, out)) st1.nextIdx).bind
        fun run => PMF.pure (OracleComp.validIndex Q run.2
          (OracleComp.forkNamedPosition run)).isSome) true := by
  rw [ProbOracleComp.runWith_bind, PMF.bind_bind]
  refine bind_lazy_le_bind_counting a H0 _ st1 _ μ _ b true fun c st2 n2 hmem => ?_
  refine (hμ c st2.tbl).trans ?_
  cases hc : ok c
  · simp
  obtain ⟨rfl, hlog, hst2⟩ := mem_support_runWith_countingUniform_simRunAdv a H0 _ st1 hst1
    c st2 n2 hmem
  have hstep := le_of_mem_support_runWith_countingUniform
    (isQueryBounded_simRunAdv a H0 (IsQueryBounded.query (a, x)) st1) hmem
  have hsome : (st2.idx x).isSome = true :=
    ((hst2.tbl_covered x c (tbl_eq_of_mem_support_simRunAdv_query _ a H0 x st1 hmem)).resolve_right
      (hlog ▸ hok c hc))
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have hjlt := hst2.idx_lt x j hj
  simp [hj, OracleComp.forkNamedPosition, OracleComp.validIndex, hjlt, show j < Q by omega]

end CountingRuns

/-! ### Linking the Simulated Loops to `countingUniform` -/

section SimLink

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Monotonicity of `PMF.bind` evaluated at two possibly different points. -/
private theorem bind_apply_mono {α β γ : Type} (μ : PMF α) {f : α → PMF β} {g : α → PMF γ}
    {b : β} {b' : γ} (h : ∀ x, f x b ≤ g x b') : (μ.bind f) b ≤ (μ.bind g) b' := by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) zero_le

omit [DecidableEq F] [Fintype G] [Fintype Salt] [Nonempty Salt] [Fintype M] in
private theorem prob_simBadLoop_le_countingLoop {Q T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g pk : G)
    (C : Fin (params.threshold + 1) → G) (cs : I → F) (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    ∀ (rem : ℕ) (reply : Option (FrostSignReply Party G F State))
      (st : FrostSimState Party G M F), st.WF → st.nextIdx + ((rem + 1) * T + 1) ≤ Q →
      frostSimBadLoop params I g pk C cs a H0 Badv rem st.log reply st.tbl (true, false) ≤
        ((ProbOracleComp.runWith OracleComp.countingUniform
            (frostSimLoop params I g pk C cs a H0 Badv rem reply st) st.nextIdx).bind
          fun run => PMF.pure (OracleComp.validIndex Q run.2
            (OracleComp.forkNamedPosition run)).isSome) true
  | rem, reply, st, hst, hleQ => by
    rw [frostSimBadLoop, frostSimLoop, ProbOracleComp.runWith_bind, PMF.bind_bind]
    refine bind_lazy_le_bind_counting a H0 _ st _ _ _ _ _ fun resp st1 n1 hmem => ?_
    obtain ⟨rfl, hlog, hst1⟩ := mem_support_runWith_countingUniform_simRunAdv a H0 _ st hst
      resp st1 n1 hmem
    have hstep := le_of_mem_support_runWith_countingUniform
      (isQueryBounded_simRunAdv a H0 (hB _) st) hmem
    have hTle : T ≤ (rem + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos rem)
    cases resp with
    | forge m sig =>
      have hQ : st1.nextIdx + 1 ≤ Q := by omega
      dsimp only
      rw [← ProbOracleComp.runWith_query (lazyRealHandler a H0) (a, .sig pk sig.R m) st1.tbl]
      refine forge_step_le a H0 hst1 (.sig pk sig.R m)
        (fun c => decide (m ∉ st1.log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • pk))
        (fun c hc => ?_) hQ _ _ _ fun c t => ?_
      · exact (of_decide_eq_true hc).1
      · by_cases hd : m ∉ st.log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • pk
        · simp [hd, hlog]
        · simp [hd, hlog]
    | sign quorum m corruptCommits nextState =>
      cases rem with
      | zero => simp
      | succ rem' =>
        by_cases hauth : params.threshold + 1 ≤ quorum.card
        · simp only [hauth, ↓reduceIte, ProbOracleComp.runWith_sample_bind,
            ProbComp.eval_uniform, PMF.bind_bind]
          refine bind_apply_mono _ fun c => bind_apply_mono _ fun rho =>
            bind_apply_mono _ fun e => bind_apply_mono _ fun z => ?_
          split_ifs
          · simp
          · rw [← hlog]
            refine prob_simBadLoop_le_countingLoop params I g pk C cs a H0 hB rem' _ _
              (hst1.writeSession _ _ _ _ _ _ _) ?_
            have h2 : (rem' + 1 + 1) * T = (rem' + 1) * T + T := by ring
            dsimp only
            omega
        · simp [hauth]

omit [DecidableEq F] [Fintype G] [Fintype Salt] [Nonempty Salt] [Fintype M] in
/-- Public link from `frostSimBadLoop` to `OracleComp.countingUniform` on `frostSimProg`. -/
public theorem prob_simBadLoop_le_countingUniform {q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (σ_J : J → F)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    frostSimBadLoop params I g pk
      (Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J)
      (fun i => σ_J ⟨i.val, hIJ i.property⟩) a H0 Badv q [] none (fun _ => none) (true, false) ≤
      (coinLaw (frostSimProg params I J hIJ g pk a H0 σ_J q Badv)).bind (fun ω =>
        ((OracleComp.interpret OracleComp.countingUniform
          (fixCoins (frostSimProg params I J hIJ g pk a H0 σ_J q Badv) ω)).run 0).bind
          fun run => PMF.pure (OracleComp.validIndex ((q + 1) * T + 1) run.2
            (OracleComp.forkNamedPosition run)).isSome) true := by
  simp_rw [← OracleComp.runWith_eq_run_interpret]
  rw [← PMF.bind_bind, coinLaw_bind_runWith_fixCoins]
  exact prob_simBadLoop_le_countingLoop params I g pk _ _ a H0 hB q none FrostSimState.empty
    FrostSimState.wf_empty (by simp [FrostSimState.empty])

omit [DecidableEq F] [Fintype Salt] [Nonempty Salt] in
/-- Public link from the `EUF-KOA` salt-`a` slice to `OracleComp.countingUniform` on
`frostKoaSimProg`. -/
public theorem prob_frostKoaSlice_le_countingUniform {T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (σ_J : J → F)
    {Badv : SaltedFrostKoaOnline F Party G Salt M params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    ((PMF.uniformOfFintype (FrostROInput Party G M → F)).bind fun h =>
      ProbComp.eval ((do
        let C := Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J
        let cs : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
        let (m, sig) ← Badv ⟨C, cs, a⟩
        let c ← ProbOracleComp.query (a, FrostROInput.sig pk sig.R m)
        return decide (sig.salt = a ∧ sig.z • g = sig.R + c • pk)).run
        fun x => pure (plantFrostSlice a H0 h x))) true ≤
      (coinLaw (frostKoaSimProg params I J hIJ g pk a H0 σ_J Badv)).bind (fun ω =>
        ((OracleComp.interpret OracleComp.countingUniform
          (fixCoins (frostKoaSimProg params I J hIJ g pk a H0 σ_J Badv) ω)).run 0).bind
          fun run => PMF.pure (OracleComp.validIndex (T + 1) run.2
            (OracleComp.forkNamedPosition run)).isSome) true := by
  refine le_trans (congrArg (fun ν : PMF Bool => ν true)
    (runWith_lazyReal_eq_uniform a H0 _ (fun _ => none))).symm.le ?_
  simp_rw [← OracleComp.runWith_eq_run_interpret]
  rw [← PMF.bind_bind, coinLaw_bind_runWith_fixCoins, frostKoaSimProg]
  dsimp only
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_bind]
  refine bind_lazy_le_bind_counting a H0 _ FrostSimState.empty 0 _ _ _ _
    fun ⟨m, sig⟩ st1 n1 hmem => ?_
  obtain ⟨rfl, hlog, hst1⟩ := mem_support_runWith_countingUniform_simRunAdv a H0 _ _
    FrostSimState.wf_empty _ st1 n1 hmem
  have hstep := le_of_mem_support_runWith_countingUniform
    (isQueryBounded_simRunAdv a H0 (hB _) FrostSimState.empty) hmem
  have hQ : st1.nextIdx + 1 ≤ T + 1 := by
    simp only [zero_add] at hstep
    omega
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  dsimp only
  refine forge_step_le a H0 hst1 (.sig pk sig.R m)
    (fun c => decide (sig.salt = a ∧ sig.z • g = sig.R + c • pk))
    (fun c _ => by simp [hlog, FrostSimState.empty, FrostROInput.msg]) hQ _ _ _ fun c t => ?_
  by_cases hd : sig.salt = a ∧ sig.z • g = sig.R + c • pk
  · simp [hd]
  · simp [hd]

end SimLink

end Cslib.Crypto.AIROM.SaltedFROST.Internal
