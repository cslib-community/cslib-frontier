/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimProg

/-!
# Support Induction for the Salted FROST Indexed Runner

Handler-generic support lemmas for `simRunAdv`: a relation between the simulator state and the
state of any stateful handler that every fresh indexed query preserves holds at the end of the
run, and a single salt-`a` query leaves its answer cached in the table.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.simRunAdv_support_induction`: support induction.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.tbl_eq_of_mem_support_simRunAdv_query`: cached answer.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.ProbOracleComp

/-! ### Support Induction for `simRunAdv` -/

section SupportInduction

variable {Party G Salt M F α σ : Type}
  [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M] [DecidableEq Salt]

/-- Support induction for `simRunAdv` against any stateful handler `O`: a relation `P` between
the simulator state and the handler state that every fresh indexed query preserves holds at the
end of the run, and the signed-message log is unchanged. -/
public theorem simRunAdv_support_induction (O : FrostROInput Party G M → σ → PMF (F × σ))
    (P : FrostSimState Party G M F → σ → Prop)
    (hfresh : ∀ st s x w s', P st s → st.tbl x = none → (w, s') ∈ (O x s).support →
      P { tbl := Function.update st.tbl x (some w)
          idx := Function.update st.idx x (some st.nextIdx)
          nextIdx := st.nextIdx + 1
          log := st.log } s')
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (prog : ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α) :
    ∀ st s, P st s → ∀ v st' s',
      ((v, st'), s') ∈ (ProbOracleComp.runWith O (simRunAdv a H0 prog st) s).support →
        P st' s' ∧ st'.log = st.log := by
  induction prog using ProbOracleComp.induction with
  | pure v =>
    intro st s hP v' st' s' hmem
    rw [simRunAdv_pure, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmem
    simp only [Prod.mk.injEq] at hmem
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hmem
    exact ⟨hP, rfl⟩
  | sample_bind k cont ih =>
    intro st s hP v' st' s' hmem
    rw [simRunAdv_sample_bind, ProbOracleComp.runWith_sample_bind,
      PMF.mem_support_bind_iff] at hmem
    obtain ⟨c, -, hc⟩ := hmem
    exact ih c st s hP v' st' s' hc
  | query_bind q cont ih =>
    obtain ⟨a', x⟩ := q
    intro st s hP v' st' s' hmem
    by_cases ha : a' = a
    · subst ha
      cases htx : st.tbl x with
      | some w =>
        rw [simRunAdv_query_bind_of_some a' H0 cont htx] at hmem
        exact ih w st s hP v' st' s' hmem
      | none =>
        rw [simRunAdv_query_bind_of_none a' H0 cont htx, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
        obtain ⟨⟨w, s1⟩, hw, hrest⟩ := hmem
        exact ih w _ s1 (hfresh st s x w s1 hP htx hw) v' st' s' hrest
    · rw [simRunAdv_query_bind_of_ne a H0 ha x cont st] at hmem
      exact ih _ st s hP v' st' s' hmem

/-- After any handler run of a single salt-`a` query, the table caches the returned answer. -/
public theorem tbl_eq_of_mem_support_simRunAdv_query (O : FrostROInput Party G M → σ → PMF (F × σ))
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (x : FrostROInput Party G M)
    (st : FrostSimState Party G M F) {s : σ} {c : F} {st2 : FrostSimState Party G M F} {s2 : σ}
    (hmem : ((c, st2), s2) ∈
      (ProbOracleComp.runWith O (simRunAdv a H0 (ProbOracleComp.query (a, x)) st) s).support) :
    st2.tbl x = some c := by
  rw [← bind_pure (ProbOracleComp.query (a, x))] at hmem
  cases htx : st.tbl x with
  | some v =>
    rw [simRunAdv_query_bind_of_some a H0 _ htx, simRunAdv_pure, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hmem
    simp only [Prod.mk.injEq] at hmem
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hmem
    exact htx
  | none =>
    rw [simRunAdv_query_bind_of_none a H0 _ htx, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨v, s1⟩, -, hrest⟩ := hmem
    rw [simRunAdv_pure, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hrest
    simp only [Prod.mk.injEq] at hrest
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hrest
    simp

end SupportInduction

end Cslib.Crypto.AIROM.SaltedFROST.Internal
