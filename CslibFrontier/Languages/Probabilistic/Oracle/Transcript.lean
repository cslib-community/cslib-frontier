/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Transcript

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Transcripts of randomized programs

The typed transcript of a program with private coins records only its external requests: private
samples use the other component of `OracleComp.sumHandler` and do not enter the log. Forgetting
the log recovers the original execution, and an existing log is an untouched suffix of the new one.

## Main results

* `Cslib.ProbOracleComp.run_interpret_withTranscript`: forgetting the log preserves full state.
* `Cslib.ProbOracleComp.run_interpret_withTranscript_append`: retain an existing transcript suffix.
* `Cslib.ProbOracleComp.mem_support_withTranscript_bind`: split a logged `bind` into prefix and
  suffix logs.
* `Cslib.ProbOracleComp.mem_support_withTranscript_map`: extract the unmapped run from a logged
  `map`.
* `Cslib.ProbOracleComp.mem_support_withTranscript_sample`: private samples log no external call.

## References

Adapts Languages/Probabilistic/Transcript.lean from the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, reusing its typed log and the general simulation API.
-/

public section

namespace Cslib.ProbOracleComp

open OracleComp

variable {Query α State : Type} {Response : Query → Type}

/-- Forgetting the external log preserves the joint result and complete oracle state. -/
theorem run_interpret_withTranscript (oracle : (q : Query) → StateT State PMF (Response q))
    (program : ProbOracleComp Response α) (s : State) (transcript : Transcript Response) :
    (ProbOracleComp.runWith (withTranscript oracle) program (s, transcript)).map
        (fun (result, state) => (result, state.1)) =
      ProbOracleComp.runWith oracle program s := by
  apply ProbOracleComp.runWith_map_state (withTranscript oracle) oracle Prod.fst
  intro q state
  simp only [withTranscript, PMF.map_comp, Function.comp_def, Prod.mk.eta]
  exact PMF.map_id _

/-- Fresh external observations are prepended to an existing transcript. Private draws do not
change either part of the log. -/
theorem run_interpret_withTranscript_append
    (oracle : (q : Query) → StateT State PMF (Response q)) (program : ProbOracleComp Response α)
    (s : State) (transcript : Transcript Response) :
    ProbOracleComp.runWith (withTranscript oracle) program (s, transcript) =
      (ProbOracleComp.runWith (withTranscript oracle) program (s, [])).map
        (fun (result, state, fresh) => (result, state, fresh ++ transcript)) := by
  symm
  apply ProbOracleComp.runWith_map_state (withTranscript oracle) (withTranscript oracle)
    (fun state => (state.1, state.2 ++ transcript))
  intro q state
  simp [withTranscript, PMF.map_comp, Function.comp_def]

/-- Every supported run of `p >>= k` against a logged oracle splits into a logged prefix of `p`
from the initial state and a logged suffix of `k a` from the intermediate state (`tr₂ ++ tr₁`
since `withTranscript` prepends fresh entries). -/
theorem mem_support_withTranscript_bind {β : Type}
    (oracle : (q : Query) → StateT State PMF (Response q))
    (p : ProbOracleComp Response α) (k : α → ProbOracleComp Response β)
    {s s' : State} {res : β} {tr : Transcript Response}
    (hmem : (res, s', tr) ∈
      (ProbOracleComp.runWith (withTranscript oracle) (p >>= k) (s, [])).support) :
    ∃ a s₁ tr₁ tr₂,
      (a, s₁, tr₁) ∈ (ProbOracleComp.runWith (withTranscript oracle) p (s, [])).support ∧
      (res, s', tr₂) ∈
        (ProbOracleComp.runWith (withTranscript oracle) (k a) (s₁, [])).support ∧
      tr = tr₂ ++ tr₁ := by
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨a, s₁, tr₁⟩, h₁, h₂⟩ := hmem
  change (res, s', tr) ∈
    (ProbOracleComp.runWith (withTranscript oracle) (k a) (s₁, tr₁)).support at h₂
  rw [run_interpret_withTranscript_append, PMF.mem_support_map_iff] at h₂
  obtain ⟨⟨res', s₂, tr₂⟩, h₂', heq⟩ := h₂
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  exact ⟨a, s₁, tr₁, tr₂, h₁, h₂', rfl⟩

/-- Mapping over a program against a logged oracle preserves the final state and transcript. -/
theorem mem_support_withTranscript_map {β : Type}
    (oracle : (q : Query) → StateT State PMF (Response q))
    (f : α → β) (p : ProbOracleComp Response α) {s s' : State} {res : β}
    {tr : Transcript Response}
    (hmem : (res, s', tr) ∈
      (ProbOracleComp.runWith (withTranscript oracle) (f <$> p) (s, [])).support) :
    ∃ a, f a = res ∧ (a, s', tr) ∈
      (ProbOracleComp.runWith (withTranscript oracle) p (s, [])).support := by
  rw [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨a, s₁, tr₁⟩, h₁, heq⟩ := hmem
  simp only [Prod.map, id_eq, Prod.mk.injEq] at heq
  obtain ⟨hfa, rfl, rfl⟩ := heq
  exact ⟨a, hfa, h₁⟩

/-- A private sample against a logged oracle logs no external call and preserves the state. -/
theorem mem_support_withTranscript_sample
    (oracle : (q : Query) → StateT State PMF (Response q))
    (c : ProbComp α) {s s' : State} {a : α} {tr : Transcript Response}
    (hmem : (a, s', tr) ∈
      (ProbOracleComp.runWith (withTranscript oracle) (sample c) (s, [])).support) :
    a ∈ (ProbComp.eval c).support ∧ s' = s ∧ tr = [] := by
  simp only [ProbOracleComp.runWith_sample, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
  obtain ⟨a', ha', rfl, rfl, rfl⟩ := hmem
  exact ⟨ha', rfl, rfl⟩

end Cslib.ProbOracleComp
