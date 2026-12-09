/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# A run against a machine, run against a stateful oracle

A program run against an interactive machine (`Machine.runFrom`) calls the machine's imports. Run
against a stateful oracle answering those imports (`ProbOracleComp.runWith`), it is one run of the
program against the stateful oracle on the joint state of the machine and the outer oracle that
answers each call by the machine's activation run against the outer oracle
(`Machine.runWith_runFrom`).

So a fact about a program stated against every stateful oracle holds for the program run against
any machine. This file carries two such facts, the hypotheses of an exact kernel step
(`QMachine.run_eq_of_kernel`): a kernel step (`Machine.kernel_step_runFrom`, the twin of
`QMachine.kernel_step_simulate`) and an invariant of the final states
(`Machine.kernel_keep_runFrom`).

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.runWith_runFrom`: a run against a machine, run against a
  stateful oracle, is one run on the joint state.
* `Cslib.Crypto.Protocols.UC.Machine.kernel_step_runFrom`,
  `Cslib.Crypto.Protocols.UC.Machine.kernel_keep_runFrom`: the kernel step and invariant hypotheses
  are closed under running against any machine.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

variable {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}

/-- **A run against a machine, run against a stateful oracle**, is one run against the stateful
oracle on the joint state of the machine and the outer oracle that answers each call by the
machine's activation run against the outer oracle. `ProbOracleComp.runWith_run_interpret` for
`Machine.runFrom`. -/
theorem runWith_runFrom {β τ : Type} (B : Machine I E) (oracle : (q : ιI) → StateT τ PMF (I q))
    (p : ProbOracleComp E β) (s : B.State) (t : τ) :
    ProbOracleComp.runWith oracle (B.runFrom p s) t =
      (ProbOracleComp.runWith (fun q (st : B.State × τ) =>
          (ProbOracleComp.runWith oracle ((B.handle q).run st.1) st.2).map
            (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))) p (s, t)).map
        (fun ⟨a, b, c⟩ => ((a, b), c)) :=
  ProbOracleComp.runWith_run_interpret B.handle oracle p s t

/-- **Kernel steps are closed under running against a machine**: if drawing a state from `ν` and
running `p₁` from it has, against every stateful oracle, the law of running `p₂` and then drawing
from `μ` at the reached state, the same holds for the two programs run against any machine `B`,
from any state `h` of `B`, with `B`'s final state carried along. The twin of
`QMachine.kernel_step_simulate`. -/
theorem kernel_step_runFrom {σ₁ σ₂ β : Type} (B : Machine I E) (ν : PMF σ₁) (μ : σ₂ → PMF σ₁)
    (p₁ : σ₁ → ProbOracleComp E (β × σ₁)) (p₂ : ProbOracleComp E (β × σ₂))
    (hp : ∀ {τ : Type} (oracle : (q : ιE) → StateT τ PMF (E q)) (t : τ),
      ν.bind (fun s₁ => ProbOracleComp.runWith oracle (p₁ s₁) t) =
        (ProbOracleComp.runWith oracle p₂ t).bind fun ((r, s'), t') =>
          (μ s').map fun s₁ => ((r, s₁), t'))
    {τ : Type} (oracle : (q : ιI) → StateT τ PMF (I q)) (h : B.State) (t : τ) :
    ν.bind (fun s₁ => ProbOracleComp.runWith oracle (B.runFrom (p₁ s₁) h) t) =
      (ProbOracleComp.runWith oracle (B.runFrom p₂ h) t).bind fun (((r, s'), h'), t') =>
        (μ s').map fun s₁ => (((r, s₁), h'), t') := by
  simp only [runWith_runFrom]
  rw [← PMF.map_bind, hp, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun x => ?_)
  rcases x with ⟨⟨r, s'⟩, h', t'⟩
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

/-- **Invariants of a program are invariants below every machine**: if every reachable final
state of `p` satisfies `P` against every stateful oracle, so does every reachable final state of
`p` run against any machine `B`. -/
theorem kernel_keep_runFrom {σ β : Type} (B : Machine I E) (p : ProbOracleComp E (β × σ))
    (P : σ → Prop)
    (hp : ∀ {τ : Type} (oracle : (q : ιE) → StateT τ PMF (E q)) (t : τ),
      ∀ r s' t', ((r, s'), t') ∈ (ProbOracleComp.runWith oracle p t).support → P s')
    {τ : Type} (oracle : (q : ιI) → StateT τ PMF (I q)) (h : B.State) (t : τ)
    (r : β) (s' : σ) (h' : B.State) (t' : τ)
    (hx : (((r, s'), h'), t') ∈ (ProbOracleComp.runWith oracle (B.runFrom p h) t).support) :
    P s' := by
  rw [runWith_runFrom, PMF.mem_support_map_iff] at hx
  obtain ⟨⟨⟨r₀, s₀⟩, h₀, t₀⟩, hmem, heq⟩ := hx
  have hs : s₀ = s' := congrArg (fun x => x.1.1.2) heq
  subst hs
  exact hp _ (h, t) r₀ s₀ (h₀, t₀) hmem

end Cslib.Crypto.Protocols.UC.Machine
