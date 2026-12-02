/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Linking
import CslibFrontier.Probability.PMF.Bind

/-!
# Relating two machines through a state kernel

Two machines over the same export interface can hold the same information in different
shapes. A typical case is a machine that samples a value when it starts and a machine that
samples the value only when it is first needed. No function between the two state spaces
relates such a pair, because a state of the first machine contains a value that the second
has not drawn yet. A *kernel* does: a map sending each state of the second machine to a
distribution over states of the first, which records the law of the values still to be
drawn.

This file shows that a kernel which commutes with every activation, on the states satisfying
an invariant that activations preserve, commutes with the run of every program, and that two
machines related in this way give every program the same outcome distribution. The
statements are exact equalities of outcome distributions, with no error term. They are
bookkeeping lemmas for the machine model of this library and are not taken from the
literature.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_kernel`: the kernel commutes with running
  a program from a state satisfying the invariant.
* `Cslib.Crypto.Protocols.UC.Machine.eval_run_eq_of_kernel`: two machines related by a kernel
  give every program the same outcome distribution.
* `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_query_bind`: bind and single-query
  stepping laws for `closeEval (M.runFrom · s)`.
* `Cslib.Crypto.Protocols.UC.Machine.mem_support_closeEval_runFrom_absorbing`: absorbing state
  predicates are preserved in the support of any closed-machine run.
* `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_dead_eq`: dead-state relational coupling
  for two closed machines collapsing dead branches to a fixed distribution `bot`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework whose executions
  the machines of this library model. The lemmas of this file are not results of that text.
-/

public section

namespace Cslib.Crypto.Protocols.UC

namespace Machine

variable {ιE : Type} {E : ιE → Type} {α : Type}

/-- A coin activation returns a uniform sample and leaves the state unchanged. -/
private theorem closeEval_handler_coin (M : Machine OracleSpec.empty E) (k : ℕ)
    (s : M.State) :
    closeEval ((M.handler (.inl k)).run s) =
      (ProbComp.unifFin k).eval.bind fun a => PMF.pure (a, s) := by
  change closeEval ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) = _
  rw [StateT.run_lift, closeEval_bind, closeEval_sample]
  rfl

/-- The kernel equation and the preservation of the invariant for every activation of the
handler of a machine, coin activations included. -/
private theorem handler_kernel (M₁ M₂ : Machine OracleSpec.empty E) (Inv : M₂.State → Prop)
    (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s →
      (μ s).bind (fun s₁ => closeEval ((M₁.handle q).run s₁)) =
        (closeEval ((M₂.handle q).run s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (keep : ∀ (q : ιE) (s : M₂.State), Inv s →
      ∀ y ∈ (closeEval ((M₂.handle q).run s)).support, Inv y.2)
    (q : ℕ ⊕ ιE) (s : M₂.State) (hs : Inv s) :
    ((μ s).bind (fun s₁ => closeEval ((M₁.handler q).run s₁)) =
        (closeEval ((M₂.handler q).run s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁)) ∧
      ∀ y ∈ (closeEval ((M₂.handler q).run s)).support, Inv y.2 := by
  rcases q with k | e
  · refine ⟨?_, fun y hy => ?_⟩
    · refine (congrArg (PMF.bind (μ s))
        (funext fun s₁ => closeEval_handler_coin M₁ k s₁)).trans ?_
      rw [closeEval_handler_coin, PMF.bind_bind]
      refine (PMF.bind_comm _ _ _).trans ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
      rw [PMF.pure_bind]
      rfl
    · rw [closeEval_handler_coin] at hy
      obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      rw [(PMF.mem_support_pure_iff _ _).mp ha]
      exact hs
  · exact ⟨step e s hs, keep e s hs⟩

/-- **Kernel intertwining for runs.** Let `μ` send each state of `M₂` to a distribution over
states of `M₁`. Suppose that on every state `s` of `M₂` satisfying `Inv`, drawing a state of
`M₁` from `μ s` and then running an activation of `M₁` gives the same joint distribution of
reply and state as running the activation of `M₂` from `s` and then drawing the state of
`M₁` from `μ` at the new state (`step`), and that activations of `M₂` preserve `Inv`
(`keep`). Then the same holds with any program in place of a single activation.

A relation between single states cannot express this when one machine samples early what
the other samples late: the kernel carries the distribution of the values not drawn yet. -/
theorem closeEval_runFrom_kernel (M₁ M₂ : Machine OracleSpec.empty E) (Inv : M₂.State → Prop)
    (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s →
      (μ s).bind (fun s₁ => closeEval ((M₁.handle q).run s₁)) =
        (closeEval ((M₂.handle q).run s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (keep : ∀ (q : ιE) (s : M₂.State), Inv s →
      ∀ y ∈ (closeEval ((M₂.handle q).run s)).support, Inv y.2)
    (program : ProbOracleComp E α) (s : M₂.State) (hs : Inv s) :
    (μ s).bind (fun s₁ => closeEval (M₁.runFrom program s₁)) =
      (closeEval (M₂.runFrom program s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁) := by
  induction program using OracleComp.induction generalizing s with
  | pure a =>
    change (μ s).bind (fun s₁ => PMF.pure (a, s₁)) =
      (PMF.pure (a, s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁)
    rw [PMF.pure_bind]
    rfl
  | query_bind q cont ih =>
    obtain ⟨hq, hkeep⟩ := handler_kernel M₁ M₂ Inv μ step keep q s hs
    simp only [PFunctor.FreeM.bind_eq_bind, runFrom_bind, runFrom_call, closeEval_bind]
    rw [← PMF.bind_bind, hq, PMF.bind_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    exact (PMF.bind_map _ _ _).trans (ih y.1 y.2 (hkeep y hy))

/-- The outcome distribution of a run: draw the initial state, run the program from it and
forget the final state. -/
private theorem eval_run_eq (M : Machine OracleSpec.empty E) (program : ProbOracleComp E α) :
    (M.run program).eval =
      M.init.eval.bind fun s => (closeEval (M.runFrom program s)).map Prod.fst := by
  change closeEval (M.link program) = _
  simp only [link, closeEval_bind, closeEval_sample, closeEval_map]

/-- Two machines related by a kernel as in `Machine.closeEval_runFrom_kernel` give every
program the same outcome distribution, provided the kernel carries the initial distribution
of `M₂` to that of `M₁` (`init`) and every initial state of `M₂` satisfies the invariant
(`hinit`). -/
theorem eval_run_eq_of_kernel (M₁ M₂ : Machine OracleSpec.empty E) (Inv : M₂.State → Prop)
    (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s →
      (μ s).bind (fun s₁ => closeEval ((M₁.handle q).run s₁)) =
        (closeEval ((M₂.handle q).run s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (keep : ∀ (q : ιE) (s : M₂.State), Inv s →
      ∀ y ∈ (closeEval ((M₂.handle q).run s)).support, Inv y.2)
    (init : M₁.init.eval = M₂.init.eval.bind μ)
    (hinit : ∀ s ∈ M₂.init.eval.support, Inv s)
    (program : ProbOracleComp E α) :
    (M₁.run program).eval = (M₂.run program).eval := by
  rw [eval_run_eq, eval_run_eq, init, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  have h := congrArg (PMF.map Prod.fst)
    (closeEval_runFrom_kernel M₁ M₂ Inv μ step keep program s (hinit s hs))
  have hc : ∀ y : α × M₂.State,
      (μ y.2).map (Prod.fst ∘ fun s₁ => (y.1, s₁)) = PMF.pure y.1 :=
    fun y => PMF.bind_const (μ y.2) (PMF.pure y.1)
  simp only [PMF.map_bind, PMF.map_comp, hc] at h
  exact h

/-- Running `p >>= k` on a closed machine `M` evaluates to binding `closeEval (M.runFrom p s)`
with the continuation run. -/
theorem closeEval_runFrom_bind {β : Type} (M : Machine OracleSpec.empty E)
    (p : ProbOracleComp E α) (k : α → ProbOracleComp E β) (s : M.State) :
    closeEval (M.runFrom (p >>= k) s) =
      (closeEval (M.runFrom p s)).bind fun x => closeEval (M.runFrom (k x.1) x.2) := by
  rw [runFrom_bind, closeEval_bind]

/-- Running `ProbOracleComp.query q >>= k` on a closed machine `M` evaluates to binding the
single-step handler distribution `closeEval ((M.handle q).run s)` with the continuation run. -/
theorem closeEval_runFrom_query_bind {β : Type} (M : Machine OracleSpec.empty E)
    (q : ιE) (k : E q → ProbOracleComp E β) (s : M.State) :
    closeEval (M.runFrom (ProbOracleComp.query (spec := E) q >>= k) s) =
      (closeEval ((M.handle q).run s)).bind fun x => closeEval (M.runFrom (k x.1) x.2) := by
  rw [closeEval_runFrom_bind, runFrom_query]

/-- If a state predicate `P` is absorbing under every activation of a closed machine `M`, then
every final state in the support of `M.runFrom prog s` satisfies `P` whenever `s` does. -/
theorem mem_support_closeEval_runFrom_absorbing (M : Machine OracleSpec.empty E)
    (P : M.State → Prop)
    (hkeep : ∀ (q : ιE) (s : M.State), P s →
      ∀ x ∈ (closeEval ((M.handle q).run s)).support, P x.2)
    (prog : ProbOracleComp E α) (s : M.State) (hs : P s)
    {x : α × M.State} (hx : x ∈ (closeEval (M.runFrom prog s)).support) : P x.2 :=
  (mem_support_closeEval_runFrom_invariant M (fun _ => True) (fun a b => P a → P b)
    (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) s hx
    fun q s' _ _ hy hp => hkeep q s' hp _ hy) hs

private theorem closeEval_runFrom_dead_const {δ : Type} (M : Machine OracleSpec.empty E)
    (dead : M.State → Bool) (bot : PMF δ)
    (hkeep : ∀ (q : ιE) (s : M.State), dead s = true →
      ∀ x ∈ (closeEval ((M.handle q).run s)).support, dead x.2 = true)
    (prog : ProbOracleComp E α) (s : M.State) (hs : dead s = true)
    (f : α × M.State → PMF δ) (hf : ∀ x, dead x.2 = true → f x = bot) :
    (closeEval (M.runFrom prog s)).bind f = bot :=
  (Probability.PMF.bind_congr_on_support _ _ _ fun x hx =>
    hf x (mem_support_closeEval_runFrom_absorbing M (fun s => dead s = true) hkeep prog s hs
      hx)).trans (PMF.bind_const _ bot)

/-- **Dead-state relational coupling** for two closed machines `M₁`, `M₂` sharing an export
interface `E`: if `dead₁`, `dead₂` are absorbing boolean flags and every `Inv`-satisfying query
from live `R`-related states agrees on continuations that collapse dead states to `bot`, then
running any `Inv`-safe program agrees on such continuations. -/
theorem closeEval_runFrom_dead_eq {δ : Type} (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : ιE → Prop) (R : M₁.State → M₂.State → Prop)
    (dead₁ : M₁.State → Bool) (dead₂ : M₂.State → Bool) (bot : PMF δ)
    (prog : ProbOracleComp E α)
    (hinv : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv) prog)
    (s₁ : M₁.State) (s₂ : M₂.State) (hR : R s₁ s₂)
    (hd₁ : dead₁ s₁ = false) (hd₂ : dead₂ s₂ = false)
    (f₁ : α × M₁.State → PMF δ) (f₂ : α × M₂.State → PMF δ)
    (hf₁ : ∀ x, dead₁ x.2 = true → f₁ x = bot) (hf₂ : ∀ x, dead₂ x.2 = true → f₂ x = bot)
    (hfeq : ∀ a s₁' s₂', dead₁ s₁' = false → dead₂ s₂' = false → R s₁' s₂' →
      f₁ (a, s₁') = f₂ (a, s₂'))
    (hkeep₁ : ∀ (q : ιE) (s : M₁.State), dead₁ s = true →
      ∀ x ∈ (closeEval ((M₁.handle q).run s)).support, dead₁ x.2 = true)
    (hkeep₂ : ∀ (q : ιE) (s : M₂.State), dead₂ s = true →
      ∀ x ∈ (closeEval ((M₂.handle q).run s)).support, dead₂ x.2 = true)
    (hstep : ∀ (q : ιE) (s₁' : M₁.State) (s₂' : M₂.State),
      Inv q → R s₁' s₂' → dead₁ s₁' = false → dead₂ s₂' = false →
      ∀ (k₁ : E q × M₁.State → PMF δ) (k₂ : E q × M₂.State → PMF δ),
        (∀ x, dead₁ x.2 = true → k₁ x = bot) →
        (∀ x, dead₂ x.2 = true → k₂ x = bot) →
        (∀ r t₁ t₂, dead₁ t₁ = false → dead₂ t₂ = false → R t₁ t₂ →
          k₁ (r, t₁) = k₂ (r, t₂)) →
        (closeEval ((M₁.handle q).run s₁')).bind k₁ =
          (closeEval ((M₂.handle q).run s₂')).bind k₂) :
    (closeEval (M₁.runFrom prog s₁)).bind f₁ = (closeEval (M₂.runFrom prog s₂)).bind f₂ := by
  induction prog using OracleComp.induction generalizing s₁ s₂ with
  | pure a =>
    exact (PMF.pure_bind _ _).trans ((hfeq a s₁ s₂ hd₁ hd₂ hR).trans (PMF.pure_bind _ _).symm)
  | query_bind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hinv
    simp only [PFunctor.FreeM.bind_eq_bind, closeEval_runFrom_bind, runFrom_call, PMF.bind_bind]
    rcases q with k | e
    · rw [closeEval_handler_coin M₁ k s₁, closeEval_handler_coin M₂ k s₂,
        PMF.bind_bind, PMF.bind_bind]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by
        rw [PMF.pure_bind, PMF.pure_bind]; exact ih r (hcont r) s₁ s₂ hR hd₁ hd₂
    · exact hstep e s₁ s₂ hq hR hd₁ hd₂ _ _
        (fun x hx => closeEval_runFrom_dead_const M₁ dead₁ bot hkeep₁ (cont x.1) x.2 hx f₁ hf₁)
        (fun x hx => closeEval_runFrom_dead_const M₂ dead₂ bot hkeep₂ (cont x.1) x.2 hx f₂ hf₂)
        (fun r t₁ t₂ ht₁ ht₂ hRt => ih r (hcont r) t₁ t₂ hRt ht₁ ht₂)

end Machine

end Cslib.Crypto.Protocols.UC
