/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Crypto.Protocols.UC.Machine.RunWith
import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-!
# Exact kernel steps through a composition

`QMachine.run_eq_of_kernel` compares two **closed** machines. A machine with imports, composed with
a closed machine `H` whose internals are not opened, is closed; this file carries the kernel step
hypothesis of `run_eq_of_kernel` from the two machines with imports to the two compositions, for
every `H`.

The step hypothesis is the one of `run_eq_of_kernel`, with the oracle ranging over every stateful
oracle on the machines' **full** port sets `QPorts (O ⊕ LE q) LI I`: it answers device operations
and import calls together. An activation of `M.comp H` is `M`'s activation run against `H` placed
below it (`QMachine.comp_handle_run_below`), and such a run, against a stateful oracle, is a run of
`M`'s activation against a stateful oracle on the joint state of `H` and the outer oracle
(`Machine.runWith_runFrom`). So the hypothesis for `M` gives the hypothesis for `M.comp H`, with
the kernel extended by the identity on `H`'s state (`QMachine.kernel_step_comp`,
`QMachine.kernel_keep_comp`).

## Main results

* `QMachine.kernel_step_comp`, `QMachine.kernel_keep_comp`: the hypotheses for `M`, for `M.comp H`
  (any `H`, with or without imports).
* `QMachine.comp_init_eval_kernel`: the initial law of a composition is a kernel image when the
  outer machine's is.
* `QMachine.run_comp_eq_of_kernel`: **the kernel step through `comp`** for every closed `H`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

namespace QMachine

/-! ### The hypotheses through `comp` -/

section Comp

variable {O OH : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LJ : ιJ → Type}
  {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type}

/-- **The kernel step through `comp`**: the step hypothesis of `QMachine.run_eq_of_kernel` for two
machines with imports, at a state `s` of the second, against every stateful oracle on their full
port sets, gives the step hypothesis for their compositions with any `H`, at `(s, h)`, against every
stateful oracle on the compositions' port sets, with the kernel extended by the identity on `H`'s
state. -/
theorem kernel_step_comp (M₁ M₂ : QMachine O LJ J LE E) (H : QMachine OH LI I LJ J)
    (μ : M₂.State → PMF M₁.State) (q : ιE) (s : M₂.State)
    (step : ∀ {τ : Type} (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LJ J x)) (t : τ),
      (μ s).bind (fun s₁ => ProbOracleComp.runWith oracle ((M₁.handle q).run s₁) t) =
        (ProbOracleComp.runWith oracle ((M₂.handle q).run s) t).bind fun ((r, s'), t') =>
          (μ s').map fun s₁ => ((r, s₁), t'))
    (h : H.State) {τ : Type}
    (oracle : (x : _) → StateT τ PMF (QPorts ((O ⊕ OH) ⊕ LE q) LI I x)) (t : τ) :
    ((μ s).map (·, h)).bind
        (fun s₁ => ProbOracleComp.runWith oracle (((M₁.comp H).handle q).run s₁) t) =
      (ProbOracleComp.runWith oracle (((M₂.comp H).handle q).run (s, h)) t).bind
        fun ((r, s'), t') => ((μ s'.1).map (·, s'.2)).map fun s₁ => ((r, s₁), t') := by
  have hB := Machine.kernel_step_runFrom (H.below O (Function.Embedding.refl _)) (μ s) μ
    (fun s₁ => (M₁.handle q).run s₁) ((M₂.handle q).run s) step oracle h t
  have e₁ : (fun s₁ => ProbOracleComp.runWith oracle (((M₁.comp H).handle q).run s₁) t) =
      fun s₁ => (ProbOracleComp.runWith oracle ((H.below O (Function.Embedding.refl _)).runFrom
        ((M₁.handle q).run s₁.1) s₁.2) t).map (Prod.map (Equiv.prodAssoc _ _ _) id) :=
    funext fun s₁ => by rw [QMachine.comp_handle_run_below, ProbOracleComp.runWith_map]
  rw [e₁, QMachine.comp_handle_run_below, ProbOracleComp.runWith_map, PMF.bind_map, PMF.bind_map]
  calc (μ s).bind ((fun s₁ => (ProbOracleComp.runWith oracle
          ((H.below O (Function.Embedding.refl _)).runFrom ((M₁.handle q).run s₁.1) s₁.2) t).map
          (Prod.map (Equiv.prodAssoc _ _ _) id)) ∘ (·, h))
      = ((μ s).bind fun s₁ => ProbOracleComp.runWith oracle
          ((H.below O (Function.Embedding.refl _)).runFrom ((M₁.handle q).run s₁) h) t).map
          (Prod.map (Equiv.prodAssoc _ _ _) id) := by
        rw [PMF.map_bind]
        rfl
    _ = _ := by
        rw [hB, PMF.map_bind]
        refine congrArg _ (funext fun x => ?_)
        rcases x with ⟨⟨⟨r, s'⟩, h'⟩, t'⟩
        simp only [Function.comp_apply, PMF.map_comp]
        rfl

/-- **The invariant through `comp`**: the invariant hypothesis of `QMachine.run_eq_of_kernel` for
a machine with imports, at a state `s`, gives the invariant hypothesis on the first component for
its composition with any `H`, at `(s, h)`. -/
theorem kernel_keep_comp (M : QMachine O LJ J LE E) (H : QMachine OH LI I LJ J)
    (Inv : M.State → Prop) (q : ιE) (s : M.State)
    (keep : ∀ {τ : Type} (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LJ J x)) (t : τ),
      ∀ r s' t', ((r, s'), t') ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support →
        Inv s')
    (h : H.State) {τ : Type}
    (oracle : (x : _) → StateT τ PMF (QPorts ((O ⊕ OH) ⊕ LE q) LI I x)) (t : τ)
    (r : E q) (s' : (M.comp H).State) (t' : τ)
    (hx : ((r, s'), t') ∈
      (ProbOracleComp.runWith oracle (((M.comp H).handle q).run (s, h)) t).support) :
    Inv s'.1 := by
  rw [QMachine.comp_handle_run_below, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hx
  obtain ⟨⟨⟨⟨r₀, s₀⟩, h₀⟩, t₀⟩, hmem, heq⟩ := hx
  have hs : s₀ = s'.1 := congrArg (fun x => x.1.2.1) heq
  rw [← hs]
  exact Machine.kernel_keep_runFrom (H.below O (Function.Embedding.refl _)) ((M.handle q).run s)
    Inv keep oracle h t r₀ s₀ h₀ t₀ hmem

/-- The initial law of a composition is a kernel image when the outer machine's is. -/
theorem comp_init_eval_kernel (M₁ M₂ : QMachine O LJ J LE E) (H : QMachine OH LI I LJ J)
    (μ : M₂.State → PMF M₁.State) (init : M₁.init.eval = M₂.init.eval.bind μ) :
    (M₁.comp H).init.eval =
      (M₂.comp H).init.eval.bind fun st => (μ st.1).map (·, st.2) := by
  rw [comp_init_eval, comp_init_eval, init, PMF.bind_bind]
  refine congrArg _ (funext fun sH => ?_)
  rw [PMF.bind_map, PMF.map_bind]
  rfl

end Comp

/-! ### The exact step -/

section Run

variable {O OH : Type} [Wires O] [Wires OH] {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LE : ιE → Type} {E : ιE → Type} {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
  [DecidableEq Ref] {α : Type}

/-- **Kernel intertwining through `comp`**, `QMachine.run_eq_of_kernel` for two machines with
imports `LI`/`I`, composed with every closed machine `H` answering those imports. Let `μ` send
each state of `M₂` to a distribution over states of `M₁`. Suppose that from every state `s` of `M₂`
satisfying `Inv`, drawing a state of `M₁` from `μ s` and running its activation has, against every
stateful oracle on the full port set `QPorts (O ⊕ LE q) LI I` (device operations and import calls
together), the law of running the activation of `M₂` and then drawing from `μ` at the new state
(`step`); that activations of `M₂` preserve `Inv` against every such oracle (`keep`); and that `μ`
carries the initial law of `M₂` to that of `M₁` (`init`). Then every program run against
`M₁.comp H` and `M₂.comp H` has the same law, for every closed `H`. -/
theorem run_comp_eq_of_kernel (M₁ M₂ : QMachine O LI I LE E)
    (Inv : M₂.State → Prop) (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LI I x)) (t : τ),
      (μ s).bind (fun s₁ => ProbOracleComp.runWith oracle ((M₁.handle q).run s₁) t) =
        (ProbOracleComp.runWith oracle ((M₂.handle q).run s) t).bind fun ((r, s'), t') =>
          (μ s').map fun s₁ => ((r, s₁), t'))
    (keep : ∀ (q : ιE) (s : M₂.State), Inv s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LI I x)) (t : τ),
      ∀ r s' t',
        ((r, s'), t') ∈ (ProbOracleComp.runWith oracle ((M₂.handle q).run s) t).support → Inv s')
    (init : M₁.init.eval = M₂.init.eval.bind μ) (hinit : ∀ s ∈ M₂.init.eval.support, Inv s)
    (H : QMachine OH (fun _ : Empty => Empty) OracleSpec.empty LI I)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M₁.comp H).run Z ρ = (M₂.comp H).run Z ρ :=
  QMachine.run_eq_of_kernel (M₁.comp H) (M₂.comp H) (fun st => Inv st.1)
    (fun st => (μ st.1).map (·, st.2))
    (fun q st hst _ oracle t => kernel_step_comp M₁ M₂ H μ q st.1 (step q st.1 hst) st.2 oracle t)
    (fun q st hst _ oracle t r s' t' hx =>
      kernel_keep_comp M₂ H Inv q st.1 (keep q st.1 hst) st.2 oracle t r s' t' hx)
    (comp_init_eval_kernel M₁ M₂ H μ init)
    (fun st hst => hinit st.1 (mem_support_comp_init_fst M₂ H hst)) Z ρ

end Run

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
