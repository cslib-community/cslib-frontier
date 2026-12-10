/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Possible results of a program run against a machine

A program run against an interactive machine (`Machine.runFrom`) is itself a program, over the
machine's imports. Its possible results (`OracleComp.support`, every reply possible) are read off
step by step: a returned value, a sequence, a private sample. Its result is a possible result of the
program alone, since running against a machine only answers the program's calls. Invariants of a
machine's state stated on possible results are proved from these steps.

## Main results

* `Cslib.OracleComp.mem_support_liftBind`: a call followed by a continuation.
* `Cslib.Crypto.Protocols.UC.Machine.mem_support_runFrom_pure`,
  `Cslib.Crypto.Protocols.UC.Machine.mem_support_runFrom_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.mem_support_runFrom_sample`: a returned value, a sequence and
  a private sample, run against a machine.
* `Cslib.Crypto.Protocols.UC.Machine.mem_support_runFrom_fst`: the result of a program run against
  a machine is a possible result of the program.
-/

public section

namespace Cslib.OracleComp

variable {ι : Type} {spec : ι → Type} {α : Type}

/-- **A call followed by a continuation**: its possible results are those of the continuation at
some reply. -/
theorem mem_support_liftBind {i : ι} {cont : spec i → OracleComp spec α} {x : α} :
    x ∈ OracleComp.support (PFunctor.FreeM.liftBind i cont : OracleComp spec α) ↔
      ∃ a, x ∈ OracleComp.support (cont a) := by
  change x ∈ ⋃ a ∈ (Set.univ : Set (spec i)), OracleComp.support (cont a) ↔ _
  simp

end Cslib.OracleComp

namespace Cslib.Crypto.Protocols.UC.Machine

variable {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α β : Type}

/-- **A returned value** is the only possible result, with the machine's state unchanged. -/
theorem mem_support_runFrom_pure (M : Machine I E) {a : α} {s : M.State} {x : α × M.State}
    (hx : x ∈ OracleComp.support (M.runFrom (pure a) s)) : x = (a, s) :=
  hx

/-- **Sequencing**: a possible result of `p >>= f` run against `M` is one of `f` at a possible
result of `p`, from the state `p` reached. -/
theorem mem_support_runFrom_bind (M : Machine I E) {p : ProbOracleComp E α}
    {f : α → ProbOracleComp E β} {s : M.State} {x : β × M.State}
    (hx : x ∈ OracleComp.support (M.runFrom (p >>= f) s)) :
    ∃ y ∈ OracleComp.support (M.runFrom p s),
      x ∈ OracleComp.support (M.runFrom (f y.1) y.2) := by
  rw [Machine.runFrom_bind] at hx
  exact OracleComp.mem_supportWith_bind_iff.mp hx

/-- **The program's result is a possible result of the program**: running against a machine
answers the program's calls, so its result lies in the program's possible results. -/
theorem mem_support_runFrom_fst (M : Machine I E) (p : ProbOracleComp E α) (s : M.State)
    {x : α × M.State} (hx : x ∈ OracleComp.support (M.runFrom p s)) :
    x.1 ∈ OracleComp.support p := by
  induction p using OracleComp.induction generalizing s with
  | pure a =>
    have hx' : x = (a, s) := hx
    subst hx'
    rfl
  | query_bind q cont ih =>
    obtain ⟨y, -, hy⟩ := mem_support_runFrom_bind M hx
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨y.1, by simp, ih y.1 y.2 hy⟩

/-- **A private sample** leaves the machine's state and returns a possible result of the sampled
program. -/
theorem mem_support_runFrom_sample (M : Machine I E) (p : ProbComp α) (s : M.State)
    {x : α × M.State} (hx : x ∈ OracleComp.support (M.runFrom (ProbOracleComp.sample p) s)) :
    x.1 ∈ OracleComp.support p ∧ x.2 = s := by
  rw [Machine.runFrom_sample] at hx
  obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  change a ∈ OracleComp.support (ProbOracleComp.sample (spec := I) p) at ha
  rw [ProbOracleComp.support_sample, ProbComp.support_eval] at ha
  exact ⟨ha, rfl⟩

end Cslib.Crypto.Protocols.UC.Machine
