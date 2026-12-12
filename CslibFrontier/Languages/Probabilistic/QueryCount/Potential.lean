/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Query budgets paid for by a potential

A stateful handler that answers a program's calls may make calls of its own. When each answer costs
at most what the program's call costs, the program's budget carries over
(`Cslib.OracleComp.IsCostBounded.run_interpret`). Here an answer may cost more than its call, paid
for by a **potential** `Φ` on the handler's state: an answer to `q` from `s` that ends in `s'`
costs at most `cost q + Φ s - Φ s'`. Then a program of budget `n` costs at most `n + Φ s₀` when run
through the handler from `s₀`. With `Φ = 1` until a one-time event and `0` after, this counts a call
that the handler makes once per run, whatever the program does.

The budget with a potential, `IsCostBoundedPot cost Φ program n`, says that on every path the calls
cost at most `n - Φ a`, where `a` is the result at the leaf.

## Main definitions

* `Cslib.OracleComp.IsCostBoundedPot cost Φ program n`: on every path, the calls cost at most
  `n - Φ (result)`.

## Main results

* `Cslib.OracleComp.IsCostBoundedPot.toIsCostBounded`,
  `Cslib.OracleComp.IsCostBoundedPot.of_isCostBounded`,
  `Cslib.OracleComp.IsCostBoundedPot.of_isCostBounded_support`: the relation with plain budgets.
* `Cslib.OracleComp.IsCostBoundedPot.mono`, `.bind`, `.map`, `.query_bind`, `.sample`: the
  program constructors.
* `Cslib.OracleComp.IsCostBoundedPot.run_interpret`: the potential form of
  `IsCostBounded.run_interpret`.
-/

public section

namespace Cslib.OracleComp

/-! ### Budgets with a potential on the result -/

section Pot

variable {ι : Type} {spec : OracleSpec ι} {α β : Type}

/-- **A budget with a potential**: on every path through the program's tree of calls, whatever the
answers, the calls cost at most `n - Φ a`, where `a` is the result at the leaf. -/
inductive IsCostBoundedPot (cost : ι → ℕ) (Φ : α → ℕ) : OracleComp spec α → ℕ → Prop
  /-- Returning `a` makes no call; the potential of `a` must fit. -/
  | pure (a : α) (n : ℕ) (h : Φ a ≤ n) : IsCostBoundedPot cost Φ (pure a) n
  /-- A call followed by continuations each of which fits in `n`. -/
  | liftBind (q : ι) (cont : spec q → OracleComp spec α) (n : ℕ)
      (hcont : ∀ a, IsCostBoundedPot cost Φ (cont a) n) :
      IsCostBoundedPot cost Φ (OracleComp.query q >>= cont) (n + cost q)

namespace IsCostBoundedPot

variable {cost : ι → ℕ} {Φ : α → ℕ}

/-- A larger budget is still a budget. -/
theorem mono {program : OracleComp spec α} {n m : ℕ} (h : IsCostBoundedPot cost Φ program n)
    (hnm : n ≤ m) : IsCostBoundedPot cost Φ program m := by
  induction h generalizing m with
  | pure a n h => exact .pure a m (h.trans hnm)
  | liftBind q cont n _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + cost q := ⟨m - cost q, by omega⟩
    exact .liftBind q cont m fun a => ih a (by omega)

/-- Dropping the potential gives a budget. -/
theorem toIsCostBounded {program : OracleComp spec α} {n : ℕ}
    (h : IsCostBoundedPot cost Φ program n) : IsCostBounded cost program n := by
  induction h with
  | pure a n _ => exact .pure a n
  | liftBind q cont n _ ih => exact .liftBind q cont n ih

/-- A budget with every result of potential at most `m` is a budget with a potential, `m` more. -/
theorem of_isCostBounded {program : OracleComp spec α} {n m : ℕ}
    (h : IsCostBounded cost program n) (hΦ : ∀ a, Φ a ≤ m) :
    IsCostBoundedPot cost Φ program (m + n) := by
  induction h with
  | pure a n => exact .pure a _ ((hΦ a).trans (Nat.le_add_right _ _))
  | liftBind q cont n _ ih =>
    rw [← Nat.add_assoc]
    exact .liftBind q cont _ ih

/-- A budget with every *possible* result of potential at most `m` is a budget with a potential,
`m` more. -/
theorem of_isCostBounded_support {program : OracleComp spec α} {n m : ℕ}
    (h : IsCostBounded cost program n)
    (hΦ : ∀ a ∈ OracleComp.support program, Φ a ≤ m) :
    IsCostBoundedPot cost Φ program (m + n) := by
  induction h with
  | pure a n => exact .pure a _ ((hΦ a rfl).trans (Nat.le_add_right _ _))
  | liftBind q cont n _ ih =>
    rw [← Nat.add_assoc]
    exact .liftBind q cont _ fun a => ih a fun b hb =>
      hΦ b (OracleComp.mem_supportWith_bind_iff.mpr ⟨a, by simp, hb⟩)

/-- **Sequencing**: the first program leaves a result of potential `Ψ a`, which pays for the
continuation at `a`. -/
theorem bind {Ψ : α → ℕ} {Φ : β → ℕ} {program : OracleComp spec α}
    {next : α → OracleComp spec β} {n m : ℕ} (h : IsCostBoundedPot cost Ψ program n)
    (hnext : ∀ a, IsCostBoundedPot cost Φ (next a) (m + Ψ a)) :
    IsCostBoundedPot cost Φ (program >>= next) (n + m) := by
  induction h with
  | pure a n h => exact (hnext a).mono (by omega)
  | liftBind q cont n _ ih =>
    rw [show n + cost q + m = n + m + cost q by omega]
    exact .liftBind q _ (n + m) ih

/-- Postprocessing the result. -/
theorem map {Φ : β → ℕ} (f : α → β) {program : OracleComp spec α} {n : ℕ}
    (h : IsCostBoundedPot cost (fun a => Φ (f a)) program n) :
    IsCostBoundedPot cost Φ (f <$> program) n := by
  rw [← bind_pure_comp]
  simpa using h.bind (m := 0) fun a => .pure (f a) _ (by simp)

/-- One call, then a result of potential at most `n`. -/
theorem query_bind {q : ι} {cont : spec q → OracleComp spec α} {n : ℕ}
    (h : ∀ a, IsCostBoundedPot cost Φ (cont a) n) :
    IsCostBoundedPot cost Φ (OracleComp.query q >>= cont) (n + cost q) :=
  .liftBind q cont n h

end IsCostBoundedPot

end Pot

/-! ### Private samples -/

namespace IsCostBoundedPot

variable {Query α : Type} {spec : Query → Type} {cost : ℕ ⊕ Query → ℕ} {Φ : α → ℕ}

/-- **A private sample** costs nothing (on a cost that charges no sample); every possible result
must fit. -/
theorem sample (hc : ∀ k, cost (.inl k) = 0) {program : ProbComp α} {n : ℕ}
    (h : ∀ a ∈ OracleComp.support program, Φ a ≤ n) :
    IsCostBoundedPot cost Φ (ProbOracleComp.sample (spec := spec) program) n := by
  induction program using OracleComp.induction with
  | pure a => exact .pure a n (h a rfl)
  | query_bind k cont ih =>
    have hquery : ProbOracleComp.sample (spec := spec) (OracleComp.query k) =
        OracleComp.query (Sum.inl k) :=
      OracleComp.substitute_query _ _
    rw [ProbOracleComp.sample_freeMBind, hquery, PFunctor.FreeM.bind_eq_bind]
    have := IsCostBoundedPot.liftBind (cost := cost) (Φ := Φ) (Sum.inl k)
      (fun i => ProbOracleComp.sample (spec := spec) (cont i)) n fun i => ih i fun a ha =>
        h a (OracleComp.mem_supportWith_freeMBind_iff.mpr ⟨i, by simp, ha⟩)
    rwa [hc, Nat.add_zero] at this

end IsCostBoundedPot

/-! ### Running through a stateful handler -/

namespace IsCostBoundedPot

/-- **The potential form of `IsCostBounded.run_interpret`.** If every call `q` of a stateful
handler, from the state `s`, costs at most `cost q + Φ s - Φ s'` on the target interface (ending
in `s'`), then a program whose calls cost at most `n` costs at most `n + Φ s - Φ s_final` when run
through the handler from `s`. -/
theorem run_interpret {ι κ σ α : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    {cost : ι → ℕ} {cost' : κ → ℕ} (handler : (q : ι) → StateT σ (OracleComp target) (spec q))
    (Φ : σ → ℕ)
    (hhandler : ∀ q s, IsCostBoundedPot cost' (fun x : spec q × σ => Φ x.2) ((handler q).run s)
      (cost q + Φ s))
    {program : OracleComp spec α} {n : ℕ} (h : IsCostBounded cost program n) (s : σ) :
    IsCostBoundedPot cost' (fun x : α × σ => Φ x.2)
      ((OracleComp.interpret handler program).run s) (n + Φ s) := by
  induction h generalizing s with
  | pure a n => exact .pure (a, s) _ (Nat.le_add_left _ _)
  | liftBind q cont n _ ih =>
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    exact ((hhandler q s).bind fun x => ih x.1 x.2).mono (by omega)

end IsCostBoundedPot

end Cslib.OracleComp
