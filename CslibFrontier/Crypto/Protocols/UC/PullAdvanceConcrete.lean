/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module

-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PullAdvance

/-!
# Concrete `PullAdvance` Lemmas

Concrete cost-budget and coin-flattening lemmas for single-activation UC pull stepping
(`Cslib.Crypto.Protocols.UC.CompStep`, `Cslib.Crypto.Protocols.UC.advance`):

* `isCostBounded_advance`: `advance` preserves any `OracleComp.IsCostBounded` budget restricted
  to internal coin-sampling calls (`Sum.inl`), specializing definitionally to
  `OracleComp.IsQueryBounded (advance prog) n`.
* `mem_support_advance_wait_isCostBounded`: any `CompStep.wait q cont` in `(advance prog).eval`'s
  support pays `cost (.inr q) ≤ n` and leaves every reply continuation `cont r` with budget
  `n - cost (.inr q)` (subsuming both `ProbOracleComp.IsQueryBounded` and
  `OracleComp.IsQueryBounded`).
* `advance_sample_bind`: `advance` commutes with sequencing past any `ProbOracleComp.sample`
  coin computation.
-/

namespace Cslib.Crypto.Protocols.UC

public section

/-- `advance` preserves any `OracleComp.IsCostBounded` budget when restricted to internal
coin-sampling queries (`Sum.inl`). For `cost := fun _ => 1`, this gives
`OracleComp.IsQueryBounded (advance prog) n` directly. -/
theorem isCostBounded_advance {ι : Type} {spec : ι → Type} {α : Type}
    {cost : ℕ ⊕ ι → ℕ} {prog : ProbOracleComp spec α} {n : ℕ}
    (h : OracleComp.IsCostBounded cost prog n) :
    OracleComp.IsCostBounded (fun k => cost (.inl k)) (advance prog) n := by
  induction prog using OracleComp.induction generalizing n with
  | pure a =>
    simpa [advance_pure] using
      OracleComp.IsCostBounded.pure (cost := fun k => cost (.inl k)) (CompStep.done a) n
  | query_bind q cont ih =>
    rcases OracleComp.IsCostBounded.liftBind_iff.mp h with ⟨hq, hcont⟩
    cases q with
    | inl k =>
      rw [advance_sample]
      exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hq, fun r => ih r (hcont r)⟩
    | inr q =>
      change OracleComp.IsCostBounded (fun j => cost (.inl j))
        (advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)) n
      rw [advance_query]
      exact OracleComp.IsCostBounded.pure (CompStep.wait q cont) n

/-- If `advance prog` can suspend at an external query `CompStep.wait q cont`, then `prog` pays
`cost (.inr q) ≤ n` and every reply branch `cont r` inherits residual budget
`n - cost (.inr q)`. -/
theorem mem_support_advance_wait_isCostBounded {ι : Type} {spec : ι → Type} {α : Type}
    {cost : ℕ ⊕ ι → ℕ} {prog : ProbOracleComp spec α} {n : ℕ}
    (hprog : OracleComp.IsCostBounded cost prog n)
    {q : ι} {cont : spec q → ProbOracleComp spec α}
    (hmem : CompStep.wait q cont ∈ (advance prog).eval.support) :
    cost (.inr q) ≤ n ∧ ∀ r, OracleComp.IsCostBounded cost (cont r) (n - cost (.inr q)) := by
  induction prog using OracleComp.induction generalizing n with
  | pure a =>
    simp [advance_pure, ProbComp.eval_pure] at hmem
  | query_bind u cont' ih =>
    rcases OracleComp.IsCostBounded.liftBind_iff.mp hprog with ⟨hu, hcont'⟩
    cases u with
    | inl k =>
      rw [advance_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨b, -, hb⟩
      rcases ih b (hcont' b) hb with ⟨hle, hcont⟩
      refine ⟨hle.trans (Nat.sub_le n (cost (.inl k))), fun r => ?_⟩
      exact (hcont r).mono (Nat.sub_le_sub_right (Nat.sub_le n (cost (.inl k))) _)
    | inr u =>
      rw [advance_query, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      cases hmem
      exact ⟨hu, hcont'⟩

/-- `advance` distributes past sequencing with any coin computation `ProbOracleComp.sample coin`. -/
theorem advance_sample_bind {ι : Type} {spec : ι → Type} {α β : Type}
    (coin : ProbComp β) (cont : β → ProbOracleComp spec α) :
    advance (ProbOracleComp.sample coin >>= cont) = coin >>= fun b => advance (cont b) := by
  induction coin using OracleComp.induction with
  | pure b =>
    simp [ProbOracleComp.sample_pure]
  | query_bind k rest ih =>
    change advance (ProbOracleComp.sample (ProbComp.unifFin k >>= rest) >>= cont) =
      (ProbComp.unifFin k >>= rest) >>= fun b => advance (cont b)
    rw [ProbOracleComp.sample_bind, bind_assoc, ProbOracleComp.sample_unifFin]
    change advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k))
      (fun x => ProbOracleComp.sample (rest x) >>= cont)) = _
    rw [advance_sample]
    simp only [ih, bind_assoc]

end

end Cslib.Crypto.Protocols.UC
