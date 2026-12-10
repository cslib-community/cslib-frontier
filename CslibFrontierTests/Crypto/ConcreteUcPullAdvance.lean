/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.PullAdvance
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Concrete `PullAdvance` Tests

Standalone example-only checks exercising all three concrete stepping lemmas in
`CslibFrontier.Crypto.Protocols.UC.PullAdvance` with concrete multi-coin and query-branching
computations:

* `isCostBounded_advance`: total-call `OracleComp.IsQueryBounded` specialization (and sharp `0`-call
  impossibility) plus heterogeneous `Sum.elim` cost filtering (internal coin budget preserved while
  external query cost is dropped).
* `mem_support_advance_wait_isCostBounded`: wait-continuation budget extraction under both
  coin-free `ProbOracleComp.IsQueryBounded` and total-call `OracleComp.IsQueryBounded`, plus
  wait impossibility under zero external budget.
* `advance_sample_bind`: multi-coin `ProbComp` flattening followed by branching external queries,
  verified via exact `1 / 4` and `3 / 4` wait-step probabilities.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcPullAdvance

open Cslib Cslib.Crypto.Protocols.UC

section CostBoundedAdvance

-- `isCostBounded_advance` specializes directly to `OracleComp.IsQueryBounded` (total calls),
-- and the resulting `ProbComp` preserves the tight coin-call count.
example :
    let prog : ProbOracleComp (fun _ : Bool => Bool) Bool := do
      let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
      let r ← ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0)
      pure (!r)
    OracleComp.IsQueryBounded (advance prog) 2 ∧
      ¬ OracleComp.IsQueryBounded (advance prog) 0 := by
  intro prog
  have hc : ∀ r : Fin 2, OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Bool => Bool) (r.val == 0) >>=
        fun res => pure (!res)) 1 := fun r =>
    OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨Nat.le_refl 1, fun res => OracleComp.IsCostBounded.pure (!res) 0⟩
  have hprog : OracleComp.IsQueryBounded prog 2 := by
    change OracleComp.IsCostBounded (fun _ => 1)
      (PFunctor.FreeM.liftBind (Sum.inl 1) fun c =>
        ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0) >>=
          fun r => pure (!r)) 2
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, hc⟩
  refine ⟨isCostBounded_advance hprog, fun hzero => ?_⟩
  change OracleComp.IsQueryBounded (advance (PFunctor.FreeM.bind
    (OracleComp.query (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inl 1)) fun c =>
      ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0) >>=
        fun r => pure (!r))) 0 at hzero
  rw [advance_sample] at hzero
  have hlt := (OracleComp.IsCostBounded.liftBind_iff.mp hzero).1
  omega

-- `isCostBounded_advance` preserves coin costs while dropping external query costs.
example :
    let cost : ℕ ⊕ Bool → ℕ := Sum.elim (fun k => k + 2) (fun b => if b then 5 else 3)
    let prog : ProbOracleComp (fun _ : Bool => Bool) Bool := do
      let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
      let r ← ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0)
      pure (r && true)
    OracleComp.IsCostBounded (fun k => cost (.inl k)) (advance prog) 8 ∧
      ¬ OracleComp.IsCostBounded (fun k => cost (.inl k)) (advance prog) 2 := by
  intro cost prog
  have hbranch : ∀ c : Fin 2, OracleComp.IsCostBounded cost
      (ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0) >>=
        fun r => pure (r && true)) 5 := fun c =>
    OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by cases c.val == 0 <;> simp [cost], fun r => OracleComp.IsCostBounded.pure (r && true) _⟩
  have hprog : OracleComp.IsCostBounded cost prog 8 := by
    change OracleComp.IsCostBounded cost
      (PFunctor.FreeM.liftBind (Sum.inl 1) fun c =>
        ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0) >>=
          fun r => pure (r && true)) 8
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp [cost], hbranch⟩
  refine ⟨isCostBounded_advance hprog, fun hlow => ?_⟩
  change OracleComp.IsCostBounded (fun k => cost (.inl k)) (advance (PFunctor.FreeM.bind
    (OracleComp.query (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inl 1)) fun c =>
      ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0) >>=
        fun r => pure (r && true))) 2 at hlow
  rw [advance_sample] at hlow
  have hlt := (OracleComp.IsCostBounded.liftBind_iff.mp hlow).1
  simp [cost] at hlt

end CostBoundedAdvance

section WaitSupportBudget

-- `mem_support_advance_wait_isCostBounded` for coin-free `ProbOracleComp.IsQueryBounded`, verifying
-- both `1 ≤ 2` and tight residual budget `2 - 1 = 1` on the witnessed continuation.
example :
    let cont : Bool → ProbOracleComp (fun _ : Bool => Bool) Bool := fun r =>
      if r then ProbOracleComp.query (spec := fun _ : Bool => Bool) false else pure false
    let prog : ProbOracleComp (fun _ : Bool => Bool) Bool := do
      let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
      let r ← ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0)
      cont r
    CompStep.wait true cont ∈ (advance prog).eval.support ∧
      ProbOracleComp.IsQueryBounded (cont true) 1 ∧
      ¬ ProbOracleComp.IsQueryBounded (cont true) 0 := by
  intro cont prog
  have hcont : ∀ b : Bool, ProbOracleComp.IsQueryBounded (cont b) 1 := by
    intro b
    cases b with
    | false => exact OracleComp.IsCostBounded.pure false 1
    | true => exact OracleComp.IsCostBounded.query (Sum.inr false)
  have hbranch : ∀ c : Fin 2, ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0) >>= cont) 2 := fun c =>
    OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, hcont⟩
  have hprog : ProbOracleComp.IsQueryBounded prog 2 := by
    change ProbOracleComp.IsQueryBounded
      (PFunctor.FreeM.liftBind (Sum.inl 1) fun c =>
        ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0) >>= cont) 2
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, hbranch⟩
  have hmem : CompStep.wait true cont ∈ (advance prog).eval.support := by
    change CompStep.wait true cont ∈ (advance (PFunctor.FreeM.bind
      (OracleComp.query (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inl 1)) fun c =>
        ProbOracleComp.query (spec := fun _ : Bool => Bool) (c.val == 0) >>= cont)).eval.support
    rw [advance_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨0, ?_, ?_⟩
    · simp [ProbComp.eval_unifFin]
    · change CompStep.wait true cont ∈ (advance (PFunctor.FreeM.bind
        (OracleComp.query (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inr true))
        cont)).eval.support
      rw [advance_query, ProbComp.eval_pure, PMF.mem_support_pure_iff]
  refine ⟨hmem, (mem_support_advance_wait_isCostBounded hprog hmem).2 true, fun hzero => ?_⟩
  have hlt := (OracleComp.IsCostBounded.liftBind_iff.mp hzero).1
  simp at hlt

-- `mem_support_advance_wait_isCostBounded` under total-call `OracleComp.IsQueryBounded`, plus
-- impossibility of waiting when total remaining budget is `0`.
example :
    let cont : Bool → ProbOracleComp (fun _ : Bool => Bool) Bool := fun r => do
      let d ← ProbOracleComp.sample (ProbComp.unifFin 1)
      ProbOracleComp.query (spec := fun _ : Bool => Bool) (r && (d.val == 0))
    let prog : ProbOracleComp (fun _ : Bool => Bool) Bool := do
      let r ← ProbOracleComp.query (spec := fun _ : Bool => Bool) true
      cont r
    CompStep.wait true cont ∈ (advance prog).eval.support ∧
      OracleComp.IsQueryBounded (cont false) 2 ∧
      (∀ (p : ProbOracleComp (fun _ : Bool => Bool) Bool)
        (k : Bool → ProbOracleComp (fun _ : Bool => Bool) Bool) (q : Bool),
        OracleComp.IsQueryBounded p 0 → CompStep.wait q k ∉ (advance p).eval.support) := by
  intro cont prog
  have hcont : ∀ r : Bool, OracleComp.IsQueryBounded (cont r) 2 := fun r => by
    change OracleComp.IsCostBounded (fun _ => 1)
      (PFunctor.FreeM.liftBind (Sum.inl 1) fun d =>
        ProbOracleComp.query (spec := fun _ : Bool => Bool) (r && (d.val == 0))) 2
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun d =>
      OracleComp.IsCostBounded.query (Sum.inr (r && (d.val == 0)))⟩
  have hprog : OracleComp.IsQueryBounded prog 3 :=
    OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inr true)) hcont
  have hmem : CompStep.wait true cont ∈ (advance prog).eval.support := by
    change CompStep.wait true cont ∈ (advance (PFunctor.FreeM.bind
      (OracleComp.query (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inr true))
      cont)).eval.support
    rw [advance_query, ProbComp.eval_pure, PMF.mem_support_pure_iff]
  refine ⟨hmem, (mem_support_advance_wait_isCostBounded hprog hmem).2 false, ?_⟩
  intro p k q hp0 hwait
  have hle := (mem_support_advance_wait_isCostBounded hp0 hwait).1
  omega

end WaitSupportBudget

section AdvanceSampleBind

-- `advance_sample_bind` flattens a two-coin `ProbComp` sampler before a branching external query,
-- giving exact wait-step probabilities `1 / 4` and `3 / 4`.
example :
    let coin : ProbComp Bool := do
      let a ← ProbComp.unifFin 1
      let b ← ProbComp.unifFin 1
      pure (a == 0 && b == 0)
    let cont : Bool → ProbOracleComp (fun _ : Bool => Bool) Bool := fun x =>
      ProbOracleComp.query (spec := fun _ : Bool => Bool) x
    (advance (ProbOracleComp.sample coin >>= cont)).eval
        (CompStep.wait true (fun r => pure r)) = 1 / 4 ∧
      (advance (ProbOracleComp.sample coin >>= cont)).eval
        (CompStep.wait false (fun r => pure r)) = 3 / 4 := by
  intro coin cont
  have hadv : advance (ProbOracleComp.sample coin >>= cont) =
      coin >>= fun x => pure (CompStep.wait x (fun r => pure r)) := by
    rw [advance_sample_bind]
    refine bind_congr fun x => ?_
    change advance (PFunctor.FreeM.bind
      (OracleComp.query (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inr x))
      (fun r => pure r)) = _
    rw [advance_query]
  rw [hadv, ProbComp.eval_bind]
  have h4 : (2 : ENNReal)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have h2 : (2 : ENNReal)⁻¹ = 2 * 4⁻¹ := by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  have hcoin_t : coin.eval true = 4⁻¹ := by
    simp [coin, ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply,
      Fin.sum_univ_two, h4]
  have hcoin_f : coin.eval false = 4⁻¹ + 2⁻¹ := by
    simp [coin, ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply,
      Fin.sum_univ_two, h4, ENNReal.inv_two_add_inv_two]
  have hwrap : ∀ b : Bool,
      (coin.eval.bind fun a =>
        (pure (CompStep.wait a fun r => pure r) :
          ProbComp (CompStep (fun _ : Bool => Bool) Bool)).eval)
        (CompStep.wait b fun r => pure r) = coin.eval b := fun b => by
    simp [ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
  constructor
  · rw [hwrap true, hcoin_t, one_div]
  · rw [hwrap false, hcoin_f, h2, div_eq_mul_inv]
    ring

end AdvanceSampleBind

end CslibFrontierTests.Crypto.ConcreteUcPullAdvance
