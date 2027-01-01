/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Lazy Random-Oracle Composition Bridge for `fOut ∘ g`

This internal helper module provides a single lazy-table uniform random oracle bridge parameterized
by a deterministic map `g : M → Mid`:

* `lookupG`, `lazyIdH`, `detCollBad`, `runWith_inl`: lazy table primitives used both for
  comparing `fOut ∘ g` against a uniform random function and for lazily evaluating sponge
  absorption chains in `CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongePRF`.
* `bind_uniform_eq_runWith_id`: exact equivalence between eager `uniformOracle M Out` and lazy
  `lazyIdH`.
* `inv_lazyIdH_latch`, `length_runWith_lazyIdH_le`: `Nodup` and query-length invariants for
  `lazyIdH`.
* `advantage_compose_det_le`: adaptive distinguishing advantage between `fOut ∘ g` and a uniform
  random function `rf : M → Out` is bounded by the probability that `g` collides on the lazy query
  table of `rf`.
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {M Mid Out : Type}

/-- Look up the first recorded entry `(m, out)` in `seen` with `g m = x`. -/
@[expose] public def lookupG [DecidableEq Mid] (g : M → Mid) (seen : List (M × Out)) (x : Mid) :
    Option Out :=
  (seen.find? fun p => decide (g p.1 = x)).map Prod.snd

private def overrideG [DecidableEq Mid] (g : M → Mid) (seen : List (M × Out))
    (fOut : Mid → Out) (x : Mid) : Out :=
  (lookupG g seen x).getD (fOut x)

private noncomputable def lazyOutH [DecidableEq M] [DecidableEq Mid]
    [Fintype Out] [Nonempty Out] (g : M → Mid) (m : M) :
    StateT (List (M × Out)) PMF Out :=
  fun seen =>
    match lookupG id seen m with
    | some t => PMF.pure (t, seen)
    | none =>
      match lookupG g seen (g m) with
      | some t => PMF.pure (t, (m, t) :: seen)
      | none => (PMF.uniformOfFintype Out).map fun t => (t, (m, t) :: seen)

/-- Lazy uniform random oracle handler maintaining an association list `List (M × Out)`. -/
@[expose] public noncomputable def lazyIdH [DecidableEq M] [Fintype Out] [Nonempty Out] (m : M) :
    StateT (List (M × Out)) PMF Out :=
  fun seen =>
    match lookupG id seen m with
    | some t => PMF.pure (t, seen)
    | none => (PMF.uniformOfFintype Out).map fun t => (t, (m, t) :: seen)

/-- Bad-event latch predicate: a fresh query `m` collides with an earlier query under `g`. -/
@[expose] public def detCollBad [DecidableEq M] [DecidableEq Mid] (g : M → Mid)
    (seen : List (M × Out)) (m : M) (_ : Out) (_ : List (M × Out)) : Bool :=
  (lookupG id seen m).isNone && (lookupG g seen (g m)).isSome

private theorem lazyOutH_id_eq [DecidableEq M] [Fintype Out] [Nonempty Out] :
    lazyOutH (M := M) (Out := Out) id = lazyIdH := by
  funext m seen
  simp only [lazyOutH, lazyIdH, id_eq]
  cases lookupG id seen m <;> simp

/-- Unfold `runWith` on a private random-coin query `Sum.inl n`. -/
public theorem runWith_inl {α σ : Type}
    (oracle : M → StateT σ PMF Out) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : M => Out) α) (s : σ) :
    runWith oracle (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) s =
      (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => runWith oracle (cont c) s := by
  rw [PFunctor.FreeM.bind_eq_bind]
  change runWith oracle (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) s = _
  rw [runWith_sample_bind, ProbComp.eval_unifFin]

private theorem lookupG_consistent [DecidableEq M] [DecidableEq Mid]
    (g : M → Mid) {seen : List (M × Out)}
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, g a.1 = g b.1 → a.2 = b.2)
    {m : M} {t : Out} (hl : lookupG id seen m = some t) :
    lookupG g seen (g m) = some t := by
  simp only [lookupG, id_eq, Option.map_eq_some_iff] at hl
  obtain ⟨p, hp, rfl⟩ := hl
  have hpm := List.mem_of_find?_eq_some hp
  have hp1 : p.1 = m := by simpa using List.find?_some hp
  cases hf : seen.find? (fun q => decide (g q.1 = g m)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hf p hpm
    simp [hp1] at hfalse
  | some q =>
    have hqm := List.mem_of_find?_eq_some hf
    have hq1 : g q.1 = g m := by simpa using List.find?_some hf
    simp only [lookupG, hf, Option.map_some]
    exact congrArg some (hcons q hqm p hpm (hq1.trans (congrArg g hp1.symm)))

private theorem hcons_extend_some [DecidableEq Mid]
    (g : M → Mid) {seen : List (M × Out)} {m : M} {t : Out}
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, g a.1 = g b.1 → a.2 = b.2)
    (hi : lookupG g seen (g m) = some t) :
    ∀ a ∈ (m, t) :: seen, ∀ b ∈ (m, t) :: seen, g a.1 = g b.1 → a.2 = b.2 := by
  obtain ⟨p, hp, hpt⟩ := Option.map_eq_some_iff.mp hi
  have hpm := List.mem_of_find?_eq_some hp
  have hp1 : g p.1 = g m := by simpa using List.find?_some hp
  rintro a ha b hb hab
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · rfl
  · exact hpt.symm.trans (hcons p hpm b hb (hp1.trans hab))
  · exact (hcons a ha p hpm (hab.trans hp1.symm)).trans hpt
  · exact hcons a ha b hb hab

private theorem bind_uniform_overrideG_step {α : Type}
    [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Out] [Nonempty Out]
    (g : M → Mid) (m : M) (cont : Out → ProbOracleComp (fun _ : M => Out) α)
    (seen : List (M × Out))
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, g a.1 = g b.1 → a.2 = b.2)
    (ih : ∀ t s, (∀ a ∈ s, ∀ b ∈ s, g a.1 = g b.1 → a.2 = b.2) →
      (uniformOracle Mid Out).bind (fun fOut =>
        ProbComp.eval ((cont t).run fun m' => pure (overrideG g s fOut (g m')))) =
        (runWith (lazyOutH g) (cont t) s).map Prod.fst) :
    (uniformOracle Mid Out).bind (fun fOut =>
      ProbComp.eval ((ProbOracleComp.query (spec := fun _ : M => Out) m >>= cont).run
        fun m' => pure (overrideG g seen fOut (g m')))) =
      (runWith (lazyOutH g) (ProbOracleComp.query (spec := fun _ : M => Out) m >>= cont) seen).map
        Prod.fst := by
  simp_rw [run_bind, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    runWith_bind, runWith_query, PMF.map_bind]
  unfold lazyOutH
  cases hv : lookupG id seen m with
  | some t =>
    simp only [overrideG, lookupG_consistent g hcons hv, Option.getD_some, PMF.pure_bind]
    exact ih t seen hcons
  | none =>
    cases hi : lookupG g seen (g m) with
    | some t =>
      have hov (fOut : Mid → Out) :
          overrideG g ((m, t) :: seen) fOut = overrideG g seen fOut := funext fun x => by
        simp only [overrideG, lookupG, List.find?_cons]
        by_cases hx : g m = x
        · subst hx
          simpa [lookupG] using (congrArg (fun o => o.getD (fOut (g m))) hi).symm
        · simp [hx]
      simp_rw [show ∀ fOut, overrideG g seen fOut (g m) = t from fun _ => by
        simp [overrideG, hi], PMF.pure_bind, ← hov]
      exact ih t ((m, t) :: seen) (hcons_extend_some g hcons hi)
    | none =>
      have hcons' (t : Out) :
          ∀ a ∈ (m, t) :: seen, ∀ b ∈ (m, t) :: seen, g a.1 = g b.1 → a.2 = b.2 := by
        rintro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact absurd (List.find?_eq_none.mp (Option.map_eq_none_iff.mp hi) b hb)
            (by simp [hab.symm])
        · exact absurd (List.find?_eq_none.mp (Option.map_eq_none_iff.mp hi) a ha)
            (by simp [hab])
        · exact hcons a ha b hb hab
      have hov (fOut : Mid → Out) (t : Out) :
          overrideG g seen (Function.update fOut (g m) t) = overrideG g ((m, t) :: seen) fOut :=
        funext fun x => by
          simp only [overrideG, lookupG, List.find?_cons]
          by_cases hx : g m = x
          · subst hx
            simpa [lookupG] using congrArg (fun o => o.getD t) hi
          · simp [hx, Function.update_of_ne (Ne.symm hx)]
      conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update (g m)]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun t => ?_)
      simp_rw [show ∀ fOut, overrideG g seen (Function.update fOut (g m) t) (g m) = t
        from fun _ => by simp [overrideG, hi], hov]
      exact ih t ((m, t) :: seen) (hcons' t)

private theorem bind_uniform_overrideG_eq {α : Type}
    [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Out] [Nonempty Out]
    (g : M → Mid) (P : ProbOracleComp (fun _ : M => Out) α) :
    ∀ (seen : List (M × Out)),
      (∀ a ∈ seen, ∀ b ∈ seen, g a.1 = g b.1 → a.2 = b.2) →
      (uniformOracle Mid Out).bind (fun fOut =>
        ProbComp.eval (P.run fun m => pure (overrideG g seen fOut (g m)))) =
        (runWith (lazyOutH g) P seen).map Prod.fst := by
  induction P using OracleComp.induction with
  | pure _ =>
    intro seen _
    simp [PMF.bind_const]
  | query_bind q cont ih =>
    intro seen hcons
    cases q with
    | inl n =>
      rw [runWith_inl, PMF.map_bind]
      change (uniformOracle Mid Out).bind (fun fOut =>
        ProbComp.eval ((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).run _)) = _
      simp_rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_unifFin]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun c => ih c seen hcons)
    | inr m =>
      rw [PFunctor.FreeM.bind_eq_bind]
      exact bind_uniform_overrideG_step g m cont seen hcons ih

/-- Running against an eager `uniformOracle M Out` equals running against lazy `lazyIdH`. -/
public theorem bind_uniform_eq_runWith_id {α : Type}
    [Fintype M] [DecidableEq M] [Fintype Out] [Nonempty Out]
    (P : ProbOracleComp (fun _ : M => Out) α) :
    (uniformOracle M Out).bind (fun f => ProbComp.eval (P.run fun m => pure (f m))) =
      (runWith lazyIdH P []).map Prod.fst := by
  have h0 := bind_uniform_overrideG_eq (id : M → M) P [] (by simp)
  simpa only [overrideG, lookupG, List.find?_nil, Option.map_none, Option.getD_none,
    id_eq, lazyOutH_id_eq] using h0

/-- Along `withLatch lazyIdH (detCollBad g)`, recorded keys are duplicate-free and a `true` flag
witnesses a collision under `g`. -/
public theorem inv_lazyIdH_latch [DecidableEq M] [DecidableEq Mid]
    [Fintype Out] [Nonempty Out] (g : M → Mid)
    (P : ProbOracleComp (fun _ : M => Out) Bool)
    {a : Bool} {seen : List (M × Out)} {flag : Bool}
    (hmem : (a, (seen, flag)) ∈
      (runWith (OracleComp.withLatch lazyIdH (detCollBad g)) P ([], false)).support) :
    (seen.map Prod.fst).Nodup ∧ (flag = true → ¬ (seen.map (g ∘ Prod.fst)).Nodup) := by
  refine runWith_withLatch_invariant lazyIdH (detCollBad g)
    (fun s fl => (s.map Prod.fst).Nodup ∧ (fl = true → ¬ (s.map (g ∘ Prod.fst)).Nodup))
    (fun m s fl ⟨hnd, hfl⟩ t s' hstep => ?_) P ⟨by simp, by simp⟩ hmem
  unfold lazyIdH at hstep
  cases hv : lookupG id s m with
  | some _ =>
    simp only [hv, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    simpa [detCollBad, hv] using ⟨hnd, hfl⟩
  | none =>
    simp only [hv, PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
    obtain ⟨_, _, rfl, rfl⟩ := hstep
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun hor => ?_⟩
    · obtain ⟨p, hp, hpm⟩ := List.mem_map.mp hm
      have hnone := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hv) p hp
      simp [hpm] at hnone
    · rcases Bool.or_eq_true_iff.mp hor with h1 | h2
      · exact fun hnd' => hfl h1 (List.nodup_cons.mp hnd').2
      · intro hnd'
        rw [detCollBad, hv, Option.isNone_none, Bool.true_and, lookupG, Option.isSome_map] at h2
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h2
        exact (List.nodup_cons.mp hnd').1
          (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩)

/-- A `k`-query program increases the `lazyIdH` table length by at most `k`. -/
public theorem length_runWith_lazyIdH_le [DecidableEq M] [Fintype Out] [Nonempty Out]
    {P : ProbOracleComp (fun _ : M => Out) Bool} {k : ℕ} (hP : P.IsQueryBounded k) :
    ∀ (s₀ : List (M × Out)) {a : Bool} {s : List (M × Out)},
      (a, s) ∈ (runWith lazyIdH P s₀).support → s.length ≤ s₀.length + k := by
  induction hP with
  | pure _ _ => exact fun _ _ _ hm => by simp_all [runWith_pure]
  | liftBind q cont n _ ih =>
    intro s₀ a s hm
    cases q with
    | inl _ =>
      rw [← PFunctor.FreeM.bind_eq_bind, runWith_inl, PMF.mem_support_bind_iff] at hm
      exact hm.elim fun c hc => by simpa using ih c s₀ hc.2
    | inr m =>
      change (a, s) ∈ (runWith lazyIdH (ProbOracleComp.query m >>= cont) s₀).support at hm
      rw [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨t, s₁⟩, h1, h2⟩ := hm
      have hstep : s₁.length ≤ s₀.length + 1 := by
        cases hv : lookupG id s₀ m <;> simp only [lazyIdH, hv, PMF.mem_support_pure_iff,
          PMF.mem_support_map_iff, Prod.mk.injEq] at h1
        · obtain ⟨_, _, _, rfl⟩ := h1
          simp
        · simp [h1.2]
      exact (ih t s₁ h2).trans (Nat.add_right_comm s₀.length 1 n ▸ Nat.add_le_add_right hstep n)

/-- Adaptive distinguishing advantage between `fOut ∘ g` and a uniform random function `rf` is at
most the probability that `g` collides on the lazy query table of `rf`. -/
public theorem advantage_compose_det_le
    [Fintype M] [DecidableEq M] [Fintype Mid] [DecidableEq Mid]
    [Fintype Out] [Nonempty Out]
    (P : ProbOracleComp (fun _ : M => Out) Bool) (g : M → Mid) :
    (Game.advantage
      ((uniformOracle Mid Out).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (g m))))
      ((uniformOracle M Out).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ) ≤
      (((runWith lazyIdH P []).map fun (z : Bool × List (M × Out)) =>
        decide (¬ (z.2.map (g ∘ Prod.fst)).Nodup)) true).toReal := by
  have hreal : ((uniformOracle Mid Out).bind fun fOut =>
      ProbComp.eval (P.run fun m => pure (fOut (g m)))) =
      (runWith (OracleComp.withLatch (lazyOutH g) (detCollBad g)) P ([], false)).map Prod.fst := by
    have h0 := bind_uniform_overrideG_eq g P [] (by simp)
    simp only [overrideG, lookupG, List.find?_nil, Option.map_none, Option.getD_none] at h0
    rw [h0, ← runWith_withLatch_map_fst (lazyOutH g) (detCollBad g), PMF.map_comp]
    rfl
  have hideal : ((uniformOracle M Out).bind fun rf =>
      ProbComp.eval (P.run fun m => pure (rf m))) =
      (runWith (OracleComp.withLatch lazyIdH (detCollBad g)) P ([], false)).map Prod.fst := by
    rw [bind_uniform_eq_runWith_id, ← runWith_withLatch_map_fst lazyIdH (detCollBad g),
      PMF.map_comp]
    rfl
  have hclose := ((ProbOracleComp.identicalUntilBad_withLatch lazyIdH (lazyOutH g)
    (detCollBad g) fun m seen _ _ hnb => by
      unfold lazyIdH lazyOutH
      cases hv : lookupG id seen m with
      | some _ => rfl
      | none =>
        simp only [detCollBad, hv, Option.isNone_none, Bool.true_and] at hnb
        cases hi : lookupG g seen (g m)
        · simp
        · simp [hi] at hnb).closeTo_run P ([], false)).map Prod.fst
  rw [Game.closeTo_iff_coe_advantage_le, Game.advantage_comm, ← hreal, ← hideal] at hclose
  have hbd : (Game.advantage
      ((uniformOracle Mid Out).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (g m))))
      ((uniformOracle M Out).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ≥0∞) ≤
      ((runWith lazyIdH P []).map fun z =>
        decide (¬ (z.2.map (g ∘ Prod.fst)).Nodup)) true := by
    refine hclose.trans (le_of_le_of_eq ?_ (by
      rw [← runWith_withLatch_map_fst lazyIdH (detCollBad g) P [] false, PMF.map_comp]))
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hmem : x ∈
        (runWith (OracleComp.withLatch lazyIdH (detCollBad g)) P ([], false)).support
    · by_cases hbad : OracleComp.FlagBad x.2
      · rw [Set.indicator_of_mem hbad, Set.indicator_of_mem (by
          simp [(inv_lazyIdH_latch g P hmem).2 hbad])]
      · simp [hbad]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [Set.indicator_apply, hmem]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hbd

end Cslib.Crypto.AIROM.SaltedKMAC
