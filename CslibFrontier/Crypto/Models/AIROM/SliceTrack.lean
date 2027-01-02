/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Shared Slice Query Tracking for `AI-ROM` Proofs

This low-fan-out module provides generic `ProbOracleComp` query tracking (`bindTrack`), the
injective-embedding simulation bridge (`run_bindTrack_simulate_eq_runState`), and the one-point
oracle override combinator (`overrideHandler`) shared across salted `AI-ROM` reductions such as
`CslibFrontier.Crypto.Models.AIROM.SaltedVRF` and
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig`.

## Main definitions

* `Cslib.Crypto.AIROM.bindTrack`: run a slice-oracle program while prepending each queried slice
  coordinate to `seen`, then invoke a continuation.
* `Cslib.Crypto.AIROM.overrideHandler`: stateless one-point oracle override handler returning `val`
  on `target` and forwarding all other queries unchanged.

## Main results

* `Cslib.Crypto.AIROM.bindTrack_query_bind`: unfolding lemma for `bindTrack` on a bound query.
* `Cslib.Crypto.AIROM.run_bindTrack_simulate_eq_runState`: exact bridge between `bindTrack` over a
  slice-simulated program and `ProbOracleComp.runState` query logging along any injective embedding
  `emb : D → Q`.
* `Cslib.Crypto.AIROM.isQueryBounded_overrideHandler`: each call to `overrideHandler` makes at most
  one outer oracle query.
-/

namespace Cslib.Crypto.AIROM

open Cslib.ProbOracleComp

/-- Run `p` while prepending each queried coordinate to `seen`, then invoke `k`. -/
@[expose] public def bindTrack {D Out α β : Type} (p : ProbOracleComp (fun _ : D => Out) α)
    (seen : List D) (k : α → List D → ProbOracleComp (fun _ : D => Out) β) :
    ProbOracleComp (fun _ : D => Out) β :=
  match p with
  | .pure a => k a seen
  | .liftBind (.inl m) cont =>
    OracleComp.query (Sum.inl m) >>= fun c => bindTrack (cont c) seen k
  | .liftBind (.inr q) cont =>
    OracleComp.query (Sum.inr q) >>= fun r => bindTrack (cont r) (q :: seen) k

/-- Unfold `bindTrack` across a single oracle query followed by a continuation. -/
public theorem bindTrack_query_bind {D Out α β : Type} (q : D)
    (cont : Out → ProbOracleComp (fun _ : D => Out) α) (seen : List D)
    (k : α → List D → ProbOracleComp (fun _ : D => Out) β) :
    bindTrack (ProbOracleComp.query q >>= cont) seen k =
      ProbOracleComp.query q >>= fun r => bindTrack (cont r) (q :: seen) k := by
  change bindTrack (PFunctor.FreeM.liftBind (Sum.inr q)
    (fun r => PFunctor.FreeM.pure r >>= cont)) seen k = _
  simp only [bindTrack]
  rfl

/-- Bridge `bindTrack` over a `simulate handler`-wrapped program to `ProbOracleComp.runState`
query logging along any injective slice embedding `emb : D → Q`. -/
public theorem run_bindTrack_simulate_eq_runState {Q D Out α β : Type}
    [DecidableEq Q] [DecidableEq D]
    (emb : D → Q) (hEmb : Function.Injective emb)
    (handler : Q → ProbOracleComp (fun _ : D => Out) Out)
    (oracle : Q → Out) (f : D → Out)
    (hIn : ∀ x : D, handler (emb x) = ProbOracleComp.query x ∧ oracle (emb x) = f x)
    (hOut : ∀ d : Q, (∀ x : D, d ≠ emb x) → handler d = pure (oracle d))
    (p : ProbOracleComp (fun _ : Q => Out) α)
    (k₁ : α → List D → ProbOracleComp (fun _ : D => Out) β)
    (k₂ : α → List (Q × Out) → ProbComp β) :
    ∀ (seen : List D) (pre : List (Q × Out)),
      (∀ x : D, decide (x ∈ seen) = pre.any fun entry => decide (entry.1 = emb x)) →
      (∀ (v : α) (seen' : List D) (pre' : List (Q × Out)),
        (∀ x : D, decide (x ∈ seen') = pre'.any fun entry => decide (entry.1 = emb x)) →
        (k₁ v seen').run (fun x => pure (f x)) = k₂ v pre') →
      (bindTrack (ProbOracleComp.simulate handler p) seen k₁).run (fun x => pure (f x)) =
        ((p.runState fun d l => pure (oracle d, l ++ [(d, oracle d)])).run pre) >>=
          fun z => k₂ z.1 z.2 := by
  induction p with
  | pure v =>
    intro seen pre hseen hk
    change (k₁ v seen).run (fun x => pure (f x)) =
      ((ProbOracleComp.runState (pure v) _).run pre) >>= _
    simpa [runState_pure, StateT.run_pure] using hk v seen pre hseen
  | liftBind q cont ih =>
    intro seen pre hseen hk
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
          (bindTrack (ProbOracleComp.simulate handler (cont c)) seen k₁) _) =
        (ProbComp.unifFin m >>= fun c => (ProbOracleComp.runState (cont c) _).run pre) >>= _
      rw [bind_assoc]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c seen pre hseen hk)
    | inr d =>
      classical
      change ProbOracleComp.run (bindTrack (handler d >>= fun r =>
          ProbOracleComp.simulate handler (cont r)) seen k₁) _ =
        ((ProbOracleComp.runState (cont (oracle d)) _).run (pre ++ [(d, oracle d)])) >>= _
      by_cases hex : ∃ x₀ : D, d = emb x₀
      · obtain ⟨x₀, rfl⟩ := hex
        obtain ⟨hh, ho⟩ := hIn x₀
        have hseen' (x : D) : decide (x ∈ x₀ :: seen) =
            (pre ++ [(emb x₀, f x₀)]).any fun entry => decide (entry.1 = emb x) := by
          simp only [List.mem_cons, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
            ← hseen x, hEmb.eq_iff]
          by_cases hx : x = x₀ <;> simp [hx, Ne.symm]
        simpa [hh, ho, bindTrack_query_bind, run_bind, run_query] using
          ih (f x₀) (x₀ :: seen) (pre ++ [(emb x₀, f x₀)]) hseen' hk
      · have hne (x : D) : d ≠ emb x := fun h => hex ⟨x, h⟩
        have hseen' (x : D) : decide (x ∈ seen) =
            (pre ++ [(d, oracle d)]).any fun entry => decide (entry.1 = emb x) := by
          simp [List.any_append, hne x, hseen x]
        simpa [hOut d hne, pure_bind] using
          ih (oracle d) seen (pre ++ [(d, oracle d)]) hseen' hk

/-- Stateless one-point oracle override handler returning `val` on `target` and forwarding all other
queries unchanged. -/
@[expose] public def overrideHandler {Q R : Type} [DecidableEq Q] (target : Q) (val : R) :
    Q → ProbOracleComp (fun _ : Q => R) R :=
  fun q => if q = target then pure val else ProbOracleComp.query q

/-- `overrideHandler target val` makes at most one outer oracle query per call. -/
public theorem isQueryBounded_overrideHandler {Q R : Type} [DecidableEq Q] (target : Q) (val : R)
    (q : Q) : (overrideHandler target val q).IsQueryBounded 1 := by
  unfold overrideHandler
  by_cases h : q = target
  · simp only [h, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure val 1
  · simp only [h, ↓reduceIte]
    exact IsQueryBounded.query q

end Cslib.Crypto.AIROM
