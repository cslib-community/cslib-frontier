/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.Positivity

/-!
# Salted Hashed-Diffie-Hellman Key Exchange in `BF-ROM` and `AI-ROM`: Definitions

This module defines salted hashed-Diffie-Hellman key exchange
(`K = H(a, x * g, y * g, (x * y) * g)`) over an additive commutative group `G` that is a
`ZMod q`-module with base point `g : G`, matching the additive group conventions of
`CslibFrontier.Crypto.Computational.DiffieHellman.Finite`.

Using domain `SaltedDhkeDomain Salt G = Salt x (G x G) x G` keeps the `(a, (u, v))`-slice aligned
with `CslibFrontier.Crypto.Models.AIROM.SaltedSlice`. The module provides:

* Real and ideal session-key distinguishing experiments (`saltedDhkeRealExp`, `saltedDhkeIdealExp`)
  and their `AI-ROM` games (`saltedDhkeRealGame`, `saltedDhkeIdealGame`).
* A query-capturing wrapper `captureQueries` relating oracle query lists to
  `ProbOracleComp.runLog`.
* The tight DH-hitting experiment (`saltedDhkeHitExp`, `saltedDhkeHitGame`), the `AI-ROM` CDH
  experiment (`saltedDhkeCdhExp`, `saltedDhkeCdhGame`), the query-extraction reduction
  `saltedDhkeToCdh`, and its oracle-free counterpart `saltedDhkeToFiniteCdh` targeting
  `Cslib.Crypto.cdhExperiment`.
* Query-bound and `PMF`-level unfolding lemmas for all experiments.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Protocol Types and Session Key -/

/-- Random-oracle domain `Salt x (G x G) x G` for `H(a, x * g, y * g, (x * y) * g)`. -/
public abbrev SaltedDhkeDomain (Salt G : Type) : Type := Salt × (G × G) × G

/-- Distinguisher input `((a, x * g, y * g), k)` of salt, public shares, and session key. -/
public abbrev SaltedDhkeChallenge (Salt G R : Type) : Type := (Salt × G × G) × R

/-- Session key `H(a, x * g, y * g, (x * y) * g)` derived by honest parties. -/
@[expose] public def saltedDhkeKey {Salt G R : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    (g : G) (H : SaltedDhkeDomain Salt G → R) (a : Salt) (x y : ZMod q) : R :=
  H (a, (x • g, y • g), (x * y) • g)

/-! ### Query-Capturing Wrapper -/

/-- Run `p`, forwarding all calls unchanged and recording every external query, oldest first. -/
@[expose] public def captureQueries {D R α : Type} :
    ProbOracleComp (fun _ : D => R) α → ProbOracleComp (fun _ : D => R) (α × List D)
  | .pure a => pure (a, [])
  | .liftBind (Sum.inl m) cont =>
    OracleComp.query (Sum.inl m) >>= fun r => captureQueries (cont r)
  | .liftBind (Sum.inr pt) cont =>
    OracleComp.query (Sum.inr pt) >>= fun r =>
      (fun p => (p.1, pt :: p.2)) <$> captureQueries (cont r)

/-- `captureQueries` preserves external oracle query bounds. -/
public theorem isQueryBounded_captureQueries {D R α : Type} {n : ℕ}
    {p : ProbOracleComp (fun _ : D => R) α} (hp : p.IsQueryBounded n) :
    (captureQueries p).IsQueryBounded n := by
  induction hp with
  | pure a m => exact .pure (a, []) m
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      exact ((OracleComp.IsCostBounded.query (Sum.inl d)).bind fun r => ih r).mono (by simp)
    | inr pt =>
      refine ((OracleComp.IsCostBounded.query (Sum.inr pt)).bind (m := m) fun r => ?_).mono
        (by simp [Nat.add_comm])
      change ((fun p => (p.1, pt :: p.2)) <$> captureQueries (cont r)).IsQueryBounded m
      rw [map_eq_pure_bind]
      exact ((ih r).bind (m := 0) fun p => .pure (p.1, pt :: p.2) 0).mono (Nat.add_zero m).le

private theorem prefix_runLog_from {D R α : Type}
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α) (l : List (D × R)) :
    ∀ w ∈ (ProbComp.eval ((ProbOracleComp.runState p
      fun q l' => pure (H q, l' ++ [(q, H q)])).run l)).support, l <+: w.2 := by
  induction p using OracleComp.induction generalizing l with
  | pure _ =>
    intro w hw
    simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hw
    simp [hw]
  | query_bind q' c' ih' =>
    intro w hw
    cases q' with
    | inl m =>
      have hs : (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) c')
          fun q l' => pure (H q, l' ++ [(q, H q)])).run l =
          ProbComp.unifFin m >>= fun r =>
            (ProbOracleComp.runState (c' r) fun q l' => pure (H q, l' ++ [(q, H q)])).run l := by
        change (ProbOracleComp.runState (OracleComp.query (Sum.inl m) >>= c') _).run l = _
        rw [runState_bind]
        rfl
      rw [hs, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hw
      obtain ⟨r, _, hr⟩ := hw
      exact ih' r l w hr
    | inr qd =>
      have hs : (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr qd)) c')
          fun q l' => pure (H q, l' ++ [(q, H q)])).run l =
          (ProbOracleComp.runState (c' (H qd)) fun q l' => pure (H q, l' ++ [(q, H q)])).run
            (l ++ [(qd, H qd)]) := by
        change (ProbOracleComp.runState (OracleComp.query (Sum.inr qd) >>= c') _).run l = _
        rw [runState_bind]
        rfl
      rw [hs] at hw
      exact (List.prefix_append l [(qd, H qd)]).trans (ih' (H qd) _ w hw)

private theorem eval_captureQueries_run_from {D R α : Type}
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α) (log : List (D × R)) :
    ProbComp.eval ((captureQueries p).run fun x => pure (H x)) =
      (ProbComp.eval ((ProbOracleComp.runState p fun q l =>
        pure (H q, l ++ [(q, H q)])).run log)).map
        fun z => (z.1, (z.2.drop log.length).map Prod.fst) := by
  induction p using OracleComp.induction generalizing log with
  | pure a =>
    simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_map]
    rw [List.drop_eq_nil_of_le (le_refl _), List.map_nil]
    rfl
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hl : (ProbOracleComp.run (captureQueries
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)) fun x => pure (H x)) =
          ProbComp.unifFin m >>= fun r =>
            ProbOracleComp.run (captureQueries (cont r)) fun x => pure (H x) := by
        change ProbOracleComp.run (OracleComp.query (Sum.inl m) >>=
          fun r => captureQueries (cont r)) _ = _
        rw [run_bind]
        rfl
      have hr : (ProbOracleComp.runState
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
          fun q l => pure (H q, l ++ [(q, H q)])).run log =
          ProbComp.unifFin m >>= fun r =>
            (ProbOracleComp.runState (cont r) fun q l => pure (H q, l ++ [(q, H q)])).run log := by
        change (ProbOracleComp.runState (OracleComp.query (Sum.inl m) >>= cont) _).run log = _
        rw [runState_bind]
        rfl
      rw [hl, hr, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun r => ih r log)
    | inr pt =>
      have hl : (ProbOracleComp.run (captureQueries
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr pt)) cont)) fun x => pure (H x)) =
          (fun p => (p.1, pt :: p.2)) <$>
            ProbOracleComp.run (captureQueries (cont (H pt))) fun x => pure (H x) := by
        change ProbOracleComp.run (ProbOracleComp.query pt >>=
          fun r => (fun p => (p.1, pt :: p.2)) <$> captureQueries (cont r)) _ = _
        rw [run_bind, run_query, pure_bind, run_map]
      have hstep : (ProbOracleComp.runState
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr pt)) cont)
          fun q l => pure (H q, l ++ [(q, H q)])).run log =
          (ProbOracleComp.runState (cont (H pt)) fun q l => pure (H q, l ++ [(q, H q)])).run
            (log ++ [(pt, H pt)]) := by
        change (ProbOracleComp.runState (OracleComp.query (Sum.inr pt) >>= cont) _).run log = _
        rw [runState_bind]
        rfl
      rw [hl, ProbComp.eval_map, ih (H pt) (log ++ [(pt, H pt)]), hstep, PMF.map_comp]
      classical
      ext z
      simp only [PMF.map_apply]
      refine tsum_congr fun w => ?_
      by_cases hw : w ∈ (ProbComp.eval ((ProbOracleComp.runState (cont (H pt))
          fun q l => pure (H q, l ++ [(q, H q)])).run (log ++ [(pt, H pt)]))).support
      · obtain ⟨tail, ht⟩ := prefix_runLog_from H (cont (H pt)) (log ++ [(pt, H pt)]) w hw
        have heq : (w.1, pt :: (w.2.drop (log ++ [(pt, H pt)]).length).map Prod.fst) =
            (w.1, (w.2.drop log.length).map Prod.fst) := by
          congr 1
          rw [← ht]
          simp [List.drop_append]
        dsimp only [Function.comp_def]
        by_cases h1 : z = (w.1, (w.2.drop log.length).map Prod.fst)
        · rw [ite_eq_left (heq.symm ▸ h1), ite_eq_left h1]
        · rw [ite_eq_right (fun h => h1 (heq ▸ h)), ite_eq_right h1]
      · simp [(PMF.apply_eq_zero_iff _ w).mpr hw]

/-- `captureQueries` executed against a deterministic oracle produces the exact query list of
`ProbOracleComp.runLog` projected onto query points. -/
public theorem eval_captureQueries_run {D R α : Type}
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α) :
    ProbComp.eval ((captureQueries p).run fun x => pure (H x)) =
      (ProbComp.eval (p.runLog fun x => pure (H x))).map
        fun z => (z.1, z.2.map Prod.fst) := by
  have h := eval_captureQueries_run_from H p []
  simpa [runLog] using h

/-- Hitting probability under `captureQueries` equals the `runLog` query-hit probability. -/
public theorem prob_captureQueries_mem_eq_runLog {D R α : Type} [DecidableEq D]
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α) (target : D) :
    Pr[((captureQueries p).run fun x => pure (H x)) >>= fun z => pure (decide (target ∈ z.2))] =
      (((ProbComp.eval (p.runLog fun x => pure (H x))).map
        fun z => z.2.any fun q => decide (q.1 = target)) true).toReal := by
  have heq : ProbComp.eval (((captureQueries p).run fun x => pure (H x)) >>=
      fun z => pure (decide (target ∈ z.2))) =
      (ProbComp.eval (p.runLog fun x => pure (H x))).map
        fun z => z.2.any fun q => decide (q.1 = target) := by
    rw [ProbComp.eval_bind, eval_captureQueries_run, PMF.bind_map]
    simp only [ProbComp.eval_pure]
    change (ProbComp.eval (p.runLog fun x => pure (H x))).map
      (fun z => decide (target ∈ z.2.map Prod.fst)) = _
    congr 1
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.mem_map, List.any_eq_true]
  change (ProbComp.eval _ true).toReal = _
  rw [heq]

/-! ### Security Experiments and `AI-ROM` Games -/

section Experiments

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [DecidableEq G]
  [Fintype R] [Nonempty R]
  (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)

/-- Real salted hashed-DH experiment: sample `a`, `x`, `y`, derive
`k = H(a, x * g, y * g, (x * y) * g)`, and invoke `B ((a, x * g, y * g), k)`. -/
@[expose] public noncomputable def saltedDhkeRealExp
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let k ← ProbOracleComp.query (a, (x • g, y • g), (x * y) • g)
  B ((a, x • g, y • g), k)

/-- Ideal salted hashed-DH experiment: replace the session key with a fresh uniform draw `k`. -/
@[expose] public noncomputable def saltedDhkeIdealExp
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let k ← ProbOracleComp.sample ($ᵗ R)
  B ((a, x • g, y • g), k)

/-- DH-hitting experiment: give `B` a transcript with an independent uniform key `k`, and return
`true` iff `B` queries the matching DH point `(a, (x * g, y * g), (x * y) * g)`. -/
@[expose] public noncomputable def saltedDhkeHitExp
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let k ← ProbOracleComp.sample ($ᵗ R)
  let z ← captureQueries (B ((a, x • g, y • g), k))
  return decide ((a, (x • g, y • g), (x * y) • g) ∈ z.2)

/-- Oracle-aided CDH experiment on a salted transcript `(a, x * g, y * g)`. -/
@[expose] public noncomputable def saltedDhkeCdhExp
    (C : (Salt × G × G) → ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) G) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let z ← C (a, x • g, y • g)
  return decide (z = (x * y) • g)

end Experiments

section Games

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype R] [Nonempty R]
  (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) {S : ℕ}

/-- Real `AI-ROM` session-key game for salted hashed-DH key exchange. -/
@[expose] public noncomputable def saltedDhkeRealGame
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool) :
    Game :=
  airomGame (saltedDhkeRealExp q g) A

/-- Ideal `AI-ROM` session-key game for salted hashed-DH key exchange. -/
@[expose] public noncomputable def saltedDhkeIdealGame
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool) :
    Game :=
  airomGame (saltedDhkeIdealExp q g) A

/-- `AI-ROM` DH-hitting game for salted hashed-DH key exchange. -/
@[expose] public noncomputable def saltedDhkeHitGame
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool) :
    Game :=
  airomGame (saltedDhkeHitExp q g) A

/-- `AI-ROM` CDH game on salted Diffie-Hellman transcripts. -/
@[expose] public noncomputable def saltedDhkeCdhGame
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (Salt × G × G) G) : Game :=
  airomGame (saltedDhkeCdhExp q g) A

end Games

/-! ### Query-Extraction Reductions to CDH -/

/-- Extract a candidate CDH answer from a `T`-query distinguisher `B` by sampling a random session
key `k`, logging `B`'s oracle queries, and returning the shared-element coordinate of a uniformly
chosen query index (or `0` when `T = 0`). -/
@[expose] public noncomputable def saltedDhkeToCdh {Salt G R : Type}
    [AddCommGroup G] [Fintype R] [Nonempty R] (T : ℕ)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    (Salt × G × G) → ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) G :=
  match T with
  | 0 => fun _ => pure 0
  | T' + 1 => fun (a, u, v) => do
    let k ← ProbOracleComp.sample ($ᵗ R)
    let z ← captureQueries (B ((a, u, v), k))
    let i ← ProbOracleComp.sample ($ᵗ Fin (T' + 1))
    return (z.2.getD i.val (a, (u, v), 0)).2.2

/-- Oracle-free CDH adversary targeting `Cslib.Crypto.cdhExperiment`, obtained by fixing the oracle
table `H`, salt `a`, and session key `k` inside `saltedDhkeToCdh`. -/
@[expose] public noncomputable def saltedDhkeToFiniteCdh {Salt G R : Type}
    [AddCommGroup G] (T : ℕ)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (H : SaltedDhkeDomain Salt G → R) (a : Salt) (k : R) : G → G → ProbComp G :=
  match T with
  | 0 => fun _ _ => pure 0
  | T' + 1 => fun u v => do
    let z ← (captureQueries (B ((a, u, v), k))).run fun pt => pure (H pt)
    let i ← $ᵗ Fin (T' + 1)
    return (z.2.getD i.val (a, (u, v), 0)).2.2

/-! ### Query Bounds -/

section QueryBounds

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt]
  [AddCommGroup G]
  {q T : ℕ} [NeZero q] [Module (ZMod q) G] {g : G}

/-- `saltedDhkeRealExp` makes at most `T + 1` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedDhkeRealExp
    {B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDhkeRealExp q g B).IsQueryBounded (T + 1) := by
  unfold saltedDhkeRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun y =>
        ((IsQueryBounded.query (a, (x • g, y • g), (x * y) • g)).bind (m := T)
          fun k => hB ((a, x • g, y • g), k)).mono (Nat.add_comm 1 T).le

/-- `saltedDhkeIdealExp` makes at most `T` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedDhkeIdealExp [Fintype R] [Nonempty R]
    {B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDhkeIdealExp q g B).IsQueryBounded T := by
  unfold saltedDhkeIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun y =>
        (IsQueryBounded.sample ($ᵗ R)).bind fun k => hB ((a, x • g, y • g), k)

/-- `saltedDhkeHitExp` makes at most `T` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedDhkeHitExp [DecidableEq Salt] [DecidableEq G]
    [Fintype R] [Nonempty R]
    {B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDhkeHitExp q g B).IsQueryBounded T := by
  unfold saltedDhkeHitExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun y =>
        (IsQueryBounded.sample ($ᵗ R)).bind fun k =>
          (isQueryBounded_captureQueries (hB ((a, x • g, y • g), k))).bind fun _ => .pure _ 0

/-- `saltedDhkeCdhExp` makes at most `T` oracle queries when `C` makes at most `T`. -/
public theorem isQueryBounded_saltedDhkeCdhExp [DecidableEq G]
    {C : (Salt × G × G) → ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) G}
    (hC : ∀ c, (C c).IsQueryBounded T) :
    (saltedDhkeCdhExp q g C).IsQueryBounded T := by
  unfold saltedDhkeCdhExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun y =>
        (hC (a, x • g, y • g)).bind fun _ => .pure _ 0

omit [Fintype Salt] [Nonempty Salt] in
/-- `saltedDhkeToCdh T B` makes at most `T` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedDhkeToCdh [Fintype R] [Nonempty R]
    {B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) (c : Salt × G × G) :
    (saltedDhkeToCdh T B c).IsQueryBounded T := by
  cases T with
  | zero => exact .pure 0 0
  | succ T' =>
    rcases c with ⟨a, u, v⟩
    unfold saltedDhkeToCdh
    simpa using (IsQueryBounded.sample ($ᵗ R)).bind fun k =>
      (isQueryBounded_captureQueries (hB ((a, u, v), k))).bind fun _ =>
        (IsQueryBounded.sample ($ᵗ Fin (T' + 1))).bind fun _ => .pure _ 0

end QueryBounds

/-! ### `PMF` Unfolding Lemmas -/

section RunLemmas

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt]
  [AddCommGroup G]
  (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)

/-- `PMF` evaluation of `saltedDhkeRealExp` against a fixed oracle `H`. -/
public theorem eval_saltedDhkeRealExp_run (H : SaltedDhkeDomain Salt G → R)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbComp.eval ((saltedDhkeRealExp q g B).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            ProbComp.eval ((B ((a, x • g, y • g), saltedDhkeKey g H a x y)).run
              fun pt => pure (H pt)) := by
  simp only [saltedDhkeRealExp, saltedDhkeKey, run_bind, run_sample, run_query,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]

/-- `PMF` evaluation of `saltedDhkeIdealExp` against a fixed oracle `H`. -/
public theorem eval_saltedDhkeIdealExp_run [Fintype R] [Nonempty R]
    (H : SaltedDhkeDomain Salt G → R)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbComp.eval ((saltedDhkeIdealExp q g B).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype R).bind fun k =>
              ProbComp.eval ((B ((a, x • g, y • g), k)).run fun pt => pure (H pt)) := by
  simp only [saltedDhkeIdealExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- `PMF` evaluation of `saltedDhkeHitExp` against a fixed oracle `H`. -/
public theorem eval_saltedDhkeHitExp_run [DecidableEq Salt] [DecidableEq G]
    [Fintype R] [Nonempty R] (H : SaltedDhkeDomain Salt G → R)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbComp.eval ((saltedDhkeHitExp q g B).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype R).bind fun k =>
              ProbComp.eval ((captureQueries (B ((a, x • g, y • g), k))).run
                (fun pt => pure (H pt)) >>= fun z =>
                  pure (decide ((a, (x • g, y • g), (x * y) • g) ∈ z.2))) := by
  simp only [saltedDhkeHitExp, run_bind, run_sample, run_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform]

/-- `PMF` evaluation of `saltedDhkeCdhExp` against a fixed oracle `H`. -/
public theorem eval_saltedDhkeCdhExp_run [DecidableEq G]
    (H : SaltedDhkeDomain Salt G → R)
    (C : (Salt × G × G) → ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) G) :
    ProbComp.eval ((saltedDhkeCdhExp q g C).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            ProbComp.eval ((C (a, x • g, y • g)).run (fun pt => pure (H pt)) >>= fun z =>
              pure (decide (z = (x * y) • g))) := by
  simp only [saltedDhkeCdhExp, run_bind, run_sample, run_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Running `saltedDhkeCdhExp` on `saltedDhkeToCdh T B` against a fixed oracle `H` equals the
average of `Cslib.Crypto.cdhExperiment` over `a` and `k` on `saltedDhkeToFiniteCdh T B H a k`. -/
public theorem eval_saltedDhkeCdhExp_toCdh_eq_finite [DecidableEq G]
    [Fintype R] [Nonempty R] (T : ℕ)
    (H : SaltedDhkeDomain Salt G → R)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbComp.eval ((saltedDhkeCdhExp q g (saltedDhkeToCdh T B)).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype R).bind fun k =>
          ProbComp.eval (cdhExperiment q g (saltedDhkeToFiniteCdh T B H a k)) := by
  rw [eval_saltedDhkeCdhExp_run]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  cases T with
  | zero =>
    simp [saltedDhkeToCdh, saltedDhkeToFiniteCdh, cdhExperiment,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_const, PMF.map, Function.comp_def]
  | succ T' =>
    simp only [saltedDhkeToCdh, saltedDhkeToFiniteCdh, cdhExperiment, run_bind, run_sample,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, bind_assoc]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    conv_rhs => rw [PMF.bind_comm]

end RunLemmas

end Cslib.Crypto.AIROM
