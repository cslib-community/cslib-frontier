/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Single-Query Ideal-OT Factorization for Salted Chou-Orlandi OT

Establishes that `saltedCoOtSimLoop g m0 m1 s a B` factors identically through a
message-independent ideal-world simulator `saltedCoOtIdealOTSim g s a B` having oracle access to
the shared random oracle (`Sum.inl`) and an Ideal 1-out-of-2 OT oracle (`Sum.inr : Bool ->
BitString mLen`):

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOtIdealOTSim_otQueries_le_one`: on every
  execution path, `saltedCoOtIdealOTSim` makes at most `1` query to the Ideal-OT oracle (`Sum.inr`).
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.run_saltedCoOtIdealOTSim_eq_simLoop`: instantiating the
  Ideal-OT oracle with `c |-> if c then m1 else m0` recovers `saltedCoOtSimLoop g m0 m1 s a B`
  identically, formally guaranteeing that the unchosen sender message is never accessed.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.ProbOracleComp
open scoped Probability

section IdealOT

variable {Salt G State : Type} {q mLen : ℕ}

/-- Ideal-world stage-2 handler independent of `(m0, m1)`: on the first query to `q0`
(respectively `q1`), queries the external Ideal-OT oracle `Sum.inr false` (respectively
`Sum.inr true`) once and caches the resulting programmed pad. -/
@[expose] public def coOtIdealStage2Handler [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (ct0 ct1 : BitString mLen) :
    SaltedCoOtDomain Salt G →
      StateT (Option (Bool × BitString mLen))
        (ProbOracleComp (fun _ : SaltedCoOtDomain Salt G ⊕ Bool => BitString mLen))
        (BitString mLen) :=
  fun x st =>
    match st with
    | some (false, pad) =>
      if x = q0 then pure (pad, some (false, pad))
      else ProbOracleComp.query (Sum.inl x) >>= fun r => pure (r, some (false, pad))
    | some (true, pad) =>
      if x = q1 then pure (pad, some (true, pad))
      else ProbOracleComp.query (Sum.inl x) >>= fun r => pure (r, some (true, pad))
    | none =>
      if x = q0 then
        ProbOracleComp.query (Sum.inr false) >>= fun m =>
          pure (ct0 + m, some (false, ct0 + m))
      else if x = q1 then
        ProbOracleComp.query (Sum.inr true) >>= fun m =>
          pure (ct1 + m, some (true, ct1 + m))
      else
        ProbOracleComp.query (Sum.inl x) >>= fun r => pure (r, none)

/-- Message-independent ideal-world OT simulator querying the shared RO via `Sum.inl` and a
single-query Ideal-OT oracle via `Sum.inr`. -/
@[expose] public noncomputable def saltedCoOtIdealOTSim [DecidableEq Salt] [Sub G]
    [SMul (ZMod q) G] [DecidableEq G] (g : G) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G ⊕ Bool => BitString mLen) Bool := do
  let A := saltedCoOtSenderMsg g a
  let liftRO : SaltedCoOtDomain Salt G →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G ⊕ Bool => BitString mLen) (BitString mLen) :=
    fun x => ProbOracleComp.query (Sum.inl x)
  let traceRO := OracleComp.traceHandler liftRO (fun x _ => [x])
  let (r1, log1) ← (ProbOracleComp.simulateState traceRO (B (Sum.inl (s, A)))).run []
  match r1 with
  | Sum.inr guess => return guess
  | Sum.inl out1 =>
    let q0 := saltedCoOtKey0Input s a A out1.recvMsg
    let q1 := saltedCoOtKey1Input s a A out1.recvMsg
    if q0 ∈ log1 then
      let m0 ← ProbOracleComp.query (Sum.inr false)
      let k0 ← ProbOracleComp.query (Sum.inl q0)
      let ct1 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      match ← ProbOracleComp.simulate liftRO (B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0, ct1⟩⟩)) with
      | Sum.inr guess => return guess
      | Sum.inl _ => return false
    else if q1 ∈ log1 then
      let m1 ← ProbOracleComp.query (Sum.inr true)
      let ct0 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let k1 ← ProbOracleComp.query (Sum.inl q1)
      match ← ProbOracleComp.simulate liftRO (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + k1⟩⟩)) with
      | Sum.inr guess => return guess
      | Sum.inl _ => return false
    else
      let ct0 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let ct1 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let (r2, _) ← (ProbOracleComp.simulateState
        (coOtIdealStage2Handler q0 q1 ct0 ct1)
        (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩))).run none
      match r2 with
      | Sum.inr guess => return guess
      | Sum.inl _ => return false

private abbrev otExtCost (Salt G : Type) : SaltedCoOtDomain Salt G ⊕ Bool → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

private abbrev otCost (Salt G : Type) : ℕ ⊕ (SaltedCoOtDomain Salt G ⊕ Bool) → ℕ :=
  Sum.elim (fun _ => 0) (otExtCost Salt G)

private theorem isCostBounded_zero {α : Type}
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ : ℕ => 0) (fun _ : SaltedCoOtDomain Salt G => 0)) p
      0 := by
  induction p using OracleComp.induction with
  | pure a => exact .pure a 0
  | query_bind qx cont ih =>
    cases qx with
    | inl m => exact (OracleComp.IsCostBounded.liftBind (Sum.inl m) cont 0 ih).mono (by simp)
    | inr x => exact (OracleComp.IsCostBounded.liftBind (Sum.inr x) cont 0 ih).mono (by simp)

private theorem otCost_bind_pure {α β γ : Type} {c1 c2 c : ℕ}
    {p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G ⊕ Bool => BitString mLen) α}
    (hp : OracleComp.IsCostBounded (otCost Salt G) p c1) {f : α → β}
    {k : β → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G ⊕ Bool => BitString mLen) γ}
    (hk : ∀ a, OracleComp.IsCostBounded (otCost Salt G) (k (f a)) c2) (hc : c1 + c2 ≤ c) :
    OracleComp.IsCostBounded (otCost Salt G) ((p >>= fun a => pure (f a)) >>= k) c := by
  rw [bind_assoc]
  exact OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind hp (m := c2) fun a => by simpa only [pure_bind] using hk a) hc

private theorem otCost_idealStage2 [DecidableEq Salt] [DecidableEq G] {α : Type}
    (q0 q1 : SaltedCoOtDomain Salt G) (ct0 ct1 : BitString mLen)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α) :
    ∀ st : Option (Bool × BitString mLen),
      OracleComp.IsCostBounded (otCost Salt G)
        ((ProbOracleComp.simulateState (coOtIdealStage2Handler q0 q1 ct0 ct1) p).run st)
        (if st.isSome then 0 else 1) := by
  induction p using OracleComp.induction with
  | pure a => exact fun st => .pure (a, st) _
  | query_bind qx cont ih =>
    intro st
    cases qx with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont from rfl,
        simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift]
      exact otCost_bind_pure (isCostBounded_sample (otExtCost Salt G) _) (fun a => ih a st)
        (by omega)
    | inr x =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont =
          ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
            cont from rfl,
        simulateState_bind, simulateState_query, StateT.run_bind]
      cases st with
      | none =>
        simp only [StateT.run, coOtIdealStage2Handler, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte]
        split_ifs
        · exact otCost_bind_pure (isCostBounded_query (otExtCost Salt G) (Sum.inr false))
            (fun m => by simpa [StateT.run] using ih (ct0 + m) (some (false, ct0 + m)))
            (by simp [otExtCost])
        · exact otCost_bind_pure (isCostBounded_query (otExtCost Salt G) (Sum.inr true))
            (fun m => by simpa [StateT.run] using ih (ct1 + m) (some (true, ct1 + m)))
            (by simp [otExtCost])
        · exact otCost_bind_pure (isCostBounded_query (otExtCost Salt G) (Sum.inl x))
            (fun r => by simpa [StateT.run] using ih r none) (by simp [otExtCost])
      | some bp =>
        rcases bp with ⟨c, pad⟩
        have hstep (qT : SaltedCoOtDomain Salt G) : OracleComp.IsCostBounded (otCost Salt G)
            ((if x = qT then pure (pad, some (c, pad))
              else ProbOracleComp.query (Sum.inl x) >>= fun r => pure (r, some (c, pad))) >>=
              fun (r, st') => (ProbOracleComp.simulateState
                (coOtIdealStage2Handler q0 q1 ct0 ct1) (cont r)).run st') 0 := by
          split_ifs
          · rw [pure_bind]
            simpa [StateT.run] using ih pad (some (c, pad))
          · exact otCost_bind_pure (isCostBounded_query (otExtCost Salt G) (Sum.inl x))
              (fun r => by simpa [StateT.run] using ih r (some (c, pad))) (by simp [otExtCost])
        cases c with
        | false => simpa [StateT.run, coOtIdealStage2Handler] using hstep q0
        | true => simpa [StateT.run, coOtIdealStage2Handler] using hstep q1

/-- **Single-Query Ideal-OT Guarantee.** On every execution path, `saltedCoOtIdealOTSim` makes at
most `1` query to the external Ideal-OT oracle (`Sum.inr`). -/
public theorem saltedCoOtIdealOTSim_otQueries_le_one [DecidableEq Salt] [Sub G]
    [SMul (ZMod q) G] [DecidableEq G] (g : G) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (saltedCoOtIdealOTSim g s a B) 1 := by
  unfold saltedCoOtIdealOTSim
  let liftRO : SaltedCoOtDomain Salt G →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G ⊕ Bool => BitString mLen) (BitString mLen) :=
    fun x => ProbOracleComp.query (Sum.inl x)
  let traceRO := OracleComp.traceHandler liftRO (fun x _ => [x])
  have htr : OracleComp.IsCostBounded (otCost Salt G)
      ((ProbOracleComp.simulateState traceRO (B (Sum.inl (s, saltedCoOtSenderMsg g a)))).run [])
      0 :=
    ProbOracleComp.IsCostBounded.run_interpret (handler := traceRO) (fun x log => by
      simp only [traceRO, liftRO, StateT.run, OracleComp.traceHandler_apply, map_eq_pure_bind]
      exact ((isCostBounded_query (otExtCost Salt G) (Sum.inl x)).bind (m := 0)
        fun _ => .pure _ 0).mono (by simp [otExtCost])) (isCostBounded_zero _) []
  refine (htr.bind (m := 1) fun (r1, log1) => ?_).mono (by omega)
  cases r1 with
  | inr guess => exact .pure guess 1
  | inl out1 =>
    dsimp only
    let q0 := saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg
    let q1 := saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg
    have hsim (ct : SaltedCoOtCiphertext mLen) : OracleComp.IsCostBounded (otCost Salt G)
        (ProbOracleComp.simulate liftRO
          (B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ct⟩)) >>= fun r2 =>
            match r2 with | Sum.inr guess => pure guess | Sum.inl _ => pure false) 0 :=
      ((isCostBounded_simulate (cost := fun _ => 0) (cost' := otExtCost Salt G)
        (handler := liftRO) (fun x => isCostBounded_query (otExtCost Salt G) (Sum.inl x))
        (isCostBounded_zero _)).bind (m := 0) fun r2 =>
          match r2 with | Sum.inr g => .pure g 0 | Sum.inl _ => .pure false 0).mono (by omega)
    split_ifs
    · exact ((isCostBounded_query (otExtCost Salt G) (Sum.inr false)).bind (m := 0) fun _ =>
        ((isCostBounded_query (otExtCost Salt G) (Sum.inl q0)).bind (m := 0) fun _ =>
          ((isCostBounded_sample (otExtCost Salt G) _).bind (m := 0) fun _ => hsim _).mono
            (by omega)).mono (by simp [otExtCost])).mono (by simp [otExtCost])
    · exact ((isCostBounded_query (otExtCost Salt G) (Sum.inr true)).bind (m := 0) fun _ =>
        ((isCostBounded_sample (otExtCost Salt G) _).bind (m := 0) fun _ =>
          ((isCostBounded_query (otExtCost Salt G) (Sum.inl q1)).bind (m := 0) fun _ =>
            hsim _).mono (by simp [otExtCost])).mono (by omega)).mono (by simp [otExtCost])
    · refine ((isCostBounded_sample (otExtCost Salt G) _).bind (m := 1) fun ct0 =>
        ((isCostBounded_sample (otExtCost Salt G) _).bind (m := 1) fun ct1 => ?_).mono
          (by omega)).mono (by omega)
      have hst2 : OracleComp.IsCostBounded (otCost Salt G)
          ((ProbOracleComp.simulateState (coOtIdealStage2Handler q0 q1 ct0 ct1)
            (B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ⟨ct0, ct1⟩⟩))).run none) 1 := by
        simpa using otCost_idealStage2 q0 q1 ct0 ct1 _ none
      exact (hst2.bind (m := 0) fun (r2, _) =>
        match r2 with | Sum.inr g => .pure g 0 | Sum.inl _ => .pure false 0).mono (by omega)

private theorem run_idealStage2_eq_simStage2 [DecidableEq Salt] [DecidableEq G] {α : Type}
    (q0 q1 : SaltedCoOtDomain Salt G) (m0 m1 ct0 ct1 : BitString mLen)
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (st : Option Bool) :
    let liftSt : Option Bool → Option (Bool × BitString mLen) :=
      fun s => s.map fun c => (c, if c then ct1 + m1 else ct0 + m0)
    ((ProbOracleComp.simulateState (coOtIdealStage2Handler q0 q1 ct0 ct1) p).run (liftSt st)).run
        (Sum.elim (fun x => pure (H x)) (fun c => pure (if c then m1 else m0))) =
      (fun p : α × Option Bool => (p.1, liftSt p.2)) <$>
        ((ProbOracleComp.simulateState (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1)) p).run
          st).run (fun x => pure (H x)) := by
  intro liftSt
  let O := Sum.elim (fun x : SaltedCoOtDomain Salt G => (pure (H x) : ProbComp (BitString mLen)))
    (fun c : Bool => pure (if c then m1 else m0))
  induction p using OracleComp.induction generalizing st with
  | pure a =>
    simp only [simulateState_pure, StateT.run_pure, run_pure, map_pure]
  | query_bind qx cont ih =>
    cases qx with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont from rfl]
      simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
        run_bind, run_sample, bind_assoc, pure_bind, map_bind]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun a => ih a st)
    | inr x =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont =
          ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
            cont from rfl]
      simp only [simulateState_bind, simulateState_query, StateT.run_bind, run_bind]
      cases st with
      | none =>
        dsimp only [liftSt, StateT.run, Option.map_none, coOtIdealStage2Handler,
          coOtSimStage2Handler]
        split_ifs
        · simpa only [run_bind, run_query, run_pure, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
            pure_bind, StateT.run, liftSt, Option.map_some] using ih (ct0 + m0) (some false)
        · simpa only [run_bind, run_query, run_pure, Sum.elim_inr, ↓reduceIte, pure_bind,
            StateT.run, liftSt, Option.map_some] using ih (ct1 + m1) (some true)
        · simpa only [run_bind, run_query, run_pure, Sum.elim_inl, pure_bind, StateT.run, liftSt,
            Option.map_none] using ih (H x) none
      | some c =>
        cases c with
        | false =>
          simp only [liftSt, StateT.run, Option.map_some, Bool.false_eq_true, ↓reduceIte,
            coOtIdealStage2Handler, coOtSimStage2Handler]
          split_ifs
          · simpa only [run_pure, pure_bind, StateT.run, liftSt, Option.map_some,
              Bool.false_eq_true, ↓reduceIte] using ih (ct0 + m0) (some false)
          · simpa only [run_bind, run_query, run_pure, Sum.elim_inl, pure_bind, StateT.run, liftSt,
              Option.map_some, Bool.false_eq_true, ↓reduceIte] using ih (H x) (some false)
        | true =>
          simp only [liftSt, StateT.run, Option.map_some, ↓reduceIte, coOtIdealStage2Handler,
            coOtSimStage2Handler]
          split_ifs
          · simpa only [run_pure, pure_bind, StateT.run, liftSt, Option.map_some,
              ↓reduceIte] using ih (ct1 + m1) (some true)
          · simpa only [run_bind, run_query, run_pure, Sum.elim_inl, pure_bind, StateT.run, liftSt,
              Option.map_some, ↓reduceIte] using ih (H x) (some true)

/-- **Ideal-OT Factorization Identity.** Running `saltedCoOtIdealOTSim` against random oracle `H`
and Ideal-OT oracle `c |-> m_c` equals running `saltedCoOtSimLoop g m0 m1 s a B` against `H`. -/
public theorem run_saltedCoOtIdealOTSim_eq_simLoop [DecidableEq Salt] [Sub G] [SMul (ZMod q) G]
    [DecidableEq G] (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) (H : SaltedCoOtDomain Salt G → BitString mLen) :
    (saltedCoOtIdealOTSim g s a B).run
        (Sum.elim (fun x => pure (H x)) (fun c => pure (if c then m1 else m0))) =
      (saltedCoOtSimLoop g m0 m1 s a B).run (fun x => pure (H x)) := by
  let O := Sum.elim (fun x : SaltedCoOtDomain Salt G => (pure (H x) : ProbComp (BitString mLen)))
    (fun c : Bool => pure (if c then m1 else m0))
  have hst1 :
      ((ProbOracleComp.simulateState
        (OracleComp.traceHandler (fun x => ProbOracleComp.query (Sum.inl x)) (fun x _ => [x]))
        (B (Sum.inl (s, saltedCoOtSenderMsg g a)))).run []).run O =
      ((ProbOracleComp.simulateState coOtTrace
        (B (Sum.inl (s, saltedCoOtSenderMsg g a)))).run []).run (fun x => pure (H x)) := by
    rw [run_simulateState, run_simulateState]
    congr 1
  unfold saltedCoOtIdealOTSim saltedCoOtSimLoop
  rw [run_bind, run_bind, hst1]
  refine congrArg (_ >>= ·) (funext fun (r1, log1) => ?_)
  cases r1 with
  | inr guess => rfl
  | inl out1 =>
    dsimp only
    have hr2 (r2 : SaltedCoOtStage1Out G State ⊕ Bool) :
        (match r2 with
          | Sum.inr guess => (pure guess : ProbOracleComp _ Bool)
          | Sum.inl _ => pure false).run
            (Sum.elim (fun x => pure (H x)) (fun c : Bool => pure (if c then m1 else m0))) =
        (match r2 with
          | Sum.inr guess => (pure guess : ProbOracleComp _ Bool)
          | Sum.inl _ => pure false).run (fun x => pure (H x)) := by
      cases r2 with
      | inr _ => rfl
      | inl _ => rfl
    split_ifs
    · simp only [run_bind, run_query, run_sample, run_simulate, Sum.elim_inl, Sum.elim_inr,
        Bool.false_eq_true, ↓reduceIte, pure_bind, hr2]
      rfl
    · simp only [run_bind, run_query, run_sample, run_simulate, Sum.elim_inl, Sum.elim_inr,
        ↓reduceIte, pure_bind, hr2]
      rfl
    · simp only [run_bind, run_sample]
      refine congrArg (_ >>= ·) (funext fun ct0 => congrArg (_ >>= ·) (funext fun ct1 => ?_))
      have hst2 := run_idealStage2_eq_simStage2
        (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
        (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
        m0 m1 ct0 ct1 H
        (B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ⟨ct0, ct1⟩⟩)) none
      dsimp only [Option.map_none] at hst2
      rw [hst2, map_eq_pure_bind, bind_assoc]
      refine congrArg (_ >>= ·) (funext fun (r2, _) => ?_)
      rw [pure_bind]
      exact hr2 r2

end IdealOT

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
