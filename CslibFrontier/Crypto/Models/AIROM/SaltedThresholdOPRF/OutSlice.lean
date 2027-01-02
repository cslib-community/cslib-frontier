/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.OracleFactor
public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.SliceTrack
import Mathlib.Tactic.Linarith

/-!
# Output-Slice Forwarding and Cylinder-Coupling Helpers for Salted Threshold OPRFs

Internal proof-scaffolding module (not re-exported by the public umbrella
`CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF`) providing output-slice planting,
slice-forwarding simulation, `runState` logging bridges, and `cylinderAcc` coupling inequalities
consumed by `CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.BFROM`, `CDHLoopBridge`, and
`CDHHitBridge`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.plantOutSlice`: replace the `.hashOut` slice on salt `a`
  of a base oracle `H0` by `f : X x G -> OPRFOReply G Out` while keeping `.hashIn` fixed.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.outSliceHandler`: oracle handler forwarding salt-`a`
  `.hashOut` queries to `X x G -> OPRFOReply G Out` and answering all other queries from `H0`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.oprfTrackBody`: continuation body of
  `saltedThreshOPRFTrackLoop` after one adversary action.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.hitOutSliceLoop`: slice-level evaluation-hitting loop.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.extend_eq_plantOutSlice`: `Function.extend` identity.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.sum_toReal_plantOutSlice_eq`: unfixed `.hashOut`-slice
  resampling expectation identity for a `BitFixingOracle`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.run_simulate_outSliceHandler`: simulation bridge.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFPostLoop_eq`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFTrackLoop_eq`: uniform one-step loop
  unfoldings.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.run_hitOutSliceLoop_eq_runState`: `runState` logging
  bridge.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.abs_cylinderAcc_oprfLoop_sub_le`: `cylinderAcc`
  difference bound between real and ideal loops on an unfixed salt `a`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.exists_extractOutLog_getElem?_of_any`: index witness in
  `extractOutLog a log` for any logged salt-`a` `.hashOut` query within length `N`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.AIROM.SaltedVRF
open Cslib.Crypto.Protocols.SecretSharing
open scoped Probability

section OutSlice

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Replace the `.hashOut` slice on salt `a` of base oracle `H0` by `f`, leaving all `.hashIn`
queries and all salts `a' != a` unchanged. -/
@[expose] public def plantOutSlice [DecidableEq Salt] (a : Salt)
    (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (f : X × G → OPRFOReply G Out) : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out
  | (a', .hashOut x N) => if a' = a then f (x, N) else H₀ (a', .hashOut x N)
  | (a', .hashIn x) => H₀ (a', .hashIn x)

omit [AddCommGroup G] in
/-- `Function.extend` along `(x, N) |-> (a, .hashOut x N)` equals `plantOutSlice`. -/
public theorem extend_eq_plantOutSlice [DecidableEq Salt] (a : Salt)
    (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (f : X × G → OPRFOReply G Out) :
    Function.extend (fun p : X × G => (a, OPRFORequest.hashOut p.1 p.2)) f H₀ =
      plantOutSlice a H₀ f := by
  classical
  have hinj : Function.Injective fun p : X × G => (a, OPRFORequest.hashOut p.1 p.2) := by
    intro ⟨x₁, N₁⟩ ⟨x₂, N₂⟩ h
    simp only [Prod.mk.injEq, OPRFORequest.hashOut.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  funext ⟨a', req⟩
  cases req with
  | hashIn x =>
    have hnot : (a', OPRFORequest.hashIn x) ∉
        Set.range (fun p : X × G => (a, OPRFORequest.hashOut p.1 p.2)) := by
      rintro ⟨⟨_, _⟩, h⟩
      simp at h
    rw [Function.extend_apply' _ _ _ hnot]
    rfl
  | hashOut x N =>
    by_cases ha : a' = a
    · subst ha
      simpa [plantOutSlice] using hinj.extend_apply f H₀ (x, N)
    · have hnot : (a', OPRFORequest.hashOut x N) ∉
          Set.range (fun p : X × G => (a, OPRFORequest.hashOut p.1 p.2)) := by
        rintro ⟨⟨_, _⟩, h⟩
        exact ha (Prod.mk.inj h).1.symm
      simp [Function.extend_apply' _ _ _ hnot, plantOutSlice, ha]

/-- Forward salt-`a` `.hashOut` queries to `X x G -> OPRFOReply G Out` and answer all other
queries from `H0`. -/
@[expose] public def outSliceHandler [DecidableEq Salt] (a : Salt)
    (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) :
    SaltedThreshOPRFDomain Salt X G →
      ProbOracleComp (fun _ : X × G => OPRFOReply G Out) (OPRFOReply G Out)
  | (a', .hashOut x N) =>
    if a' = a then ProbOracleComp.query (x, N) else pure (H₀ (a', .hashOut x N))
  | (a', .hashIn x) => pure (H₀ (a', .hashIn x))

omit [AddCommGroup G] in
/-- Running an `outSliceHandler`-simulated program against `f` matches running against
`plantOutSlice a H0 f`. -/
public theorem run_simulate_outSliceHandler {α : Type} [DecidableEq Salt]
    (a : Salt) (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (f : X × G → OPRFOReply G Out)
    (prog : ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) α) :
    (ProbOracleComp.simulate (outSliceHandler a H₀) prog).run (fun p => pure (f p)) =
      prog.run (fun d => pure (plantOutSlice a H₀ f d)) := by
  induction prog with
  | pure _ => rfl
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
        (ProbOracleComp.simulate (outSliceHandler a H₀) (cont c)) _) =
        ProbComp.unifFin m >>= fun c => ProbOracleComp.run (cont c) _
      simp_rw [ih]
    | inr d =>
      rcases d with ⟨a', req⟩
      cases req with
      | hashIn x =>
        change ProbOracleComp.run (outSliceHandler a H₀ (a', .hashIn x) >>= fun r =>
          ProbOracleComp.simulate (outSliceHandler a H₀) (cont r)) _ =
          ProbOracleComp.run (cont (plantOutSlice a H₀ f (a', .hashIn x))) _
        simpa [outSliceHandler, plantOutSlice, run_bind, run_pure] using ih (H₀ (a', .hashIn x))
      | hashOut x N =>
        change ProbOracleComp.run (outSliceHandler a H₀ (a', .hashOut x N) >>= fun r =>
          ProbOracleComp.simulate (outSliceHandler a H₀) (cont r)) _ =
          ProbOracleComp.run (cont (plantOutSlice a H₀ f (a', .hashOut x N))) _
        by_cases ha : a' = a
        · simpa [outSliceHandler, plantOutSlice, ha, run_bind, run_query] using ih (f (x, N))
        · simpa [outSliceHandler, plantOutSlice, ha, run_bind, run_pure] using
            ih (H₀ (a', .hashOut x N))

omit [AddCommGroup G] in
private theorem seen_append_ne [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (a : Salt) {seen : List (X × G)}
    {pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)}
    {d : SaltedThreshOPRFDomain Salt X G} {r : OPRFOReply G Out}
    (hseen : ∀ pStar : X × G, decide (pStar ∈ seen) =
      pre.any fun q => decide (q.1 = (a, OPRFORequest.hashOut pStar.1 pStar.2)))
    (hne : ∀ pStar : X × G, d ≠ (a, OPRFORequest.hashOut pStar.1 pStar.2)) :
    ∀ pStar : X × G, decide (pStar ∈ seen) =
      (pre ++ [(d, r)]).any fun q => decide (q.1 = (a, OPRFORequest.hashOut pStar.1 pStar.2)) :=
  fun pStar => by simp [List.any_append, hne pStar, hseen pStar]

omit [AddCommGroup G] in
private theorem run_bindTrack_outSlice_eq_runState {α β : Type}
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (a : Salt) (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (f : X × G → OPRFOReply G Out)
    (p : ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) α)
    (k₁ : α → List (X × G) → ProbOracleComp (fun _ : X × G => OPRFOReply G Out) β)
    (k₂ : α → List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out) → ProbComp β) :
    ∀ (seen : List (X × G)) (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      (∀ pStar : X × G, decide (pStar ∈ seen) =
        pre.any fun q => decide (q.1 = (a, OPRFORequest.hashOut pStar.1 pStar.2))) →
      (∀ (v : α) (seen' : List (X × G))
          (pre' : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
        (∀ pStar : X × G, decide (pStar ∈ seen') =
          pre'.any fun q => decide (q.1 = (a, OPRFORequest.hashOut pStar.1 pStar.2))) →
        (k₁ v seen').run (fun q => pure (f q)) = k₂ v pre') →
      (bindTrack (ProbOracleComp.simulate (outSliceHandler a H₀) p) seen k₁).run
          (fun q => pure (f q)) =
        ((p.runState fun d l =>
            pure (plantOutSlice a H₀ f d, l ++ [(d, plantOutSlice a H₀ f d)])).run pre) >>=
          fun z => k₂ z.1 z.2 := by
  induction p with
  | pure v =>
    intro seen pre hseen hk
    change (k₁ v seen).run (fun q => pure (f q)) =
      ((ProbOracleComp.runState (pure v) _).run pre) >>= _
    simpa [runState_pure, StateT.run_pure] using hk v seen pre hseen
  | liftBind q cont ih =>
    intro seen pre hseen hk
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
        (bindTrack (ProbOracleComp.simulate (outSliceHandler a H₀) (cont c)) seen k₁) _) =
        (ProbComp.unifFin m >>= fun c => (ProbOracleComp.runState (cont c) _).run pre) >>= _
      rw [bind_assoc]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c seen pre hseen hk)
    | inr d =>
      rcases d with ⟨a', req⟩
      change ProbOracleComp.run (bindTrack (outSliceHandler a H₀ (a', req) >>= fun r =>
          ProbOracleComp.simulate (outSliceHandler a H₀) (cont r)) seen k₁) _ =
        ((ProbOracleComp.runState (cont (plantOutSlice a H₀ f (a', req))) _).run
          (pre ++ [((a', req), plantOutSlice a H₀ f (a', req))])) >>= _
      cases req with
      | hashIn x =>
        simpa [outSliceHandler, plantOutSlice, pure_bind, run_bind, run_pure] using
          ih (H₀ (a', .hashIn x)) seen (pre ++ [((a', .hashIn x), H₀ (a', .hashIn x))])
            (seen_append_ne a hseen fun _ h => by simp at h) hk
      | hashOut x N =>
        by_cases ha : a' = a
        · have hseen' (pStar : X × G) : decide (pStar ∈ (x, N) :: seen) =
              (pre ++ [((a', OPRFORequest.hashOut x N), f (x, N))]).any fun q =>
                decide (q.1 = (a, OPRFORequest.hashOut pStar.1 pStar.2)) := by
            rw [List.any_append, List.any_cons, List.any_nil, Bool.or_false, ← hseen pStar]
            simp only [List.mem_cons, ha, OPRFORequest.hashOut.injEq, Prod.ext_iff, Bool.decide_or,
              eq_comm (a := x), eq_comm (a := N)]
            exact Bool.or_comm _ _
          have hbt : bindTrack (ProbOracleComp.query (x, N) >>= fun r =>
              ProbOracleComp.simulate (outSliceHandler a H₀) (cont r)) seen k₁ =
              ProbOracleComp.query (x, N) >>= fun r =>
                bindTrack (ProbOracleComp.simulate (outSliceHandler a H₀) (cont r))
                  ((x, N) :: seen) k₁ := rfl
          simpa [outSliceHandler, plantOutSlice, ha, hbt, run_bind, run_query] using
            ih (f (x, N)) ((x, N) :: seen) (pre ++ [((a', .hashOut x N), f (x, N))]) hseen' hk
        · simpa [outSliceHandler, plantOutSlice, ha, pure_bind, run_bind, run_pure] using
            ih (H₀ (a', .hashOut x N)) seen
              (pre ++ [((a', .hashOut x N), H₀ (a', .hashOut x N))])
              (seen_append_ne a hseen fun _ h => ha (Prod.mk.inj h).1) hk

/-- Uniform one-step unfolding of `saltedThreshOPRFPostLoop`. -/
public theorem saltedThreshOPRFPostLoop_eq [DecidableEq X]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) (xStar : X) (rem : ℕ)
    (st : Option (State × (G ⊕ Out))) :
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    saltedThreshOPRFPostLoop params I g sk r a B xStar rem st =
      B ⟨C, corruptShares, a, st⟩ >>= fun resp =>
        match resp with
        | .guess b => pure b
        | .challenge _ _ => pure false
        | .eval server x blind st' =>
          match rem with
          | 0 => pure false
          | rem' + 1 =>
            if x = xStar then pure false
            else
              ProbOracleComp.query (a, OPRFORequest.hashIn x) >>= fun rep =>
                let partialEval := threshOPRFPartialEval
                  (Shamir.share params r sk server.val) ((blind : F) • rep.groupElem)
                saltedThreshOPRFPostLoop params I g sk r a B xStar rem'
                  (some (st', .inl partialEval)) := by
  cases rem <;> rw [saltedThreshOPRFPostLoop] <;>
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)

/-- Continuation body of `saltedThreshOPRFTrackLoop` after one adversary action. -/
@[expose] public noncomputable def oprfTrackBody [Fintype Out] [Nonempty Out] [DecidableEq X]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (isReal : Bool)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (rem : ℕ) (evalLog : List X) (resp : SaltedThreshOPRFAction F Party X State I) :
    ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out)
      (Bool × Option X) :=
  match resp with
  | .guess b => pure (b, none)
  | .challenge xStar stStar =>
    if xStar ∈ evalLog then pure (false, none)
    else
      (if isReal then
        ProbOracleComp.query (a, OPRFORequest.hashIn xStar) >>= fun repIn =>
          ProbOracleComp.query (a, OPRFORequest.hashOut xStar (sk • repIn.groupElem)) >>=
            fun repOut => pure repOut.output
       else ProbOracleComp.sample ($ᵗ Out)) >>= fun yStar =>
        saltedThreshOPRFPostLoop params I g sk r a B xStar rem (some (stStar, .inr yStar)) >>=
          fun b => pure (b, some xStar)
  | .eval server x blind st' =>
    match rem with
    | 0 => pure (false, none)
    | rem' + 1 =>
      ProbOracleComp.query (a, OPRFORequest.hashIn x) >>= fun rep =>
        let partialEval := threshOPRFPartialEval
          (Shamir.share params r sk server.val) ((blind : F) • rep.groupElem)
        saltedThreshOPRFTrackLoop params I g isReal sk r a B rem' (x :: evalLog)
          (some (st', .inl partialEval))

/-- Uniform one-step unfolding of `saltedThreshOPRFTrackLoop`. -/
public theorem saltedThreshOPRFTrackLoop_eq [Fintype Out] [Nonempty Out] [DecidableEq X]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (isReal : Bool)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out))) :
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    saltedThreshOPRFTrackLoop params I g isReal sk r a B rem evalLog st =
      B ⟨C, corruptShares, a, st⟩ >>= oprfTrackBody params I g isReal sk r a B rem evalLog := by
  cases rem <;> rw [saltedThreshOPRFTrackLoop] <;>
    exact congrArg (_ >>= ·) (funext fun resp => by
      cases resp <;> cases isReal <;> simp [oprfTrackBody])

private theorem simulate_saltedThreshOPRFTrackLoop_eq [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (isReal : Bool)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out))) :
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    ProbOracleComp.simulate (outSliceHandler a H₀)
        (Prod.fst <$> saltedThreshOPRFTrackLoop params I g isReal sk r a B rem evalLog st) =
      ProbOracleComp.simulate (outSliceHandler a H₀) (B ⟨C, corruptShares, a, st⟩) >>= fun resp =>
        match resp with
        | .guess b => pure b
        | .challenge xStar stStar =>
          if xStar ∈ evalLog then pure false
          else
            (if isReal then
              ProbOracleComp.query (xStar, sk • hashIn H₀ a xStar) >>= fun repOut =>
                pure repOut.output
             else ProbOracleComp.sample ($ᵗ Out)) >>= fun yStar =>
              ProbOracleComp.simulate (outSliceHandler a H₀)
                (saltedThreshOPRFPostLoop params I g sk r a B xStar rem (some (stStar, .inr yStar)))
        | .eval server x blind st' =>
          match rem with
          | 0 => pure false
          | rem' + 1 =>
            let partialEval := threshOPRFPartialEval (Shamir.share params r sk server.val)
              ((blind : F) • hashIn H₀ a x)
            ProbOracleComp.simulate (outSliceHandler a H₀)
              (Prod.fst <$> saltedThreshOPRFTrackLoop params I g isReal sk r a B rem' (x :: evalLog)
                (some (st', .inl partialEval))) := by
  dsimp only
  rw [saltedThreshOPRFTrackLoop_eq, map_bind, simulate_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp with
  | guess b => simp [oprfTrackBody]
  | challenge xStar stStar =>
    by_cases hm : xStar ∈ evalLog <;> cases isReal <;>
      simp [oprfTrackBody, hm, outSliceHandler, hashIn, map_bind, Functor.map_map, bind_pure_comp,
        simulate_bind, simulate_query, simulate_sample, simulate_pure, bind_assoc]
  | eval server x blind st' =>
    cases rem <;>
      simp [oprfTrackBody, outSliceHandler, hashIn, map_bind, simulate_bind, simulate_query,
        simulate_pure]

/-- Slice-level evaluation-hitting loop matching `saltedThreshOPRFHitExperiment` on an unfixed
salt `a`. -/
@[expose] public noncomputable def hitOutSliceLoop [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ℕ → List X → List (X × G) → Option (State × (G ⊕ Out)) →
      ProbOracleComp (fun _ : X × G => OPRFOReply G Out) Bool
  | rem, evalLog, seen, st =>
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    bindTrack (ProbOracleComp.simulate (outSliceHandler a H₀) (B ⟨C, corruptShares, a, st⟩))
      seen fun resp seen' =>
        match resp with
        | .guess _ => pure false
        | .challenge xStar stStar =>
          if xStar ∈ evalLog then pure false
          else
            ProbOracleComp.sample ($ᵗ Out) >>= fun yStar =>
              bindTrack (ProbOracleComp.simulate (outSliceHandler a H₀)
                (saltedThreshOPRFPostLoop params I g sk r a B xStar rem
                  (some (stStar, .inr yStar)))) seen'
                fun _ s => pure (decide ((xStar, sk • hashIn H₀ a xStar) ∈ s))
        | .eval server x blind st' =>
          match rem with
          | 0 => pure false
          | rem' + 1 =>
            let partialEval := threshOPRFPartialEval (Shamir.share params r sk server.val)
              ((blind : F) • hashIn H₀ a x)
            hitOutSliceLoop params I g sk r a H₀ B rem' (x :: evalLog) seen'
              (some (st', .inl partialEval))

/-- Exact bridge from `hitOutSliceLoop` to `runState` query logging under `plantOutSlice`. -/
public theorem run_hitOutSliceLoop_eq_runState [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (f : X × G → OPRFOReply G Out)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
      (seen : List (X × G)) (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      (∀ pStar : X × G, decide (pStar ∈ seen) =
        pre.any fun q => decide (q.1 = (a, OPRFORequest.hashOut pStar.1 pStar.2))) →
      (hitOutSliceLoop params I g sk r a H₀ B rem evalLog seen st).run (fun p => pure (f p)) =
        ((saltedThreshOPRFTrackLoop params I g false sk r a B rem evalLog st).runState
          (fun d l =>
            pure (plantOutSlice a H₀ f d, l ++ [(d, plantOutSlice a H₀ f d)]))).run pre >>=
          fun ⟨⟨_, chal⟩, log⟩ => match chal with
            | none => pure false
            | some xStar => pure (log.any fun q =>
                decide (q.1 = (a, OPRFORequest.hashOut xStar (sk • hashIn H₀ a xStar))))
  | rem, evalLog, st, seen, pre, hseen => by
    let logH : SaltedThreshOPRFDomain Salt X G →
        StateT (List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out))
          ProbComp (OPRFOReply G Out) :=
      fun d l => pure (plantOutSlice a H₀ f d, l ++ [(d, plantOutSlice a H₀ f d)])
    rw [hitOutSliceLoop, saltedThreshOPRFTrackLoop_eq, runState_bind, StateT.run_bind, bind_assoc]
    dsimp only
    refine run_bindTrack_outSlice_eq_runState a H₀ f (B _) _
      (fun resp pre' =>
        ((oprfTrackBody params I g false sk r a B rem evalLog resp).runState logH).run pre' >>=
          fun ⟨⟨_, chal⟩, log⟩ => match chal with
            | none => pure false
            | some xStar => pure (log.any fun q =>
                decide (q.1 = (a, OPRFORequest.hashOut xStar (sk • hashIn H₀ a xStar)))))
      seen pre hseen fun resp seen' pre' hseen' => ?_
    dsimp only [oprfTrackBody]
    cases resp with
    | guess b => simp [runState_pure, StateT.run_pure]
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · simp [hm, runState_pure, StateT.run_pure]
      · simp only [hm, ↓reduceIte, Bool.false_eq_true, run_bind, run_sample, runState_bind,
          runState_sample, StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc, runState_pure,
          StateT.run_pure]
        refine congrArg (($ᵗ Out) >>= ·) (funext fun yStar => ?_)
        exact run_bindTrack_outSlice_eq_runState a H₀ f _ _
          (fun _ pre'' => pure (pre''.any fun q =>
            decide (q.1 = (a, OPRFORequest.hashOut xStar (sk • hashIn H₀ a xStar)))))
          seen' pre' hseen' fun _ _ _ hs => by simp [run_pure, hs]
    | eval server x blind st' =>
      cases rem with
      | zero => simp [runState_pure, StateT.run_pure]
      | succ rem' =>
        simp only [hashIn, runState_bind, runState_query, StateT.run_bind]
        dsimp only [logH, StateT.run, plantOutSlice]
        rw [pure_bind]
        exact run_hitOutSliceLoop_eq_runState params I g sk r a H₀ f B rem' (x :: evalLog)
          (some (st', .inl _)) seen' (pre' ++ [((a, .hashIn x), H₀ (a, .hashIn x))])
          (seen_append_ne a hseen' fun _ h => by simp at h)

omit [AddCommGroup G] in
private theorem cylinderAcc_sample_out_eq_reply [Fintype X] [DecidableEq X] [Fintype G]
    [Nonempty G] [DecidableEq G] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (J : Finset (X × G)) (z : X × G → OPRFOReply G Out)
    (post : Out → ProbOracleComp (fun _ : X × G => OPRFOReply G Out) Bool) :
    cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
        (ProbOracleComp.sample ($ᵗ Out) >>= post) =
      cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
        (ProbOracleComp.sample ($ᵗ (OPRFOReply G Out)) >>= fun rep => post rep.output) := by
  have hcard : (Fintype.card (OPRFOReply G Out) : ℝ) =
      (Fintype.card G : ℝ) * (Fintype.card Out : ℝ) := by
    rw [Fintype.card_congr (OPRFOReply.equivProd G Out), Fintype.card_prod, Nat.cast_mul]
  have hGne : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
  rw [cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq,
    Fintype.sum_equiv (OPRFOReply.equivProd G Out)
      (fun r : OPRFOReply G Out =>
        cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z (post r.output))
      (fun p : G × Out => cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z (post p.2))
      (fun _ => rfl),
    Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv,
    mul_comm (Fintype.card G : ℝ)⁻¹, mul_assoc, ← mul_assoc (Fintype.card G : ℝ)⁻¹,
    inv_mul_cancel₀ hGne, one_mul]

omit [AddCommGroup G] in
private theorem abs_cylinderAcc_challenge_step_le [Fintype X] [DecidableEq X]
    [Fintype G] [Nonempty G] [DecidableEq G] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (pStar : X × G) (post : Out → ProbOracleComp (fun _ : X × G => OPRFOReply G Out) Bool)
    (J : Finset (X × G)) (z : X × G → OPRFOReply G Out) (seen : List (X × G))
    (hpMem : pStar ∈ J → pStar ∈ seen) :
    |cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
        ((ProbOracleComp.query pStar >>= fun rep => pure rep.output) >>= post) -
      cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
        (ProbOracleComp.sample ($ᵗ Out) >>= post)| ≤
      cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
        (ProbOracleComp.sample ($ᵗ Out) >>= fun yStar =>
          bindTrack (post yStar) seen fun _ s => pure (decide (pStar ∈ s))) := by
  have hbind : (ProbOracleComp.query pStar >>= fun rep : OPRFOReply G Out => pure rep.output) >>=
      post = ProbOracleComp.query pStar >>= fun rep => post rep.output := by
    simp
  rw [hbind, cylinderAcc_sample_out_eq_reply J z post,
    cylinderAcc_sample_out_eq_reply J z (fun yStar =>
      bindTrack (post yStar) seen fun _ s => pure (decide (pStar ∈ s)))]
  by_cases hp : pStar ∈ J
  · have hrhs : cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
        (ProbOracleComp.sample ($ᵗ (OPRFOReply G Out)) >>= fun rep =>
          bindTrack (post rep.output) seen fun _ s => pure (decide (pStar ∈ s))) =
        Pr[uniformOracle (X × G) (OPRFOReply G Out), {H | ∀ x ∈ J, H x = z x}] := by
      simp only [cylinderAcc_sample_unif_eq, cylinderAcc_bindTrack_mem _ pStar _ _ _ (hpMem hp),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by
          exact_mod_cast Fintype.card_ne_zero (α := OPRFOReply G Out) :
            (Fintype.card (OPRFOReply G Out) : ℝ) ≠ 0)]
    rw [hrhs]
    have h1 := cylinderAcc_le_cylinder (uniformOracle (X × G) (OPRFOReply G Out)) J z
      (ProbOracleComp.query pStar >>= fun rep => post rep.output)
    have h2 := cylinderAcc_le_cylinder (uniformOracle (X × G) (OPRFOReply G Out)) J z
      (ProbOracleComp.sample ($ᵗ (OPRFOReply G Out)) >>= fun rep => post rep.output)
    have hnn1 := cylinderAcc_nonneg (uniformOracle (X × G) (OPRFOReply G Out)) J z
      (ProbOracleComp.query pStar >>= fun rep => post rep.output)
    have hnn2 := cylinderAcc_nonneg (uniformOracle (X × G) (OPRFOReply G Out)) J z
      (ProbOracleComp.sample ($ᵗ (OPRFOReply G Out)) >>= fun rep => post rep.output)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · change |cylinderAcc _ J z (OracleComp.query (Sum.inr pStar) >>= _) - _| ≤ _
    rw [cylinderAcc_split_coord _ z hp, cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rep _ =>
      abs_cylinderAcc_insert_sub_le_bindTrack pStar rep (post rep.output) J hp z seen)

/-- Cylinder-acceptance coupling bound between real and ideal adaptive loops on an unfixed salt. -/
public theorem abs_cylinderAcc_oprfLoop_sub_le [Fintype X] [DecidableEq X]
    [Fintype G] [DecidableEq G] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    [DecidableEq Salt]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
      (J : Finset (X × G)) (z : X × G → OPRFOReply G Out) (seen : List (X × G)),
      (∀ p ∈ J, p ∈ seen) →
      |cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
          (ProbOracleComp.simulate (outSliceHandler a H₀)
            (Prod.fst <$> saltedThreshOPRFTrackLoop params I g true sk r a B rem evalLog st)) -
        cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
          (ProbOracleComp.simulate (outSliceHandler a H₀)
            (Prod.fst <$> saltedThreshOPRFTrackLoop params I g false sk r a B rem evalLog st))| ≤
        cylinderAcc (uniformOracle (X × G) (OPRFOReply G Out)) J z
          (hitOutSliceLoop params I g sk r a H₀ B rem evalLog seen st)
  | rem, evalLog, st, J, z, seen, hinv => by
    rw [simulate_saltedThreshOPRFTrackLoop_eq, simulate_saltedThreshOPRFTrackLoop_eq,
      hitOutSliceLoop]
    refine abs_cylinderAcc_bind_sub_le _ _ _ _ J z seen fun resp J' z' seen' hsub hJ' => ?_
    have hinv' : ∀ p ∈ J', p ∈ seen' := fun p hp =>
      (hJ' p hp).elim (fun hpJ => hsub p (hinv p hpJ)) id
    cases resp with
    | guess b => simp
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · simp [hm]
      · simp only [hm, ↓reduceIte, Bool.false_eq_true]
        exact abs_cylinderAcc_challenge_step_le (xStar, sk • hashIn H₀ a xStar) _ J' z' seen'
          (hinv' _)
    | eval server x blind st' =>
      cases rem with
      | zero => simp
      | succ rem' =>
        exact abs_cylinderAcc_oprfLoop_sub_le params I g sk r a H₀ B rem' (x :: evalLog) _ J' z'
          seen' hinv'

private theorem sum_toReal_bind_map_eq {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF α) (ν : PMF β) (g : α → β → γ) (φ : γ → ℝ) :
    ∑ c, ((μ.bind fun a => ν.map fun b => g a b) c).toReal * φ c =
      ∑ a, (μ a).toReal * ∑ b, (ν b).toReal * φ (g a b) := by
  classical
  have hcoord (c : γ) : ((μ.bind fun a => ν.map fun b => g a b) c).toReal =
      ∑ a, (μ a).toReal * ∑ b, (ν b).toReal * (if c = g a b then (1 : ℝ) else 0) := by
    rw [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun a _ => congrArg ((μ a).toReal * ·) ?_
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  simp_rw [hcoord, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  refine congrArg ((μ a).toReal * ·) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by simp [Finset.sum_ite_eq']

omit [AddCommGroup G] in
/-- Resampling an unfixed salt-`a` `.hashOut` slice of `O.toPMF` via `plantOutSlice` preserves
expectations. -/
public theorem sum_toReal_plantOutSlice_eq [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    [Fintype Out] [Nonempty Out] {P : ℕ}
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (a : Salt) (hfree : ∀ p : X × G, (a, OPRFORequest.hashOut p.1 p.2) ∉ O.fixed)
    (φ : (SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) → ℝ) :
    ∑ H, (O.toPMF H).toReal * φ H =
      ∑ H₀, (O.toPMF H₀).toReal *
        ∑ f : X × G → OPRFOReply G Out,
          (uniformOracle (X × G) (OPRFOReply G Out) f).toReal * φ (plantOutSlice a H₀ f) := by
  classical
  have hinj : Function.Injective fun p : X × G => (a, OPRFORequest.hashOut p.1 p.2) := by
    intro ⟨x₁, N₁⟩ ⟨x₂, N₂⟩ h
    simp only [Prod.mk.injEq, OPRFORequest.hashOut.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  have hpmf : (O.toPMF.bind fun H₀ =>
      (uniformOracle (X × G) (OPRFOReply G Out)).map fun f => plantOutSlice a H₀ f) = O.toPMF := by
    simp_rw [← extend_eq_plantOutSlice]
    simpa only [PMF.map, Function.comp_def, PMF.bind_pure] using
      O.toPMF_bind_bind_extend hinj hfree PMF.pure
  conv_lhs => rw [← hpmf]
  exact sum_toReal_bind_map_eq O.toPMF (uniformOracle (X × G) (OPRFOReply G Out))
    (plantOutSlice a) φ

omit [AddCommGroup G] in
/-- If a salt-`a` `.hashOut` query `(xStar, target)` appears in `log` and
`(extractOutLog a log).length <= N`, some index `idxOut : Fin N` witnesses
`(extractOutLog a log)[idxOut.val]? = some (xStar, target)`. -/
public theorem exists_extractOutLog_getElem?_of_any [DecidableEq Salt] [DecidableEq X]
    [DecidableEq G] (a : Salt)
    (log : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out))
    (xStar : X) (target : G) {N : ℕ} (hlen : (extractOutLog a log).length ≤ N)
    (hhit : (log.any fun entry =>
      decide (entry.1 = (a, OPRFORequest.hashOut xStar target))) = true) :
    ∃ idxOut : Fin N, (extractOutLog a log)[idxOut.val]? = some (xStar, target) := by
  obtain ⟨k, hk, hget⟩ :=
    List.mem_iff_getElem.mp ((mem_extractOutLog_iff a log xStar target).mpr hhit)
  exact ⟨⟨k, lt_of_lt_of_le hk hlen⟩, by simp [List.getElem?_eq_getElem hk, hget]⟩

end OutSlice

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
