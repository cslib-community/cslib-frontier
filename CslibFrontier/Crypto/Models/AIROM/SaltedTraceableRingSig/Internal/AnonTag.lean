/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonSim
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Internal Tag-Oracle-Parameterized Anonymity Loop for Salted TRS

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
lifting simulated signing into `ProbOracleComp (fun _ : Tag => ZMod q)` via `simulateState`,
proving the combined HVZK hop `adv_anonReal_anonTag_le` and support monotonicity
`anonTagRoute_support_mono`. Side-independence, unchallenged-branch agreement, and the
challenge-index bound live in `Internal.AnonTagProps`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

section AnonTag

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Stateful handler routing `SaltedTRSDomain` into an outer `Tag -> ZMod q` oracle while lazily
maintaining the `H_3` challenge cache `c3` and distinct `Tag` insertion log `tlog`. -/
@[expose] public noncomputable def anonTagRoute (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    SaltedTRSDomain Salt Issue M G n →
      StateT (List (SaltedTRSChalQuery Issue M G n × ZMod q) × List (SaltedTRSTag Issue G n))
        (ProbOracleComp (fun _ : SaltedTRSTag Issue G n => ZMod q)) (SaltedTRSOut G q)
  | (a', .inl (.inl tag)) => fun (c3, tlog) =>
    if a' = a then do
      let r ← ProbOracleComp.query tag
      pure ((r • g, h1s tag), (c3, insertTag tag tlog))
    else pure (H₀ (a', .inl (.inl tag)), (c3, tlog))
  | (a', .inr ch) => fun (c3, tlog) =>
    if a' = a then
      match c3.lookup ch with
      | some c => pure ((f₁ ch, c), (c3, tlog))
      | none => do
        let c ← ProbOracleComp.sample ($ᵗ ZMod q)
        pure ((f₁ ch, c), ((ch, c) :: c3, tlog))
    else pure (H₀ (a', .inr ch), (c3, tlog))
  | d => fun st => pure (H₀ d, st)

/-- Draw a simulated signature inside `ProbOracleComp (fun _ : Tag => ZMod q)`. -/
@[expose] public noncomputable def anonTagSimSig (g : G) (tag : SaltedTRSTag Issue G n) (m : M)
    (h a0 a1 : G) (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q)) :
    ProbOracleComp (fun _ : SaltedTRSTag Issue G n => ZMod q)
      (SaltedTRSSig G q n × List (SaltedTRSChalQuery Issue M G n × ZMod q)) := do
  let sim ← ProbOracleComp.sample ($ᵗ SaltedTRSSimCoins q n)
  let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
  let ch : SaltedTRSChalQuery Issue M G n :=
    ⟨tag, m, a1, trsCommitG g tag sig, trsCommitH h a0 sig⟩
  pure (sig, (ch, ∑ i : Fin n, sim.chal i) :: c3)

/-- Post-challenge loop over the `Tag -> ZMod q` oracle, returning `(bit, some (j, idx))`. -/
@[expose] public noncomputable def anonTagPostLoop (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n)
    (chal : Issue) (jChal : Fin n) (idxChal : ℕ) :
    ℕ → Option (State × SaltedTRSSig G q n) →
      List (SaltedTRSChalQuery Issue M G n × ZMod q) → List (SaltedTRSTag Issue G n) →
      ProbOracleComp (fun _ : SaltedTRSTag Issue G n => ZMod q) (Bool × Option (Fin n × ℕ))
  | r, st, c3, tlog => do
    let (act, (c3₁, tlog₁)) ← (ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁)
      (B ⟨a, ring, st⟩)).run (c3, tlog)
    match act with
    | .guess bit => pure (bit, some (jChal, idxChal))
    | .challenge _ _ _ _ _ => pure (false, some (jChal, idxChal))
    | .sign issue j m st' =>
      match r with
      | 0 => pure (false, some (jChal, idxChal))
      | r' + 1 =>
        if issue = chal then pure (false, some (jChal, idxChal))
        else do
          let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
          let rTag ← ProbOracleComp.query tag
          let a0 := trsMsgBase H₀ a tag m
          let a1 := (trsPoint q j)⁻¹ • (rTag • ring j - a0)
          let (sig, c3₂) ← anonTagSimSig g tag m (rTag • g) a0 a1 c3₁
          anonTagPostLoop g a ring H₀ h1s f₁ B chal jChal idxChal r' (some (st', sig)) c3₂
            (insertTag tag tlog₁)

/-- Unfolding lemma for `anonTagPostLoop`. -/
public theorem anonTagPostLoop_eq (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue) (jChal : Fin n)
    (idxChal r : ℕ) (st : Option (State × SaltedTRSSig G q n))
    (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q)) (tlog : List (SaltedTRSTag Issue G n)) :
    anonTagPostLoop g a ring H₀ h1s f₁ B chal jChal idxChal r st c3 tlog = (do
      let (act, (c3₁, tlog₁)) ← (ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁)
        (B ⟨a, ring, st⟩)).run (c3, tlog)
      match act with
      | .guess bit => pure (bit, some (jChal, idxChal))
      | .challenge _ _ _ _ _ => pure (false, some (jChal, idxChal))
      | .sign issue j m st' => match r with
        | 0 => pure (false, some (jChal, idxChal))
        | r' + 1 => if issue = chal then pure (false, some (jChal, idxChal)) else do
            let rTag ← ProbOracleComp.query (⟨issue, ring⟩ : SaltedTRSTag Issue G n)
            let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
            let (sig, c3₂) ← anonTagSimSig g ⟨issue, ring⟩ m (rTag • g) a0
              ((trsPoint q j)⁻¹ • (rTag • ring j - a0)) c3₁
            anonTagPostLoop g a ring H₀ h1s f₁ B chal jChal idxChal r' (some (st', sig)) c3₂
              (insertTag ⟨issue, ring⟩ tlog₁)) := by
  rw [anonTagPostLoop]

/-- Challenge slope computation: real when `mode = true`, uniform `u * g` when `mode = false`. -/
@[expose] public noncomputable def anonTagChalSlope (mode : Bool) (g : G) (j : Fin n)
    (rTag : ZMod q) (pk a0 : G) : ProbOracleComp (fun _ : SaltedTRSTag Issue G n => ZMod q) G :=
  if mode then pure ((trsPoint q j)⁻¹ • (rTag • pk - a0))
  else (fun u : ZMod q => u • g) <$> ProbOracleComp.sample ($ᵗ ZMod q)

/-- Pre-challenge loop over the `Tag -> ZMod q` oracle. When `mode = true`, the challenge uses the
real slope `(alpha j)^(-1) * (rTag * ring j - a0)`; when `mode = false`, it uses a uniform slope
`u * g` independent of `j0, j1, side`. -/
@[expose] public noncomputable def anonTagPreLoop (mode side : Bool) (g : G) (a : Salt)
    (ring : Fin n → G) (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    ℕ → List Issue → Option (State × SaltedTRSSig G q n) →
      List (SaltedTRSChalQuery Issue M G n × ZMod q) → List (SaltedTRSTag Issue G n) →
      ProbOracleComp (fun _ : SaltedTRSTag Issue G n => ZMod q) (Bool × Option (Fin n × ℕ))
  | r, seen, st, c3, tlog => do
    let (act, (c3₁, tlog₁)) ← (ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁)
      (B ⟨a, ring, st⟩)).run (c3, tlog)
    match act with
    | .guess bit => pure (bit, none)
    | .challenge issue j₀ j₁ m st' =>
      if issue ∈ seen then pure (false, none)
      else do
        let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
        let rTag ← ProbOracleComp.query tag
        let tlog₂ := insertTag tag tlog₁
        let j := cond side j₁ j₀
        let a0 := trsMsgBase H₀ a tag m
        let a1 ← anonTagChalSlope mode g j rTag (ring j) a0
        let (sig, c3₂) ← anonTagSimSig g tag m (rTag • g) a0 a1 c3₁
        anonTagPostLoop g a ring H₀ h1s f₁ B issue j (tagIdx tag tlog₂) r (some (st', sig))
          c3₂ tlog₂
    | .sign issue j m st' =>
      match r with
      | 0 => pure (false, none)
      | r' + 1 => do
        let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
        let rTag ← ProbOracleComp.query tag
        let a0 := trsMsgBase H₀ a tag m
        let a1 := (trsPoint q j)⁻¹ • (rTag • ring j - a0)
        let (sig, c3₂) ← anonTagSimSig g tag m (rTag • g) a0 a1 c3₁
        anonTagPreLoop mode side g a ring H₀ h1s f₁ B r' (issue :: seen) (some (st', sig))
          c3₂ (insertTag tag tlog₁)

/-- Unfolding lemma for `anonTagPreLoop`. -/
public theorem anonTagPreLoop_eq (mode side : Bool) (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (r : ℕ) (seen : List Issue)
    (st : Option (State × SaltedTRSSig G q n))
    (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q)) (tlog : List (SaltedTRSTag Issue G n)) :
    anonTagPreLoop mode side g a ring H₀ h1s f₁ B r seen st c3 tlog = (do
      let (act, (c3₁, tlog₁)) ← (ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁)
        (B ⟨a, ring, st⟩)).run (c3, tlog)
      match act with
      | .guess bit => pure (bit, none)
      | .challenge issue j₀ j₁ m st' => if issue ∈ seen then pure (false, none) else do
          let rTag ← ProbOracleComp.query (⟨issue, ring⟩ : SaltedTRSTag Issue G n)
          let j := cond side j₁ j₀
          let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
          let a1 ← anonTagChalSlope mode g j rTag (ring j) a0
          let (sig, c3₂) ← anonTagSimSig g ⟨issue, ring⟩ m (rTag • g) a0 a1 c3₁
          anonTagPostLoop g a ring H₀ h1s f₁ B issue j
            (tagIdx ⟨issue, ring⟩ (insertTag ⟨issue, ring⟩ tlog₁)) r (some (st', sig)) c3₂
            (insertTag ⟨issue, ring⟩ tlog₁)
      | .sign issue j m st' => match r with
        | 0 => pure (false, none)
        | r' + 1 => do
          let rTag ← ProbOracleComp.query (⟨issue, ring⟩ : SaltedTRSTag Issue G n)
          let a0 := trsMsgBase H₀ a ⟨issue, ring⟩ m
          let (sig, c3₂) ← anonTagSimSig g ⟨issue, ring⟩ m (rTag • g) a0
            ((trsPoint q j)⁻¹ • (rTag • ring j - a0)) c3₁
          anonTagPreLoop mode side g a ring H₀ h1s f₁ B r' (issue :: seen) (some (st', sig))
            c3₂ (insertTag ⟨issue, ring⟩ tlog₁)) := by
  rw [anonTagPreLoop]

/-! ### Monotonicity, Length Bound, and Equivalence to `trsSimSignHandler` -/

private theorem eval_anonTagRoute_step {α : Type} (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G) (prog : SaltedTRSComp Salt Issue M G q n α) :
    ∀ c3 tlog (log : List Unit),
      let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
      (ProbComp.eval (((ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁) prog).run
          (c3, tlog)).run fun t => pure (h1 t))).map (fun | (x, (c', _)) => (x, c')) =
        (ProbOracleComp.runWith (trsSimSignHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a)
            slopeOf fun _ => ())
          (ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) prog) (c3, log)).map
          (fun | (x, (c', _)) => (x, c')) := by
  induction prog using OracleComp.induction with
  | pure x => intro _ _ _; simp [ProbOracleComp.runWith_pure, ProbComp.eval_pure]
  | query_bind r cont ih =>
    intro c3 tlog log
    cases r with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
        ProbOracleComp.sample (ProbComp.unifFin m) >>= cont from rfl]
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, run_bind, run_sample,
        ProbComp.eval_bind, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact congrArg _ (funext fun i => ih i c3 tlog log)
    | inr d =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr d)) cont =
        ProbOracleComp.query d >>= cont from rfl]
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind, run_bind, ProbComp.eval_bind, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.runWith_bind, PMF.map_bind]
      rcases d with ⟨a', (tag | km) | ch⟩
      · by_cases ha : a' = a
        · simp only [anonTagRoute, StateT.run, routeToTwoChan, plantTag, ha, ↓reduceIte, run_bind,
            run_query, pure_bind, run_pure, ProbComp.eval_pure, ProbOracleComp.runWith_pure,
            pmf_norm]
          exact ih _ c3 _ log
        · simp only [anonTagRoute, StateT.run, routeToTwoChan, plantTag, ha, ↓reduceIte, run_pure,
            ProbComp.eval_pure, ProbOracleComp.runWith_pure, pmf_norm]
          exact ih _ c3 tlog log
      · simp only [anonTagRoute, StateT.run, routeToTwoChan, plantTag, run_pure, ProbComp.eval_pure,
          ProbOracleComp.runWith_pure, pmf_norm]
        exact ih _ c3 tlog log
      · by_cases ha : a' = a
        · cases hl : c3.lookup ch with
          | some c =>
            simp only [anonTagRoute, StateT.run, routeToTwoChan, ha, ↓reduceIte, hl, run_pure,
              ProbComp.eval_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
              trsSimSignHandler, memoize_of_some _ _ _ _ hl, Prod.map, id_eq, pmf_norm]
            exact ih _ c3 tlog log
          | none =>
            simp only [anonTagRoute, StateT.run, routeToTwoChan, ha, ↓reduceIte, hl, run_bind,
              run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, trsSimSignHandler,
              memoize_of_none _ _ _ hl, Prod.map, id_eq, pmf_norm]
            exact congrArg _ (funext fun c => ih _ ((ch, c) :: c3) tlog log)
        · simp only [anonTagRoute, StateT.run, routeToTwoChan, plantTag, ha, ↓reduceIte, run_pure,
            ProbComp.eval_pure, ProbOracleComp.runWith_pure, pmf_norm]
          exact ih _ c3 tlog log

private theorem eval_anonTagRoute_bind {α β : Type} (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G) (prog : SaltedTRSComp Salt Issue M G q n α)
    (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q)) (tlog : List (SaltedTRSTag Issue G n))
    (log : List Unit) (f : α × List (SaltedTRSChalQuery Issue M G n × ZMod q) → PMF β) :
    let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
    (ProbComp.eval (((ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁) prog).run
        (c3, tlog)).run fun t => pure (h1 t))).bind (fun | (x, (c', _)) => f (x, c')) =
      (ProbOracleComp.runWith (trsSimSignHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a)
          slopeOf fun _ => ())
        (ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) prog) (c3, log)).bind
        (fun | (x, (c', _)) => f (x, c')) := by
  have h := congrArg (·.bind f) (eval_anonTagRoute_step g a H₀ h1 h1s f₁ slopeOf prog c3 tlog log)
  simpa only [PMF.bind_map, Function.comp_def] using h

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem eval_anonTagSimSig (g : G) (tag : SaltedTRSTag Issue G n) (m : M) (h a0 a1 : G)
    (c3 : List (SaltedTRSChalQuery Issue M G n × ZMod q)) (h1 : SaltedTRSTag Issue G n → ZMod q) :
    ProbComp.eval ((anonTagSimSig g tag m h a0 a1 c3).run fun t => pure (h1 t)) =
      simSigPMF g tag m h a0 a1 c3 := by
  simp only [anonTagSimSig, simSigPMF, run_bind, run_sample, run_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  exact PMF.bind_pure_comp _ _

/-- The Boolean output of `anonTagPostLoop` matches the simulated two-channel post-challenge loop
and is therefore independent of `tlog`, `log`, `jChal`, and `idxChal`. -/
public theorem simSign_post_indep_log (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue) (jChal : Fin n)
    (idxChal : ℕ) :
    ∀ r st c3 tlog (log : List Unit),
      let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
      (ProbComp.eval ((anonTagPostLoop g a ring H₀ h1s f₁ B chal jChal idxChal r st c3 tlog).run
          fun t => pure (h1 t))).map Prod.fst =
        (ProbOracleComp.runWith (trsSimSignHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a)
            (trsSimSlope h1 (trsMsgBase Hbase a)) fun _ => ())
          (anonTwoChanPostLoop a ring Hbase f₁ B chal r st) (c3, log)).map Prod.fst
  | r, st, c3, tlog, log => by
    let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
    let slope := trsSimSlope h1 (trsMsgBase Hbase a)
    let cont : SaltedTRSAnonAction Issue M State n ×
        List (SaltedTRSChalQuery Issue M G n × ZMod q) → PMF Bool := fun (act, c3₁) =>
      match act, r with
      | .guess bit, _ => PMF.pure bit
      | .sign issue j m st', r' + 1 =>
        if issue = chal then PMF.pure false
        else (simSigPMF g ⟨issue, ring⟩ m (h1 ⟨issue, ring⟩ • g) (trsMsgBase H₀ a ⟨issue, ring⟩ m)
          ((trsPoint q j)⁻¹ • (h1 ⟨issue, ring⟩ • ring j - trsMsgBase H₀ a ⟨issue, ring⟩ m))
          c3₁).bind fun (sig, c3₂) =>
          (ProbComp.eval ((anonTagPostLoop g a ring H₀ h1s f₁ B chal jChal idxChal r'
            (some (st', sig)) c3₂ []).run fun t => pure (h1 t))).map Prod.fst
      | _, _ => PMF.pure false
    dsimp only
    rw [anonTagPostLoop, anonTwoChanPostLoop_eq]
    simp only [run_bind, ProbComp.eval_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
    refine Eq.trans ?_
      ((eval_anonTagRoute_bind g a H₀ h1 h1s f₁ slope (B ⟨a, ring, st⟩) c3 tlog log cont).trans ?_)
    · refine congrArg (PMF.bind _) (funext fun | (act, (c3₁, _)) => ?_)
      cases act <;> cases r <;> first | (simp [cont]; done) | (dsimp only [cont]; split_ifs)
      · simp
      · simp only [run_bind, run_query, pure_bind, ProbComp.eval_bind, eval_anonTagSimSig,
          PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ =>
          (simSign_post_indep_log g a ring H₀ h1 h1s f₁ B chal jChal idxChal _ _ _ _ []).trans
            (simSign_post_indep_log g a ring H₀ h1 h1s f₁ B chal jChal idxChal _ _ _ [] []).symm)
    · refine congrArg (PMF.bind _) (funext fun | (act, (c3₁, _)) => ?_)
      cases act <;> cases r <;> first | (simp [cont]; done) | (dsimp only [cont]; split_ifs)
      · simp
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, trsSimSignHandler,
          trsTagBase, trsMsgBase, plantTag, trsSimSlope, ↓reduceIte, simSigPMF, pmf_norm]
        exact congrArg (PMF.bind _) (funext fun _ =>
          simSign_post_indep_log g a ring H₀ h1 h1s f₁ B chal jChal idxChal _ _ _ [] _)

private theorem eval_anonTagPre_eq_sim (side : Bool) (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    ∀ r seen st c3 tlog (log : List Unit),
      let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
      (ProbComp.eval ((anonTagPreLoop true side g a ring H₀ h1s f₁ B r seen st c3 tlog).run
          fun t => pure (h1 t))).map Prod.fst =
        (ProbOracleComp.runWith (trsSimSignHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a)
            (trsSimSlope h1 (trsMsgBase Hbase a)) fun _ => ())
          (anonTwoChanPreLoop side a ring Hbase f₁ B r seen st) (c3, log)).map Prod.fst
  | r, seen, st, c3, tlog, log => by
    let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
    let mkSig (i : Issue) (j : Fin n) (m : M) c3₁ := simSigPMF (q := q) g ⟨i, ring⟩ m
      (h1 ⟨i, ring⟩ • g) (trsMsgBase H₀ a ⟨i, ring⟩ m)
      ((trsPoint q j)⁻¹ • (h1 ⟨i, ring⟩ • ring j - trsMsgBase H₀ a ⟨i, ring⟩ m)) c3₁
    let cont : SaltedTRSAnonAction Issue M State n × _ → PMF Bool := fun (act, c3₁) =>
      match act with
      | .guess bit => PMF.pure bit
      | .challenge i j₀ j₁ m st' => if i ∈ seen then PMF.pure false else
        (mkSig i (cond side j₁ j₀) m c3₁).bind fun (sig, c3₂) =>
          (ProbComp.eval ((anonTagPostLoop g a ring H₀ h1s f₁ B i (cond side j₁ j₀) 0 r
            (some (st', sig)) c3₂ []).run fun t => pure (h1 t))).map Prod.fst
      | .sign i j m st' => match r with
        | 0 => PMF.pure false
        | r' + 1 => (mkSig i j m c3₁).bind fun (sig, c3₂) =>
          (ProbComp.eval ((anonTagPreLoop true side g a ring H₀ h1s f₁ B r' (i :: seen)
            (some (st', sig)) c3₂ []).run fun t => pure (h1 t))).map Prod.fst
    dsimp only
    rw [anonTagPreLoop, anonTwoChanPreLoop_eq]
    simp only [run_bind, ProbComp.eval_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
    refine Eq.trans ?_ ((eval_anonTagRoute_bind g a H₀ h1 h1s f₁
      (trsSimSlope h1 (trsMsgBase Hbase a)) (B ⟨a, ring, st⟩) c3 tlog log cont).trans ?_)
    · exact congrArg (PMF.bind _) (funext fun
        | (.guess _, _) => by simp [cont]
        | (.challenge i _ _ _ _, _) => by
          by_cases hs : i ∈ seen
          · simp [cont, hs]
          · simp only [cont, mkSig, hs, anonTagChalSlope, ↓reduceIte, trsMsgBase, run_bind,
              run_query, pure_bind, ProbComp.eval_bind, eval_anonTagSimSig, PMF.map_bind]
            exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ =>
              (simSign_post_indep_log g a ring H₀ h1 h1s f₁ B _ _ _ r _ _ _ []).trans
                (simSign_post_indep_log g a ring H₀ h1 h1s f₁ B _ _ 0 r _ _ [] []).symm)
        | (.sign _ _ _ _, _) => by cases r with
          | zero => simp [cont]
          | succ r' =>
            simp only [cont, mkSig, trsMsgBase, run_bind, run_query, pure_bind, ProbComp.eval_bind,
              eval_anonTagSimSig, PMF.map_bind]
            exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ =>
              (eval_anonTagPre_eq_sim side g a ring H₀ h1 h1s f₁ B r' _ _ _ _ []).trans
                (eval_anonTagPre_eq_sim side g a ring H₀ h1 h1s f₁ B r' _ _ _ [] []).symm))
    · exact congrArg (PMF.bind _) (funext fun
        | (.guess _, _) => by simp [cont]
        | (.challenge i _ _ _ _, _) => by
          by_cases hs : i ∈ seen
          · simp [cont, hs]
          · simp only [cont, mkSig, hs, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              trsSimSignHandler, trsTagBase, trsMsgBase, plantTag, trsSimSlope, ↓reduceIte,
              simSigPMF, pmf_norm]
            exact congrArg (PMF.bind _) (funext fun _ =>
              simSign_post_indep_log g a ring H₀ h1 h1s f₁ B _ _ 0 r _ _ [] _)
        | (.sign _ _ _ _, _) => by cases r with
          | zero => simp [cont]
          | succ r' =>
            simp only [cont, mkSig, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              trsSimSignHandler, trsTagBase, trsMsgBase, plantTag, trsSimSlope, ↓reduceIte,
              simSigPMF, pmf_norm]
            exact congrArg (PMF.bind _) (funext fun _ =>
              eval_anonTagPre_eq_sim side g a ring H₀ h1 h1s f₁ B r' _ _ _ [] _))

/-- Combined HVZK hop: for fixed `(H0, h1, h1s, f1, sk)`, averaging `saltedTrsAnonPreLoop` over
uniform `f2` differs from `(anonTagPreLoop true side).map Prod.fst` by at most
`(qSign + 1) * (qSign + 1 + (qSign + 2) * T) / q`. -/
public theorem adv_anonReal_anonTag_le [Fintype Issue] [Fintype M] [Fintype G]
    (hnq : n < q) {g : G} (hg : Function.Bijective fun w : ZMod q => w • g) {T : ℕ}
    (side : Bool) (a : Salt) (sk : Fin n → ZMod q)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (qSign : ℕ) :
    let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
    (Game.advantage
      ((uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
        ProbComp.eval ((saltedTrsAnonPreLoop g side a sk B qSign [] none).run
          fun d => pure (plantChal a Hbase f₁ f₂ d)))
      ((ProbComp.eval ((anonTagPreLoop true side g a (fun j => sk j • g) H₀ h1s f₁ B qSign [] none
        [] []).run fun t => pure (h1 t))).map Prod.fst) : ℝ) ≤
      (((qSign + 1) * (qSign + 1 + (qSign + 2) * T) : ℕ) : ℝ) / (q : ℝ) := by
  intro Hbase
  let prog := ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
    (saltedTrsAnonPreLoop g side a sk B qSign [] none)
  simp_rw [show ∀ f₂, ProbComp.eval ((saltedTrsAnonPreLoop g side a sk B qSign [] none).run
      fun d => pure (plantChal a Hbase f₁ f₂ d)) =
      ProbComp.eval (prog.run fun ch => pure (f₂ ch)) from
    fun f₂ => congrArg ProbComp.eval (run_simulate_routeChalSnd a Hbase f₁ f₂ _).symm]
  rw [bind_uniform_eq_memoize prog]
  have hpk := trsSkOf_spec (Issue := Issue) (M := M) (n := n) hg
  rw [runWith_anonTwoChanPre_eq g side a sk Hbase f₁ (trsSkOf hg)
      (fun req h => hg.injective ((hpk req).symm.trans (congrFun h req.signer))) B qSign [] none []
      [],
    eval_anonTagPre_eq_sim side g a (fun j => sk j • g) H₀ h1 h1s f₁ B qSign [] none [] [] []]
  have hadv := Game.coe_advantage_map_le_of_closeTo (closeTo_trsRealLazy_trsSimSign hnq
    (bijective_smul_ne_zero hg) (trsTagBase Hbase a) (trsMsgBase Hbase a) (trsSkOf hg)
    (trsSimSlope h1 (trsMsgBase Hbase a))
    (fun _ => ()) hpk (fun req => trsSimSlope_eq_signSlope a H₀ h1 h1s req (hpk req))
    (isCostBounded_sign_pre side a (fun j => sk j • g) Hbase f₁ B qSign [] none)
    (isCostBounded_chal_pre side a (fun j => sk j • g) Hbase f₁ hB qSign [] none) [] []) Prod.fst
  have hfin : ((((qSign + 1) * (0 + (qSign + 1) + (qSign + 2) * T) : ℕ) : ℝ≥0∞) *
      (q : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero))
  simpa only [List.length_nil, Nat.zero_add, ENNReal.coe_toReal, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv] using ENNReal.toReal_mono hfin hadv

/-! ### Support Monotonicity, Side-Independence, and Index Bound -/

/-- `anonTagRoute` is monotone on `tlog`, preserves `tagIdx`, and adds at most `T` entries for a
`T`-query program under any stateful outer oracle. -/
public theorem anonTagRoute_support_mono {α β : Type} (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (oracle : SaltedTRSTag Issue G n → StateT β PMF (ZMod q))
    {T : ℕ} {prog : SaltedTRSComp Salt Issue M G q n α} (hT : prog.IsQueryBounded T) :
    ∀ c3 ts s {x c3' ts' s'},
      ((x, (c3', ts')), s') ∈ (ProbOracleComp.runWith oracle
        ((ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁) prog).run (c3, ts)) s).support →
      (∀ t, t ∈ ts → t ∈ ts') ∧ (∀ t, t ∈ ts → tagIdx t ts' = tagIdx t ts) ∧
        ts'.length ≤ ts.length + T := by
  induction hT with
  | pure _ _ =>
    intro _ _ _ _ _ _ _ hm
    simp only [ProbOracleComp.simulateState_pure, StateT.run_pure, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    obtain ⟨⟨_, _, rfl⟩, _⟩ := hm
    exact ⟨fun _ h => h, fun _ _ => rfl, Nat.le_add_right _ _⟩
  | liftBind r cont k _ ih =>
    intro c3 ts s x c3' ts' s' hm
    cases r with
    | inl m =>
      rw [show (OracleComp.query (Sum.inl m) >>= cont : SaltedTRSComp Salt Issue M G q n α) =
        ProbOracleComp.sample (ProbComp.unifFin m) >>= cont from rfl] at hm
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbOracleComp.runWith_sample_bind,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨i, -, hi⟩ := hm
      simpa using ih i c3 ts s hi
    | inr d =>
      rw [show (OracleComp.query (Sum.inr d) >>= cont : SaltedTRSComp Salt Issue M G q n α) =
        ProbOracleComp.query d >>= cont from rfl] at hm
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨⟨v, ⟨c3₁, ts₁⟩⟩, s₁⟩, h1, h2⟩ := hm
      have hmid : (∀ t, t ∈ ts → t ∈ ts₁) ∧ (∀ t, t ∈ ts → tagIdx t ts₁ = tagIdx t ts) ∧
          ts₁.length ≤ ts.length + 1 := by
        have hid : ts₁ = ts → (∀ t, t ∈ ts → t ∈ ts₁) ∧ (∀ t, t ∈ ts → tagIdx t ts₁ = tagIdx t ts) ∧
            ts₁.length ≤ ts.length + 1 := fun h => h ▸ ⟨fun _ => id, fun _ _ => rfl, Nat.le_succ _⟩
        have hpure {v' : SaltedTRSOut G q} (h : ((v, (c3₁, ts₁)), s₁) ∈
            (ProbOracleComp.runWith oracle (pure (v', (c3, ts))) s).support) := by
          simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
          obtain ⟨⟨_, _, hts⟩, _⟩ := h
          exact hid hts
        rcases d with ⟨a', (tag | _) | ch⟩
        · by_cases ha : a' = a
          · simp only [anonTagRoute, StateT.run, ha, ↓reduceIte, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
            obtain ⟨_, -, ⟨_, _, rfl⟩, _⟩ := h1
            exact ⟨fun _ => mem_insertTag_of_mem, fun _ => tagIdx_insertTag_of_mem,
              length_insertTag_le _ _⟩
          · exact hpure (by simpa only [anonTagRoute, StateT.run, ha, ↓reduceIte] using h1)
        · exact hpure (by simpa only [anonTagRoute, StateT.run] using h1)
        · by_cases ha : a' = a
          · cases hl : c3.lookup ch with
            | some c =>
              exact hpure (by simpa only [anonTagRoute, StateT.run, ha, ↓reduceIte, hl] using h1)
            | none =>
              simp only [anonTagRoute, StateT.run, ha, ↓reduceIte, hl,
                ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
              obtain ⟨_, -, ⟨_, _, rfl⟩, _⟩ := h1
              exact hid rfl
          · exact hpure (by simpa only [anonTagRoute, StateT.run, ha, ↓reduceIte] using h1)
      obtain ⟨hm1, hm2, hm3⟩ := hmid
      obtain ⟨hs2, ht2, hl2⟩ := ih v c3₁ ts₁ s₁ h2
      exact ⟨fun t ht => hs2 t (hm1 t ht),
        fun t ht => (ht2 t (hm1 t ht)).trans (hm2 t ht), by simp only [Sum.elim_inr]; omega⟩

end AnonTag

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
