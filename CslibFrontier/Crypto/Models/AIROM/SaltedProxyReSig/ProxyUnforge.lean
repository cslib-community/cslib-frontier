/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.DelegatorUnforge
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb

/-!
# Limited-Proxy / Delegatee Unforgeability Experiments

Formalizes adaptive limited-proxy / delegatee unforgeability (`proxyExp`, `proxyGame`) for salted
random-oracle unidirectional proxy re-signatures and establishes the exact pointwise bridge to
salted Full-Domain Hash (`SaltedFDH`):

* A semi-trusted proxy, even colluding with delegator `B` (receiving `(pkA, skB, pkB, a, rk)`),
  adaptively requests delegatee signatures (`signDelegatee m`) and re-signed signatures
  (`reSignQuery m`) for honest delegatee `skA <- SK`, and wins by forging a valid re-signed
  signature under `pkB` attributed to `pkA` on a fresh message `m`.
* Pointwise bridge: for every oracle `H`,
  `Pr[(proxyExp G q B).run H] <= Pr[(saltedFdhExp (prsPerm G) q (proxyToFdhAdv G B)).run H]`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedProxyReSig.ProxyReply`, `.ProxyChallenge`, `.ProxyQuery`,
  `.proxyLoop`, `.proxyExp`, `.proxyGame`, `.ProxySimState`, `.proxyToFdhAdv`,
  `.proxyCoCdhGame`, `.constProxyForger`.

## Main results

* `Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_proxyToFdhAdv`,
  `.isQueryBounded_proxyExp`: query bounds.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.prob_run_proxyExp_le_saltedFdhExp`,
  `.bfrom_proxyExp_le_saltedFdhExp`: exact bridges to `SaltedFDH`.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.succProbability_proxyCoCdhGame_const`: exact `1 / |X|`
  non-vacuity witness for `proxyCoCdhGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedProxyReSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.AIROM.SaltedFDH
open scoped Probability

variable {SK PK Salt M X GT State : Type} [AddCommGroup X] [AddCommGroup GT]

/-! ### Limited-Proxy / Delegatee Unforgeability -/

/-- Reply returned to a proxy adversary after a delegatee-signing or re-signing query. -/
public inductive ProxyReply (PK Salt X : Type) where
  /-- Direct signature produced by honest delegatee `A`. -/
  | direct (sig : DirectSig Salt X)
  /-- Re-signed signature produced by transforming `A`'s signature with `rk_{A->B}`. -/
  | reSigned (rsig : ReSignedSig PK Salt X)
  deriving DecidableEq

/-- Per-round input to a limited-proxy adversary (even colluding with delegator `B`):
honest delegatee `pkA`, corrupt delegator `(skB, pkB)`, public salt `salt`, honest re-signing key
`reKey = reKeyGen G H skB salt pkA`, and optional previous `(state, reply)`. -/
public structure ProxyChallenge (SK PK Salt X State : Type) where
  /-- Public key of the honest delegatee `A`. -/
  pkA : PK
  /-- Secret key of the colluding delegator `B`. -/
  skB : SK
  /-- Public key of the colluding delegator `B`. -/
  pkB : PK
  /-- Public per-key salt. -/
  salt : Salt
  /-- Honest re-signing key `rk_{A->B}`. -/
  reKey : X
  /-- Adversary state and reply from the previous query, if any. -/
  reply : Option (State × ProxyReply PK Salt X)

/-- Adaptive limited-proxy adversary action: request a direct delegatee signature, request a
re-signed signature on `msg`, or submit a forged re-signed signature `(msg, rsig)` under `pkB`. -/
public inductive ProxyQuery (M PK Salt X State : Type) where
  /-- Request honest delegatee `A`'s direct signature on `msg`. -/
  | signDelegatee (msg : M) (nextState : State)
  /-- Request honest delegatee signing followed by proxy re-signing on `msg`. -/
  | reSignQuery (msg : M) (nextState : State)
  /-- Submit a candidate re-signed signature forgery `(msg, rsig)` attributed to `pkA`. -/
  | forgeReSigned (msg : M) (rsig : ReSignedSig PK Salt X)

/-- Adaptive `r`-query limited-proxy unforgeability loop under honest `skA` and colluding
`(skB, rk)`. -/
@[expose] public noncomputable def proxyLoop [DecidableEq PK] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq GT] (G : PrsPairing SK PK X GT) (skA skB : SK) (a : Salt) (rk : X)
    (B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)) :
    ℕ → List M → Option (State × ProxyReply PK Salt X) →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool
  | r, log, st => do
    match ← B ⟨G.pkOf skA, skB, G.pkOf skB, a, rk, st⟩ with
    | .forgeReSigned m rsig =>
      let ys ← ProbOracleComp.query (a, tagSign (rsig.delegatee, m))
      let yd ← ProbOracleComp.query (a, tagDeleg (rsig.delegatee, G.pkOf skB))
      return decide (m ∉ log ∧ rsig.delegatee = G.pkOf skA ∧ rsig.salt = a ∧
        G.pair ys rsig.delegatee + G.pair yd (G.pkOf skB) = G.pairGen rsig.elem)
    | .signDelegatee m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← ProbOracleComp.query (a, tagSign (G.pkOf skA, m))
        proxyLoop G skA skB a rk B r' (m :: log) (some (st', .direct ⟨a, G.sgn skA y⟩))
    | .reSignQuery m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← ProbOracleComp.query (a, tagSign (G.pkOf skA, m))
        let rsig := reSign (G.pkOf skA) rk ⟨a, G.sgn skA y⟩
        proxyLoop G skA skB a rk B r' (m :: log) (some (st', .reSigned rsig))

/-- Adaptive `q`-query limited-proxy unforgeability experiment: samples honest delegatee `skA`,
public salt `a`, and colluding delegator `skB`, computes `rk = reKeyGen G H skB a (pkOf skA)`,
and runs `proxyLoop`. -/
@[expose] public noncomputable def proxyExp [Fintype SK] [Nonempty SK] [Fintype Salt]
    [Nonempty Salt] [DecidableEq PK] [DecidableEq Salt] [DecidableEq M] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (q : ℕ)
    (B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)) :
    ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool := do
  let skA ← ProbOracleComp.sample ($ᵗ SK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skB ← ProbOracleComp.sample ($ᵗ SK)
  let yd ← ProbOracleComp.query (a, tagDeleg (G.pkOf skA, G.pkOf skB))
  proxyLoop G skA skB a (G.sgn skB yd) B q [] none

/-- The `AI-ROM` limited-proxy / delegatee unforgeability game. -/
@[expose] public noncomputable def proxyGame [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq GT] {S : ℕ} (G : PrsPairing SK PK X GT) (q : ℕ)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (ProxyChallenge SK PK Salt X State)
      (ProxyQuery M PK Salt X State)) : Game :=
  airomGame (proxyExp G q) A

/-- Internal state carried by `proxyToFdhAdv` across rounds of `saltedFdhLoop`: colluding
delegator key `skB`, re-signing key `rk`, whether the previous query asked for a re-signed reply,
and the proxy adversary's state. -/
public abbrev ProxySimState (SK X State : Type) : Type :=
  SK × X × Bool × State

/-- Wrapper embedding a limited-proxy adversary into `SaltedFDH` against honest delegatee `skA`:
samples `skB` and computes `rk` on round 0 (1 RO query), answers delegatee and re-signing queries
via `SaltedFDH` signing queries on `tagSign (pkA, m)`, and strips `rk` from the forged re-signed
signature via `rsig.elem - rk`. -/
@[expose] public noncomputable def proxyToFdhAdv [Fintype SK] [Nonempty SK]
    (G : PrsPairing SK PK X GT)
    (B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)) :
    SaltedFdhChallenge SK Salt X (ProxySimState SK X State) →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X)
        (SaltedFdhQuery (ReSigTag PK M) Salt X (ProxySimState SK X State)) :=
  fun c =>
    match c.reply with
    | none => do
      let skB ← ProbOracleComp.sample ($ᵗ SK)
      let yd ← ProbOracleComp.query (c.salt, tagDeleg (G.pkOf c.pk, G.pkOf skB))
      let rk := G.sgn skB yd
      match ← B ⟨G.pkOf c.pk, skB, G.pkOf skB, c.salt, rk, none⟩ with
      | .signDelegatee m st' => return .sign (tagSign (G.pkOf c.pk, m)) (skB, rk, false, st')
      | .reSignQuery m st' => return .sign (tagSign (G.pkOf c.pk, m)) (skB, rk, true, st')
      | .forgeReSigned m rsig =>
        return .forge (tagSign (G.pkOf c.pk, m)) ⟨rsig.salt, rsig.elem - rk⟩
    | some ((skB, rk, isRe, st), sig) => do
      let rep : ProxyReply PK Salt X :=
        if isRe then .reSigned (reSign (G.pkOf c.pk) rk ⟨sig.salt, sig.preimage⟩)
        else .direct ⟨sig.salt, sig.preimage⟩
      match ← B ⟨G.pkOf c.pk, skB, G.pkOf skB, c.salt, rk, some (st, rep)⟩ with
      | .signDelegatee m st' => return .sign (tagSign (G.pkOf c.pk, m)) (skB, rk, false, st')
      | .reSignQuery m st' => return .sign (tagSign (G.pkOf c.pk, m)) (skB, rk, true, st')
      | .forgeReSigned m rsig =>
        return .forge (tagSign (G.pkOf c.pk, m)) ⟨rsig.salt, rsig.elem - rk⟩

/-- `proxyToFdhAdv` lifts a per-round `T`-query adversary to a per-round `(T + 1)`-query `SaltedFDH`
adversary (the extra query computes `rk` on round 0). -/
public theorem isQueryBounded_proxyToFdhAdv [Fintype SK] [Nonempty SK] {T : ℕ}
    (G : PrsPairing SK PK X GT)
    {B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (c : SaltedFdhChallenge SK Salt X (ProxySimState SK X State)) :
    (proxyToFdhAdv G B c).IsQueryBounded (T + 1) := by
  unfold proxyToFdhAdv
  cases c.reply with
  | none =>
    refine OracleComp.IsCostBounded.mono
      (OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ SK)) fun skB =>
        OracleComp.IsCostBounded.bind
          (IsQueryBounded.query (c.salt, tagDeleg (G.pkOf c.pk, G.pkOf skB))) fun _ =>
          OracleComp.IsCostBounded.bind (hB _) (m := 0) fun resp => ?_) (by omega)
    cases resp with
    | signDelegatee _ _ => exact .pure _ 0
    | reSignQuery _ _ => exact .pure _ 0
    | forgeReSigned _ _ => exact .pure _ 0
  | some p =>
    rcases p with ⟨⟨skB, rk, isRe, st⟩, sig⟩
    refine OracleComp.IsCostBounded.mono
      (OracleComp.IsCostBounded.bind (hB _) (m := 0) fun resp => ?_) (by omega)
    cases resp with
    | signDelegatee _ _ => exact .pure _ 0
    | reSignQuery _ _ => exact .pure _ 0
    | forgeReSigned _ _ => exact .pure _ 0

private theorem isQueryBounded_proxyLoop [DecidableEq PK] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq GT] {T : ℕ} (G : PrsPairing SK PK X GT) (skA skB : SK) (a : Salt) (rk : X)
    {B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × ProxyReply PK Salt X)),
      (proxyLoop G skA skB a rk B r log st).IsQueryBounded ((r + 1) * (T + 1) + 1)
  | 0, log, st => by
    unfold proxyLoop
    refine OracleComp.IsCostBounded.mono
      (OracleComp.IsCostBounded.bind (hB _) (m := 2) fun resp => ?_) (by omega)
    cases resp with
    | forgeReSigned m rsig =>
      exact OracleComp.IsCostBounded.bind (IsQueryBounded.query (a, tagSign (rsig.delegatee, m)))
        fun _ => OracleComp.IsCostBounded.bind
          (IsQueryBounded.query (a, tagDeleg (rsig.delegatee, G.pkOf skB))) fun _ => .pure _ 0
    | signDelegatee _ _ => exact .pure false 2
    | reSignQuery _ _ => exact .pure false 2
  | r' + 1, log, st => by
    unfold proxyLoop
    have heq : T + (1 + ((r' + 1) * (T + 1) + 1)) = (r' + 2) * (T + 1) + 1 := by ring
    refine OracleComp.IsCostBounded.mono
      (OracleComp.IsCostBounded.bind (hB _) fun resp => ?_) heq.le
    cases resp with
    | forgeReSigned m rsig =>
      exact OracleComp.IsCostBounded.mono
        (OracleComp.IsCostBounded.bind (IsQueryBounded.query (a, tagSign (rsig.delegatee, m)))
          fun _ => OracleComp.IsCostBounded.bind
            (IsQueryBounded.query (a, tagDeleg (rsig.delegatee, G.pkOf skB))) fun _ => .pure _ 0)
        (by omega)
    | signDelegatee m st' =>
      exact OracleComp.IsCostBounded.bind (IsQueryBounded.query (a, tagSign (G.pkOf skA, m)))
        fun y => isQueryBounded_proxyLoop G skA skB a rk hB r' (m :: log)
          (some (st', .direct ⟨a, G.sgn skA y⟩))
    | reSignQuery m st' =>
      exact OracleComp.IsCostBounded.bind (IsQueryBounded.query (a, tagSign (G.pkOf skA, m)))
        fun y => isQueryBounded_proxyLoop G skA skB a rk hB r' (m :: log)
          (some (st', .reSigned (reSign (G.pkOf skA) rk ⟨a, G.sgn skA y⟩)))

/-- `proxyExp G q` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 1) + 2)`-query
experiment. -/
public theorem isQueryBounded_proxyExp [Fintype SK] [Nonempty SK] [Fintype Salt] [Nonempty Salt]
    [DecidableEq PK] [DecidableEq Salt] [DecidableEq M] [DecidableEq GT] {q T : ℕ}
    (G : PrsPairing SK PK X GT)
    {B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (proxyExp G q B).IsQueryBounded ((q + 1) * (T + 1) + 2) := by
  unfold proxyExp
  refine OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ SK)) fun skA =>
      OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ Salt)) fun a =>
        OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ SK)) fun skB =>
          OracleComp.IsCostBounded.bind
            (IsQueryBounded.query (a, tagDeleg (G.pkOf skA, G.pkOf skB))) fun yd =>
            isQueryBounded_proxyLoop G skA skB a (G.sgn skB yd) hB q [] none) (by omega)

private theorem proxyForge_bool_le [DecidableEq PK] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq X] [DecidableEq GT] (G : PrsPairing SK PK X GT) (skA skB : SK) (a : Salt)
    (H : ReSigDomain Salt PK M → X) (log : List M) (m : M) (rsig : ReSignedSig PK Salt X) :
    let rk := G.sgn skB (H (a, tagDeleg (G.pkOf skA, G.pkOf skB)))
    let b1 := decide (m ∉ log ∧ rsig.delegatee = G.pkOf skA ∧ rsig.salt = a ∧
      G.pair (H (a, tagSign (rsig.delegatee, m))) rsig.delegatee +
        G.pair (H (a, tagDeleg (rsig.delegatee, G.pkOf skB))) (G.pkOf skB) = G.pairGen rsig.elem)
    let b2 := decide (tagSign (G.pkOf skA, m) ∉ log.map (fun m' => tagSign (G.pkOf skA, m')) ∧
      rsig.salt = a ∧ prsPerm G skA (rsig.elem - rk) = H (a, tagSign (G.pkOf skA, m)))
    Pr[(pure b1 : ProbComp Bool)] ≤ Pr[(pure b2 : ProbComp Bool)] := by
  intro rk b1 b2
  by_cases h1 : b1 = true
  · have h1p := of_decide_eq_true h1
    rcases h1p with ⟨hm, hdel, hsalt, hpair⟩
    have hnot : tagSign (G.pkOf skA, m) ∉ log.map (fun m' => tagSign (G.pkOf skA, m')) := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨m', hm', heq⟩
      rcases Prod.mk.inj (tagSign_injective heq) with ⟨_, rfl⟩
      exact hm hm'
    have hsub : prsPerm G skA (rsig.elem - rk) = H (a, tagSign (G.pkOf skA, m)) := by
      rw [← pair_eq_iff_prsPerm, map_sub]
      rw [hdel] at hpair
      rw [← hpair, G.pair_pkOf skB, add_sub_cancel_right]
    have h2 : b2 = true := decide_eq_true ⟨hnot, hsalt, hsub⟩
    rw [h1, h2]
  · have hf : b1 = false := Bool.eq_false_iff.mpr h1
    rw [hf]
    simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg

private theorem prob_run_proxyLoop_le_saltedFdhLoop [Fintype SK] [Nonempty SK]
    [DecidableEq PK] [DecidableEq Salt] [DecidableEq M] [DecidableEq X] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (skA skB : SK) (a : Salt) (H : ReSigDomain Salt PK M → X)
    (B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)) :
    let rk := G.sgn skB (H (a, tagDeleg (G.pkOf skA, G.pkOf skB)))
    ∀ (r : ℕ) (log : List M) (isRe : Bool) (st : State) (sig : SaltedFdhSig Salt X),
      let rep : ProxyReply PK Salt X :=
        if isRe then .reSigned (reSign (G.pkOf skA) rk ⟨sig.salt, sig.preimage⟩)
        else .direct ⟨sig.salt, sig.preimage⟩
      Pr[(proxyLoop G skA skB a rk B r log (some (st, rep))).run fun q => pure (H q)] ≤
        Pr[(saltedFdhLoop (prsPerm G) skA a (proxyToFdhAdv G B) r
          (log.map fun m => tagSign (G.pkOf skA, m))
          (some ((skB, rk, isRe, st), sig))).run fun q => pure (H q)]
  | r, log, isRe, st, sig => by
    intro rep
    rw [proxyLoop, saltedFdhLoop, proxyToFdhAdv, bind_assoc]
    dsimp only
    rw [run_bind, run_bind, ProbComp.probability_bind_tsum, ProbComp.probability_bind_tsum]
    refine Summable.tsum_le_tsum (fun resp => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _))
        (Probability.PMF.summable_toReal _))
      (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _))
        (Probability.PMF.summable_toReal _))
    cases resp with
    | forgeReSigned m rsig =>
      simp only [pure_bind, run_bind, run_query, run_pure]
      exact proxyForge_bool_le G skA skB a H log m rsig
    | signDelegatee m st' =>
      cases r with
      | zero => simp [pure_bind]
      | succ r' =>
        simp only [pure_bind, run_bind, run_query]
        exact prob_run_proxyLoop_le_saltedFdhLoop G skA skB a H B r' (m :: log) false st'
          ⟨a, G.sgn skA (H (a, tagSign (G.pkOf skA, m)))⟩
    | reSignQuery m st' =>
      cases r with
      | zero => simp [pure_bind]
      | succ r' =>
        simp only [pure_bind, run_bind, run_query]
        exact prob_run_proxyLoop_le_saltedFdhLoop G skA skB a H B r' (m :: log) true st'
          ⟨a, G.sgn skA (H (a, tagSign (G.pkOf skA, m)))⟩

/-- Pointwise bridge: on every fixed oracle `H`, the limited-proxy unforgeability experiment
succeeds with probability at most the wrapped `SaltedFDH` experiment. -/
public theorem prob_run_proxyExp_le_saltedFdhExp [Fintype SK] [Nonempty SK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq PK] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq X] [DecidableEq GT] (G : PrsPairing SK PK X GT) (q : ℕ)
    (B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State))
    (H : ReSigDomain Salt PK M → X) :
    Pr[(proxyExp G q B).run fun q' => pure (H q')] ≤
      Pr[(saltedFdhExp (prsPerm G) q (proxyToFdhAdv G B)).run fun q' => pure (H q')] := by
  simp only [proxyExp, saltedFdhExp, run_bind, run_sample, run_query, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform]
  refine Finset.sum_le_sum fun skA _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  rw [saltedFdhLoop, proxyToFdhAdv]
  dsimp only
  simp only [bind_assoc, run_bind, run_sample, run_query, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform]
  refine Finset.sum_le_sum fun skB _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [proxyLoop, run_bind, ProbComp.probability_bind_tsum, ProbComp.probability_bind_tsum]
  refine Summable.tsum_le_tsum (fun resp => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _))
      (Probability.PMF.summable_toReal _))
    (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _))
      (Probability.PMF.summable_toReal _))
  cases resp with
  | forgeReSigned m rsig =>
    simp only [run_bind, run_query, run_pure, pure_bind]
    exact proxyForge_bool_le G skA skB a H [] m rsig
  | signDelegatee m st' =>
    cases q with
    | zero => simp [run_pure, pure_bind]
    | succ q' =>
      simp only [run_bind, run_query, run_pure, pure_bind]
      exact prob_run_proxyLoop_le_saltedFdhLoop G skA skB a H B q' [m] false st'
        ⟨a, G.sgn skA (H (a, tagSign (G.pkOf skA, m)))⟩
  | reSignQuery m st' =>
    cases q with
    | zero => simp [run_pure, pure_bind]
    | succ q' =>
      simp only [run_bind, run_query, run_pure, pure_bind]
      exact prob_run_proxyLoop_le_saltedFdhLoop G skA skB a H B q' [m] true st'
        ⟨a, G.sgn skA (H (a, tagSign (G.pkOf skA, m)))⟩

/-- `BF-ROM` bridge: `Pr[bfromGame O (proxyExp G q) B] <= Pr[bfromGame O (saltedFdhExp ...) ...]`.
-/
public theorem bfrom_proxyExp_le_saltedFdhExp [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq GT] {P : ℕ}
    (G : PrsPairing SK PK X GT) (q : ℕ) (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)) :
    Pr[bfromGame O (proxyExp G q) B] ≤
      Pr[bfromGame O (saltedFdhExp (prsPerm G) q) (proxyToFdhAdv G B)] := by
  simp only [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  exact Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left (prob_run_proxyExp_le_saltedFdhExp G q B H) ENNReal.toReal_nonneg

/-- Proof-built co-CDH target game for limited-proxy / delegatee unforgeability:
instantiates `saltedFdhTargetInvertGame` at `prsPerm G` with budget `T + 1` and `proxyToFdhAdv G B`.
Bounding this game is a reduction step, not a standalone computational co-CDH assumption. -/
@[expose] public noncomputable def proxyCoCdhGame [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ} (G : PrsPairing SK PK X GT) (q T : ℕ)
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State)) :
    Game :=
  saltedFdhTargetInvertGame (fun sk => prsPerm G sk) q (T + 1) O (proxyToFdhAdv G B)

/-- Simple zero-query proxy forger that adds its given re-signing key `c.reKey` to a constant
guess `x0`. -/
@[expose] public def constProxyForger (m0 : M) (a0 : Salt) (pk0 : PK) (x0 : X) :
    ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State) :=
  fun c => pure (.forgeReSigned m0 ⟨a0, pk0, c.reKey + x0⟩)

/-- Non-vacuity witness: `constProxyForger` solves `proxyCoCdhGame` with exact probability
`1 / |X|` for every `PrsPairing G`, `O`, `q`, and `T` (including `T = 0` and `T = 1`). -/
public theorem succProbability_proxyCoCdhGame_const [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq X] {P q T : ℕ}
    (G : PrsPairing SK PK X GT) (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (m0 : M) (a0 : Salt) (pk0 : PK) (x0 : X) :
    (Game.succProbability (proxyCoCdhGame (State := State) G q T O
      (constProxyForger m0 a0 pk0 x0)) : ℝ) = 1 / (Fintype.card X : ℝ) := by
  have hQ : 0 < (q + 1) * (T + 1) := Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T)
  have : Nonempty (Fin ((q + 1) * (T + 1))) := ⟨⟨0, hQ⟩⟩
  have hsim (sk : SK) (a : Salt) (H0 : ReSigDomain Salt PK M → X) (r : ReSigTag PK M → X)
      (y : X) (i : ℕ) :
      ProbComp.eval (saltedFdhSimLoop (fun s => prsPerm G s) sk a H0 r y i
        (proxyToFdhAdv (State := State) G (constProxyForger m0 a0 pk0 x0))
        q none ⟨[], 0, none⟩) = PMF.pure (decide (prsPerm G sk x0 = y)) := by
    rw [saltedFdhSimLoop]
    simp only [proxyToFdhAdv, constProxyForger, runState_bind, runState_sample, runState_query,
      runState_pure, StateT.run_bind, StateT.run_pure, pure_bind, add_sub_cancel_left,
      bind_assoc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have hinner (sk : SK) :
      ((PMF.uniformOfFintype X).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun _ => PMF.bind O.toPMF fun _ =>
          (uniformOracle (ReSigTag PK M) X).bind fun _ =>
            (PMF.uniformOfFintype (Fin ((q + 1) * (T + 1)))).bind fun _ =>
              PMF.pure (decide (prsPerm G sk x0 = y))) true = (Fintype.card X : ENNReal)⁻¹ := by
    simp only [PMF.bind_const]
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (prsPerm G sk x0)]
    · simp [PMF.uniformOfFintype_apply]
    · intro y _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heq : (proxyCoCdhGame (State := State) G q T O
      (constProxyForger m0 a0 pk0 x0)) true = (Fintype.card X : ENNReal)⁻¹ := by
    unfold proxyCoCdhGame saltedFdhTargetInvertGame
    rw [dite_eq_left hQ]
    simp_rw [hsim]
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private example :
    let G := PrsPairing.identity Unit
    let B : ProxyChallenge Unit Unit Unit Unit Unit →
        ProbOracleComp (fun _ : ReSigDomain Unit Unit Unit => Unit)
          (ProxyQuery Unit Unit Unit Unit Unit) :=
      fun c =>
        match c.reply with
        | none => pure (.reSignQuery () c.skB)
        | some (_, _) =>
          let pk := if c.pkA = c.pkB then c.pkA else c.pkB
          pure (.forgeReSigned () ⟨c.salt, pk, c.reKey⟩)
    (proxyExp G 1 B).IsQueryBounded 4 := by
  intro G B
  refine isQueryBounded_proxyExp (T := 0) G fun c => ?_
  dsimp only [B]
  cases c.reply with
  | none => exact .pure _ 0
  | some p => exact .pure _ 0

end Cslib.Crypto.AIROM.SaltedProxyReSig
