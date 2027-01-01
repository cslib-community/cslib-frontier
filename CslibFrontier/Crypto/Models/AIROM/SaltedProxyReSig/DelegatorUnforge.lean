/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Defs

/-!
# Delegator Unforgeability and Non-Transferability Experiments

Formalizes adaptive delegator unforgeability and non-transferability (`delegatorExp`,
`delegatorGame`) for salted random-oracle unidirectional proxy re-signatures, and proves the exact
bridge identifying them with salted Full-Domain Hash (`SaltedFDH`) over `prsPerm G`:

* An adversary given `(pkB, a)` for honest delegator `skB <- SK` adaptively requests direct
  signatures (`signDirect m`) and unidirectional re-signing keys (`reKey pkA` for arbitrary
  corrupt delegatees `pkA`), and wins by outputting either a direct forgery on a fresh message
  (`forgeDirect m sig`) or a non-transferability forgery (`forgeTransfer pkC rk`) producing a
  valid re-signing key for an unauthorized delegatee `pkC`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedProxyReSig.prsPerm`: secret signing automorphism family
  `sk |-> (G.sgn sk).symm.toEquiv`.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.DelegatorChallenge`, `.DelegatorQuery`, `.delegatorLoop`,
  `.delegatorExp`, `.delegatorGame`, `.delegatorToFdhAdv`, `.delegatorToFdhAirom`,
  `.delegatorCoCdhGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedProxyReSig.pair_eq_iff_prsPerm`: pairing-equation equivalence.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.delegatorLoop_eq_saltedFdhLoop`,
  `.delegatorExp_eq_saltedFdhExp`, `.delegatorGame_eq_saltedFdhGame`,
  `.isQueryBounded_delegatorExp`, `.succProbability_delegatorCoCdhGame_const`.
-/

namespace Cslib.Crypto.AIROM.SaltedProxyReSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.AIROM.SaltedFDH

variable {SK PK Salt M X GT State : Type} [AddCommGroup X] [AddCommGroup GT]

/-! ### Secret Signing Permutation Family -/

/-- The secret automorphism family `sk |-> (G.sgn sk).symm`, viewed as a keyed permutation family
whose inverse `(prsPerm G sk).symm = G.sgn sk` computes signatures and re-signing keys. -/
@[expose] public def prsPerm (G : PrsPairing SK PK X GT) : SK → X ≃ X :=
  fun sk => AddEquiv.toEquiv (G.sgn sk).symm

/-- The public pairing check coincides with the Full-Domain Hash equation for `prsPerm`. -/
public theorem pair_eq_iff_prsPerm (G : PrsPairing SK PK X GT) (sk : SK) (y σ : X) :
    G.pair y (G.pkOf sk) = G.pairGen σ ↔ prsPerm G sk σ = y := by
  rw [pair_eq_pairGen_iff]
  change G.sgn sk y = σ ↔ (G.sgn sk).symm σ = y
  rw [AddEquiv.symm_apply_eq, eq_comm]

/-! ### Delegator Unforgeability & Non-Transferability -/

/-- Per-round input to an adaptive delegator unforgeability & non-transferability adversary:
delegator public key `pkB`, public salt `salt`, and optional previous `(state, element)` reply
(giving direct signature `(salt, elem)` or re-signing key `elem`). -/
public structure DelegatorChallenge (PK Salt X State : Type) where
  /-- Public key of the honest delegator `B`. -/
  pkB : PK
  /-- Public per-key salt. -/
  salt : Salt
  /-- Adversary state and element returned by the previous query, if any. -/
  reply : Option (State × X)

/-- Adaptive delegator adversary action: request a direct signature, request a unidirectional
re-signing key for a (possibly corrupt) delegatee, or output a direct or transfer forgery. -/
public inductive DelegatorQuery (PK M Salt X State : Type) where
  /-- Request a direct signature of `B` on `msg`. -/
  | signDirect (msg : M) (nextState : State)
  /-- Request a re-signing key `rk_{delegatee->B}` for `delegatee`. -/
  | reKey (delegatee : PK) (nextState : State)
  /-- Submit a direct signature forgery `(msg, sig)` under `pkB`. -/
  | forgeDirect (msg : M) (sig : DirectSig Salt X)
  /-- Submit a non-transferability forgery `reKey` for an unauthorized `delegatee`. -/
  | forgeTransfer (delegatee : PK) (reKey : X)

/-- Adaptive `r`-query delegator unforgeability & non-transferability loop under `(skB, a)`. -/
@[expose] public noncomputable def delegatorLoop [DecidableEq PK] [DecidableEq Salt]
    [DecidableEq M] [DecidableEq GT] (G : PrsPairing SK PK X GT) (skB : SK) (a : Salt)
    (B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)) :
    ℕ → List (ReSigTag PK M) → Option (State × X) →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool
  | r, log, st => do
    match ← B ⟨G.pkOf skB, a, st⟩ with
    | .forgeDirect m sig =>
      let y ← ProbOracleComp.query (a, tagSign (G.pkOf skB, m))
      return decide (tagSign (G.pkOf skB, m) ∉ log ∧ sig.salt = a ∧
        G.pair y (G.pkOf skB) = G.pairGen sig.elem)
    | .forgeTransfer pkC rk =>
      let y ← ProbOracleComp.query (a, tagDeleg (pkC, G.pkOf skB))
      return decide (tagDeleg (pkC, G.pkOf skB) ∉ log ∧ G.pair y (G.pkOf skB) = G.pairGen rk)
    | .signDirect m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← ProbOracleComp.query (a, tagSign (G.pkOf skB, m))
        delegatorLoop G skB a B r' (tagSign (G.pkOf skB, m) :: log) (some (st', G.sgn skB y))
    | .reKey pkA st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← ProbOracleComp.query (a, tagDeleg (pkA, G.pkOf skB))
        delegatorLoop G skB a B r' (tagDeleg (pkA, G.pkOf skB) :: log) (some (st', G.sgn skB y))

/-- Adaptive `q`-query delegator unforgeability & non-transferability experiment. -/
@[expose] public noncomputable def delegatorExp [Fintype SK] [Nonempty SK] [Fintype Salt]
    [Nonempty Salt] [DecidableEq PK] [DecidableEq Salt] [DecidableEq M] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (q : ℕ)
    (B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)) :
    ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool := do
  let skB ← ProbOracleComp.sample ($ᵗ SK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  delegatorLoop G skB a B q [] none

/-- The `AI-ROM` delegator unforgeability & non-transferability game. -/
@[expose] public noncomputable def delegatorGame [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq GT] {S : ℕ} (G : PrsPairing SK PK X GT) (q : ℕ)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (DelegatorChallenge PK Salt X State)
      (DelegatorQuery PK M Salt X State)) : Game :=
  airomGame (delegatorExp G q) A

/-- Public-key-only wrapper embedding a delegator adversary into the salted FDH interface over
domain tags `ReSigTag PK M`. -/
@[expose] public def delegatorToFdhAdv (G : PrsPairing SK PK X GT)
    (B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)) :
    SaltedFdhChallenge SK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X)
        (SaltedFdhQuery (ReSigTag PK M) Salt X State) :=
  fun c => do
    let st : Option (State × X) := c.reply.map fun (s, sig) => (s, sig.preimage)
    match ← B ⟨G.pkOf c.pk, c.salt, st⟩ with
    | .forgeDirect m sig => return .forge (tagSign (G.pkOf c.pk, m)) ⟨sig.salt, sig.elem⟩
    | .forgeTransfer pkC rk => return .forge (tagDeleg (pkC, G.pkOf c.pk)) ⟨c.salt, rk⟩
    | .signDirect m st' => return .sign (tagSign (G.pkOf c.pk, m)) st'
    | .reKey pkA st' => return .sign (tagDeleg (pkA, G.pkOf c.pk)) st'

/-- `AI-ROM` version of `delegatorToFdhAdv`: identical preprocessing, public-key-only online
wrapper. -/
@[expose] public def delegatorToFdhAirom {S : ℕ} (G : PrsPairing SK PK X GT)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (DelegatorChallenge PK Salt X State)
      (DelegatorQuery PK M Salt X State)) :
    AIROMAdversary (ReSigDomain Salt PK M) X S (SaltedFdhChallenge SK Salt X State)
      (SaltedFdhQuery (ReSigTag PK M) Salt X State) where
  preprocess := A.preprocess
  online σ := delegatorToFdhAdv G (A.online σ)

/-- `delegatorToFdhAdv` preserves per-round query bounds. -/
public theorem isQueryBounded_delegatorToFdhAdv {T : ℕ} (G : PrsPairing SK PK X GT)
    {B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (c : SaltedFdhChallenge SK Salt X State) :
    (delegatorToFdhAdv G B c).IsQueryBounded T := by
  unfold delegatorToFdhAdv
  refine OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (hB _) (m := 0) fun resp => ?_) (by omega)
  cases resp with
  | forgeDirect _ _ => exact .pure _ 0
  | forgeTransfer _ _ => exact .pure _ 0
  | signDirect _ _ => exact .pure _ 0
  | reKey _ _ => exact .pure _ 0

/-- `delegatorToFdhAirom` preserves query bounds. -/
public theorem isQueryBounded_delegatorToFdhAirom {S T : ℕ} (G : PrsPairing SK PK X GT)
    {A : AIROMAdversary (ReSigDomain Salt PK M) X S (DelegatorChallenge PK Salt X State)
      (DelegatorQuery PK M Salt X State)}
    (hA : A.IsQueryBounded T) :
    (delegatorToFdhAirom G A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ c =>
    isQueryBounded_delegatorToFdhAdv G (hA.online_bounded σ) c

/-- Exact loop identity identifying `delegatorLoop` with `saltedFdhLoop` over `prsPerm G`. -/
public theorem delegatorLoop_eq_saltedFdhLoop [DecidableEq PK] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq X] [DecidableEq GT] (G : PrsPairing SK PK X GT) (skB : SK) (a : Salt)
    (B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)) :
    ∀ (r : ℕ) (log : List (ReSigTag PK M)) (st : Option (State × SaltedFdhSig Salt X)),
      delegatorLoop G skB a B r log (st.map fun (s, sig) => (s, sig.preimage)) =
        saltedFdhLoop (prsPerm G) skB a (delegatorToFdhAdv G B) r log st
  | r, log, st => by
    rw [delegatorLoop, saltedFdhLoop, delegatorToFdhAdv, bind_assoc]
    refine congrArg (B ⟨G.pkOf skB, a, st.map fun (s, sig) => (s, sig.preimage)⟩ >>= ·)
      (funext fun resp => ?_)
    cases resp with
    | forgeDirect m sig =>
      rw [pure_bind]
      refine congrArg (ProbOracleComp.query (a, tagSign (G.pkOf skB, m)) >>= ·) (funext fun y => ?_)
      simp only [pair_eq_iff_prsPerm]
    | forgeTransfer pkC rk =>
      rw [pure_bind]
      refine congrArg (ProbOracleComp.query (a, tagDeleg (pkC, G.pkOf skB)) >>= ·)
        (funext fun y => ?_)
      simp only [pair_eq_iff_prsPerm, true_and]
    | signDirect m st' =>
      rw [pure_bind]
      cases r with
      | zero => rfl
      | succ r' =>
        refine congrArg (ProbOracleComp.query (a, tagSign (G.pkOf skB, m)) >>= ·)
          (funext fun y => ?_)
        exact delegatorLoop_eq_saltedFdhLoop G skB a B r' (tagSign (G.pkOf skB, m) :: log)
          (some (st', ⟨a, (prsPerm G skB).symm y⟩))
    | reKey pkA st' =>
      rw [pure_bind]
      cases r with
      | zero => rfl
      | succ r' =>
        refine congrArg (ProbOracleComp.query (a, tagDeleg (pkA, G.pkOf skB)) >>= ·)
          (funext fun y => ?_)
        exact delegatorLoop_eq_saltedFdhLoop G skB a B r' (tagDeleg (pkA, G.pkOf skB) :: log)
          (some (st', ⟨a, (prsPerm G skB).symm y⟩))

/-- Exact experiment bridge identifying `delegatorExp` with `saltedFdhExp`. -/
public theorem delegatorExp_eq_saltedFdhExp [Fintype SK] [Nonempty SK] [Fintype Salt]
    [Nonempty Salt] [DecidableEq PK] [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    [DecidableEq GT] (G : PrsPairing SK PK X GT) (q : ℕ)
    (B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)) :
    delegatorExp G q B = saltedFdhExp (prsPerm G) q (delegatorToFdhAdv G B) := by
  simp only [delegatorExp, saltedFdhExp]
  refine congrArg (ProbOracleComp.sample ($ᵗ SK) >>= ·) (funext fun skB => ?_)
  refine congrArg (ProbOracleComp.sample ($ᵗ Salt) >>= ·) (funext fun a => ?_)
  simpa using delegatorLoop_eq_saltedFdhLoop G skB a B q [] none

/-- Exact `AI-ROM` game bridge identifying `delegatorGame` with `saltedFdhGame`. -/
public theorem delegatorGame_eq_saltedFdhGame [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq GT] {S : ℕ}
    (G : PrsPairing SK PK X GT) (q : ℕ)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (DelegatorChallenge PK Salt X State)
      (DelegatorQuery PK M Salt X State)) :
    delegatorGame G q A = saltedFdhGame (prsPerm G) q (delegatorToFdhAirom G A) := by
  simp only [delegatorGame, saltedFdhGame, airomGame, delegatorExp_eq_saltedFdhExp]
  rfl

/-- `delegatorExp G q` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 1))`-query
experiment. -/
public theorem isQueryBounded_delegatorExp [Fintype SK] [Nonempty SK] [Fintype Salt]
    [Nonempty Salt] [DecidableEq PK] [DecidableEq Salt] [DecidableEq M] [DecidableEq GT] {q T : ℕ}
    (G : PrsPairing SK PK X GT)
    {B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (delegatorExp G q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  classical
  rw [delegatorExp_eq_saltedFdhExp]
  exact isQueryBounded_saltedFdhExp (prsPerm G) (isQueryBounded_delegatorToFdhAdv G hB)

/-- Proof-built co-CDH target game for delegator unforgeability & non-transferability:
instantiates `saltedFdhTargetInvertGame` at `prsPerm G` and `delegatorToFdhAdv G B`. The
simulator evaluates `(G.sgn skB).symm` (same distribution as public co-CDH samples in prime-order
groups, but not computed from `pkOf skB` alone) and carries no adversary efficiency class, so
bounding this game is a reduction step rather than a standalone computational co-CDH assumption. -/
@[expose] public noncomputable def delegatorCoCdhGame [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ} (G : PrsPairing SK PK X GT) (q T : ℕ)
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)) :
    Game :=
  saltedFdhTargetInvertGame (fun sk => prsPerm G sk) q T O (delegatorToFdhAdv G B)

/-- When `T = 0`, `delegatorCoCdhGame` returns `PMF.pure false`. -/
@[simp] public theorem delegatorCoCdhGame_zero_queries [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ} (G : PrsPairing SK PK X GT) (q : ℕ)
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State)) :
    delegatorCoCdhGame G q 0 O B = PMF.pure false :=
  saltedFdhTargetInvertGame_zero_queries _ q O _

/-- Non-vacuity witness: a constant delegator forger solves `delegatorCoCdhGame` with exact
probability `1 / |X|` for every `T > 0`. -/
public theorem succProbability_delegatorCoCdhGame_const [Fintype SK] [Nonempty SK] [Fintype PK]
    [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq X] {P q T : ℕ} (hT : 0 < T)
    (G : PrsPairing SK PK X GT) (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (m0 : M) (a0 : Salt) (x0 : X) :
    (Game.succProbability (delegatorCoCdhGame (State := State) G q T O
      fun _ => pure (.forgeDirect m0 ⟨a0, x0⟩)) : ℝ) = 1 / (Fintype.card X : ℝ) := by
  have hQ : 0 < (q + 1) * T := Nat.mul_pos (Nat.succ_pos q) hT
  have : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, hQ⟩⟩
  have hsim (sk : SK) (a : Salt) (H0 : ReSigDomain Salt PK M → X) (r : ReSigTag PK M → X)
      (y : X) (i : ℕ) :
      ProbComp.eval (saltedFdhSimLoop (fun s => prsPerm G s) sk a H0 r y i
        (delegatorToFdhAdv (State := State) G fun _ => pure (.forgeDirect m0 ⟨a0, x0⟩))
        q none ⟨[], 0, none⟩) = PMF.pure (decide (prsPerm G sk x0 = y)) := by
    rw [saltedFdhSimLoop]
    simp only [delegatorToFdhAdv, pure_bind, runState_pure, StateT.run_pure, ProbComp.eval_pure]
  have hinner (sk : SK) :
      ((PMF.uniformOfFintype X).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun _ => PMF.bind O.toPMF fun _ =>
          (uniformOracle (ReSigTag PK M) X).bind fun _ =>
            (PMF.uniformOfFintype (Fin ((q + 1) * T))).bind fun _ =>
              PMF.pure (decide (prsPerm G sk x0 = y))) true = (Fintype.card X : ENNReal)⁻¹ := by
    simp only [PMF.bind_const]
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (prsPerm G sk x0)]
    · simp [PMF.uniformOfFintype_apply]
    · intro y _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heq : (delegatorCoCdhGame (State := State) G q T O
      fun _ => pure (.forgeDirect m0 ⟨a0, x0⟩)) true = (Fintype.card X : ENNReal)⁻¹ := by
    unfold delegatorCoCdhGame saltedFdhTargetInvertGame
    rw [dite_eq_left hQ]
    simp_rw [hsim]
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private example :
    let G := PrsPairing.identity Unit
    let B : DelegatorChallenge Unit Unit Unit Unit →
        ProbOracleComp (fun _ : ReSigDomain Unit Unit Unit => Unit)
          (DelegatorQuery Unit Unit Unit Unit Unit) :=
      fun c =>
        match c.reply with
        | none => pure (.signDirect () ())
        | some (_, e) => pure (.forgeDirect () ⟨c.salt, e⟩)
    (delegatorExp G 1 B).IsQueryBounded 2 := by
  intro G B
  refine isQueryBounded_delegatorExp (T := 0) G fun c => ?_
  dsimp only [B]
  cases c.reply with
  | none => exact .pure _ 0
  | some p => exact .pure _ 0

end Cslib.Crypto.AIROM.SaltedProxyReSig
