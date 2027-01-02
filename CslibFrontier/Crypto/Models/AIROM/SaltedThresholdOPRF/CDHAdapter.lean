/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.OracleFactor

/-!
# Internal Threshold-OPRF-to-Salted-FDH Adapter

Internal proof-scaffolding module (not re-exported by `SaltedThresholdOPRF.lean`):
defines the keyed group permutation `blsPerm`, the adaptive threshold-OPRF-to-FDH reduction
adapter `oprfToFdh` (wrapping `simOprfRo`, `Shamir.Feldman.interpCoeffCommitOfShares`, and
`ThresholdPRF.simShareInExp`), its `3 * T` per-round query bound for `0 < T`, and the shared
scalar-table equivalence `scalarTableEquiv` used by both the hit-to-FDH and target-game bridges.

**Scope disclosure:** Internal scaffolding for intermediate conditional CDH/target-hitting
reduction steps without an adversary efficiency class; standalone computational CDH hardness is
tracked separately in `#25914`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.ThresholdPRF

section Adapter

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]

/-- Keyed group permutation `sigma |-> sk^-1 * sigma` on `G` with inverse `h |-> sk * h`. -/
@[expose] public def blsPerm (sk : Fˣ) : G ≃ G where
  toFun σ := (sk : F)⁻¹ • σ
  invFun h := (sk : F) • h
  left_inv σ := by
    dsimp only
    rw [← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]
  right_inv h := by
    dsimp only
    rw [← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul]

/-- `sigma = sk * h` iff `blsPerm sk sigma = h`. -/
public theorem blsPerm_eq_iff (sk : Fˣ) (σ h : G) :
    σ = (sk : F) • h ↔ blsPerm sk σ = h :=
  ⟨fun heq => by
      rw [blsPerm, Equiv.coe_fn_mk, heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul],
    fun heq => by
      rw [← heq, blsPerm, Equiv.coe_fn_mk, ← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]⟩

/-- `blsPerm sk 0 = 0`. -/
@[simp] public theorem blsPerm_zero (sk : Fˣ) : blsPerm sk (0 : G) = 0 := by
  simp [blsPerm]

/-- State carried across `SaltedFDH` signing rounds by `oprfToFdh`. -/
public structure OprfFdhSt (F Party X G State : Type) [Monoid F] (I J : Finset Party) where
  /-- Simulated Shamir shares on the `threshold`-sized superset `J >= I`. -/
  shares : J → F
  /-- Remaining partial-evaluation query budget. -/
  rem : ℕ
  /-- Pre-challenge evaluated inputs. -/
  evalLog : List X
  /-- Active challenge input, once `.challenge` has been issued. -/
  chal : Option X
  /-- Chronological salt-`a` `.hashOut` query log `(x, N)`. -/
  outLog : List (X × G)
  /-- Honest server queried in the pending `.eval` request. -/
  server : {p : Party // p ∉ I}
  /-- Message queried in the pending `.eval` request. -/
  msg : X
  /-- Client blinding scalar in the pending `.eval` request. -/
  blind : Fˣ
  /-- Adversary state carried into the next round. -/
  nextState : State

/-- Post-challenge step of `oprfToFdh`: runs `B` once under `simOprfRo`, forwards eligible
`.eval` queries on `x != xStar` to FDH `.sign`, and otherwise submits `.forge xStar` using the
`idxOut`-th entry of `outLog'`. -/
@[expose] public noncomputable def oprfPostStepToFdh [DecidableEq Salt] [DecidableEq X]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (σ_J : J → F) (pk : G) (a : Salt) (xStar : X) (rem : ℕ) (evalLog : List X)
    (outLog : List (X × G)) (st : Option (State × (G ⊕ Out))) :
    ProbOracleComp (fun _ : Salt × X => G)
      (SaltedFdhQuery X Salt G (OprfFdhSt F Party X G State I J)) :=
  let C := Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J
  let corruptShares : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
  simOprfRo a H_aux (B ⟨C, corruptShares, a, st⟩) outLog >>= fun (resp, outLog') =>
    let cand : G := (outLog'[idxOut]?.map Prod.snd).getD 0
    match resp with
    | .eval server x blind st' =>
      match rem with
      | 0 => pure (.forge xStar ⟨a, cand⟩)
      | rem' + 1 =>
        if x = xStar then pure (.forge xStar ⟨a, cand⟩)
        else pure (.sign x ⟨σ_J, rem', evalLog, some xStar, outLog', server, x, blind, st'⟩)
    | .guess _ => pure (.forge xStar ⟨a, cand⟩)
    | .challenge _ _ => pure (.forge xStar ⟨a, cand⟩)

/-- Pre-challenge step of `oprfToFdh`: runs `B` once under `simOprfRo`, forwards `.eval` queries
to FDH `.sign`, handles a valid `.challenge xStar` inline by sampling `yStar <- Out` and invoking
`oprfPostStepToFdh`, and aborts via `.forge xDummy <a, 0>` otherwise. -/
@[expose] public noncomputable def oprfPreStepToFdh [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (σ_J : J → F) (pk : G) (a : Salt) (rem : ℕ) (evalLog : List X)
    (outLog : List (X × G)) (st : Option (State × (G ⊕ Out))) :
    ProbOracleComp (fun _ : Salt × X => G)
      (SaltedFdhQuery X Salt G (OprfFdhSt F Party X G State I J)) :=
  let C := Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J
  let corruptShares : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
  simOprfRo a H_aux (B ⟨C, corruptShares, a, st⟩) outLog >>= fun (resp, outLog') =>
    match resp with
    | .guess _ => pure (.forge xDummy ⟨a, 0⟩)
    | .challenge xStar stStar =>
      if xStar ∈ evalLog then pure (.forge xDummy ⟨a, 0⟩)
      else
        ProbOracleComp.sample ($ᵗ Out) >>= fun yStar =>
          oprfPostStepToFdh params I J hIJ g H_aux idxOut B σ_J pk a xStar rem evalLog outLog'
            (some (stStar, .inr yStar))
    | .eval server x blind st' =>
      match rem with
      | 0 => pure (.forge xDummy ⟨a, 0⟩)
      | rem' + 1 =>
        pure (.sign x ⟨σ_J, rem', x :: evalLog, none, outLog', server, x, blind, st'⟩)

/-- Full adaptive threshold-OPRF-to-salted-FDH adapter `oprfToFdh`. -/
@[expose] public noncomputable def oprfToFdh [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (c : SaltedFdhChallenge Fˣ Salt G (OprfFdhSt F Party X G State I J)) :
    ProbOracleComp (fun _ : Salt × X => G)
      (SaltedFdhQuery X Salt G (OprfFdhSt F Party X G State I J)) :=
  match c.reply with
  | none =>
    ProbOracleComp.sample ($ᵗ (J → F)) >>= fun σ_J =>
      oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B σ_J ((c.pk : F) • g) c.salt q
        [] [] none
  | some (fst, sig) =>
    ProbOracleComp.query (c.salt, fst.msg) >>= fun h =>
      let shareH := simShareInExp params J sig.preimage (fun l => fst.shares l • h) fst.server.val
      let partialEval := (fst.blind : F) • shareH
      match fst.chal with
      | none =>
        oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B fst.shares ((c.pk : F) • g) c.salt
          fst.rem fst.evalLog fst.outLog (some (fst.nextState, .inl partialEval))
      | some xStar =>
        oprfPostStepToFdh params I J hIJ g H_aux idxOut B fst.shares ((c.pk : F) • g) c.salt xStar
          fst.rem fst.evalLog fst.outLog (some (fst.nextState, .inl partialEval))

private theorem isQueryBounded_oprfPostStepToFdh [DecidableEq Salt] [DecidableEq X] {T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) (σ_J : J → F) (pk : G) (a : Salt) (xStar : X) (rem : ℕ)
    (evalLog : List X) (outLog : List (X × G)) (st : Option (State × (G ⊕ Out))) :
    (oprfPostStepToFdh params I J hIJ g H_aux idxOut B σ_J pk a xStar rem evalLog outLog
      st).IsQueryBounded T := by
  unfold oprfPostStepToFdh
  refine ((isQueryBounded_simOprfRo a H_aux (hB _) outLog).bind (m := 0) fun ⟨resp, _⟩ => ?_).mono
    (Nat.add_zero T).le
  cases resp with
  | guess _ => exact .pure _ 0
  | challenge _ _ => exact .pure _ 0
  | eval _ x _ _ =>
    cases rem with
    | zero => exact .pure _ 0
    | succ _ => by_cases hx : x = xStar <;> simp [hx, OracleComp.IsCostBounded.pure]

private theorem isQueryBounded_oprfPreStepToFdh [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] {T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) (σ_J : J → F) (pk : G) (a : Salt) (rem : ℕ)
    (evalLog : List X) (outLog : List (X × G)) (st : Option (State × (G ⊕ Out))) :
    (oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B σ_J pk a rem evalLog outLog
      st).IsQueryBounded (2 * T) := by
  unfold oprfPreStepToFdh
  refine ((isQueryBounded_simOprfRo a H_aux (hB _) outLog).bind (m := T) fun ⟨resp, outLog'⟩ =>
    ?_).mono (by omega)
  cases resp with
  | guess _ => exact .pure _ T
  | challenge xStar stStar =>
    by_cases hm : xStar ∈ evalLog
    · simp only [hm, ↓reduceIte]
      exact .pure _ T
    · simp only [hm, ↓reduceIte]
      exact ((IsQueryBounded.sample ($ᵗ Out)).bind (m := T) fun yStar =>
        isQueryBounded_oprfPostStepToFdh params I J hIJ g H_aux idxOut hB σ_J pk a xStar rem
          evalLog outLog' (some (stStar, .inr yStar))).mono (Nat.zero_add T).le
  | eval _ _ _ _ =>
    cases rem with
    | zero => exact .pure _ T
    | succ _ => exact .pure _ T

/-- For `0 < T`, `oprfToFdh` makes at most `3 * T` random-oracle queries per FDH round. -/
public theorem isQueryBounded_oprfToFdh [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] {T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (c : SaltedFdhChallenge Fˣ Salt G (OprfFdhSt F Party X G State I J)) :
    (oprfToFdh params I J hIJ g q H_aux idxOut xDummy B c).IsQueryBounded (3 * T) := by
  unfold oprfToFdh
  cases c.reply with
  | none =>
    have hs : (ProbOracleComp.sample (spec := fun _ : Salt × X => G)
        ($ᵗ (J → F))).IsQueryBounded 0 := IsQueryBounded.sample ($ᵗ (J → F))
    exact (hs.bind (m := 2 * T) fun σ_J =>
      isQueryBounded_oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy hB σ_J _ _ q [] []
        none).mono (by omega)
  | some p =>
    rcases p with ⟨fst, sig⟩
    have hq : (ProbOracleComp.query (spec := fun _ : Salt × X => G)
        (c.salt, fst.msg)).IsQueryBounded 1 := IsQueryBounded.query (c.salt, fst.msg)
    refine (hq.bind (m := 2 * T) fun h => ?_).mono (by omega)
    cases fst.chal with
    | none =>
      exact isQueryBounded_oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy hB fst.shares _ _
        fst.rem fst.evalLog fst.outLog _
    | some xStar =>
      exact (isQueryBounded_oprfPostStepToFdh params I J hIJ g H_aux idxOut hB fst.shares _ _
        xStar fst.rem fst.evalLog fst.outLog _).mono (by omega)

/-- Scalar-table bijection `(X -> F) Equiv (X -> G)` sending `r |-> (fun x => r x * (sk * g))`. -/
@[expose] public noncomputable def scalarTableEquiv (g : G)
    (hg : Function.Bijective fun k : F => k • g) (sk : Fˣ) : (X → F) ≃ (X → G) :=
  Equiv.arrowCongr (Equiv.refl X)
    ((Equiv.ofBijective (fun k : F => k • g) hg).trans (blsPerm sk).symm)

/-- Evaluation formula for `scalarTableEquiv`. -/
public theorem scalarTableEquiv_apply (g : G)
    (hg : Function.Bijective fun k : F => k • g) (sk : Fˣ) (r : X → F) (x : X) :
    scalarTableEquiv g hg sk r x = r x • ((sk : F) • g) := by
  rw [scalarTableEquiv, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, Function.comp_apply, id_eq, Equiv.trans_apply, Equiv.ofBijective_apply,
    blsPerm, Equiv.coe_fn_symm_mk, ← mul_smul, mul_comm, mul_smul]

/-- Forward action of `blsPerm sk` on `scalarTableEquiv` recovers `r x * g`. -/
public theorem blsPerm_scalarTableEquiv (g : G)
    (hg : Function.Bijective fun k : F => k • g) (sk : Fˣ) (r : X → F) (x : X) :
    blsPerm sk (scalarTableEquiv g hg sk r x) = r x • g := by
  rw [scalarTableEquiv_apply, blsPerm, Equiv.coe_fn_mk, ← mul_smul, ← mul_smul,
    mul_assoc, mul_comm (r x), ← mul_assoc, inv_mul_cancel₀ sk.ne_zero, one_mul]

end Adapter

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
