/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.TargetGame
import CslibFrontier.Probability.PMF.Uniform

/-!
# Fresh-Salt Group Factorization and Passive Tracker Definitions for Salted Revocable IBE

Internal proof module supplying the algebraic factorization and passive tracker definitions for the
adaptive BDH planting reduction:

* `revIbePatchGrpRaw`, `revIbePatchGrp`, `toPMF_eq_bind_patchGrpRaw`, and `toPMF_eq_bind_patchGrp`:
  factor a fresh salt `a` of `O.toPMF` into independent `(H0, tId, tEp)` tables via
  `BitFixingOracle.toPMF_bind_bind_extend` when `k |-> k * g2` is bijective.
* `RevIbeTrackState`, `RevIbeTrackState.toPlant`, `revIbeTrackStep`, `revIbeTrackOracle`,
  `revIbeTrackPhase1`, `revIbeTrackPhase2`, `revIbeTrackExec`: passive tracker definitions.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Fresh-Salt Group-Table Factorization -/

section PatchGrp

/-- Replace the `G2` components of `H0` at salt `a` on `.idHash` and `.epHash` with `gId` and
`gEp`, leaving all other salts, all `.padHash` entries, and all pad components unchanged. -/
@[expose] public def revIbePatchGrpRaw {Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
    [DecidableEq Salt] (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (gId : Id → G₂) (gEp : Id × Epoch → G₂) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen
  | (a', tag) =>
    if a' = a then
      match tag with
      | .idHash id => (gId id, (H0 (a, .idHash id)).2)
      | .epHash id ep => (gEp (id, ep), (H0 (a, .epHash id ep)).2)
      | .padHash id ep u k => H0 (a, .padHash id ep u k)
    else H0 (a', tag)

/-- Scalar-exponent version of `revIbePatchGrpRaw`, mapping `tId id |-> tId id * g2` and
`tEp (id, ep) |-> tEp (id, ep) * g2`. -/
@[expose] public def revIbePatchGrp {F Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
    [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt]
    (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen :=
  revIbePatchGrpRaw a H0 (fun id => tId id • g₂) (fun p => tEp p • g₂)

private theorem revIbePatchGrpRaw_extend {Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
    [DecidableEq Salt] (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (f : Id ⊕ (Id × Epoch) → RevIbeRange G₂ mLen) (gId : Id → G₂) (gEp : Id × Epoch → G₂) :
    revIbePatchGrpRaw a (Function.extend
        (Sum.elim (fun id => (a, RevIbeTag.idHash id)) (fun p => (a, RevIbeTag.epHash p.1 p.2)))
        f H0) gId gEp =
      Function.extend
        (Sum.elim (fun id => (a, RevIbeTag.idHash id)) (fun p => (a, RevIbeTag.epHash p.1 p.2)))
        (fun r => (Sum.elim gId gEp r, (f r).2)) H0 := by
  let e : Id ⊕ (Id × Epoch) → RevIbeDomain Salt Id Epoch G₁ Gₜ :=
    Sum.elim (fun id => (a, .idHash id)) (fun p => (a, .epHash p.1 p.2))
  change revIbePatchGrpRaw a (Function.extend e f H0) gId gEp =
    Function.extend e (fun r => (Sum.elim gId gEp r, (f r).2)) H0
  have he : Function.Injective e := by rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) h <;> simp_all [e]
  funext ⟨a', tag⟩
  by_cases ha : a' = a
  · subst ha
    cases tag with
    | idHash id =>
      simp only [revIbePatchGrpRaw, ↓reduceIte]
      exact (congrArg (Prod.mk _) (congrArg Prod.snd (he.extend_apply f H0 (.inl id)))).trans
        (he.extend_apply (fun r => (Sum.elim gId gEp r, (f r).2)) H0 (.inl id)).symm
    | epHash id ep =>
      simp only [revIbePatchGrpRaw, ↓reduceIte]
      exact (congrArg (Prod.mk _)
        (congrArg Prod.snd (he.extend_apply f H0 (.inr (id, ep))))).trans
          (he.extend_apply (fun r => (Sum.elim gId gEp r, (f r).2)) H0 (.inr (id, ep))).symm
    | padHash id ep u k =>
      have hnot : ¬ ∃ r, e r = (a', .padHash id ep u k) := by
        rintro ⟨_ | ⟨_, _⟩, h⟩ <;> simp [e] at h
      simp only [revIbePatchGrpRaw, ↓reduceIte, Function.extend_apply' _ _ _ hnot]
  · have hnot : ¬ ∃ r, e r = (a', tag) := by
      rintro ⟨_ | ⟨_, _⟩, h⟩ <;> exact ha (Prod.mk.inj h).1.symm
    simp only [revIbePatchGrpRaw, ha, ↓reduceIte, Function.extend_apply' _ _ _ hnot]

/-- Resampling the `G2` outputs of `.idHash` and `.epHash` on a fresh salt `a` preserves
`O.toPMF`, derived from `BitFixingOracle.toPMF_bind_bind_extend`. -/
public theorem toPMF_eq_bind_patchGrpRaw {Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [Fintype G₁] [DecidableEq G₁]
    [Fintype G₂] [Nonempty G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (a : Salt) (hfresh : ∀ tag, (a, tag) ∉ O.fixed) :
    O.toPMF = O.toPMF.bind fun H0 =>
      (uniformOracle Id G₂).bind fun gId =>
      (uniformOracle (Id × Epoch) G₂).bind fun gEp =>
        PMF.pure (revIbePatchGrpRaw a H0 gId gEp) := by
  classical
  let e : Id ⊕ (Id × Epoch) → RevIbeDomain Salt Id Epoch G₁ Gₜ :=
    Sum.elim (fun id => (a, .idHash id)) (fun p => (a, .epHash p.1 p.2))
  have he : Function.Injective e := by rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) h <;> simp_all [e]
  have hfree : ∀ r, e r ∉ O.fixed := by rintro (_ | ⟨_, _⟩) <;> exact hfresh _
  symm
  rw [← O.toPMF_bind_bind_extend he hfree]
  have hinner (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) :
      ((uniformOracle (Id ⊕ (Id × Epoch)) (RevIbeRange G₂ mLen)).bind fun f =>
        (uniformOracle Id G₂).bind fun gId =>
        (uniformOracle (Id × Epoch) G₂).bind fun gEp =>
          PMF.pure (revIbePatchGrpRaw a (Function.extend e f H0) gId gEp)) =
      (uniformOracle (Id ⊕ (Id × Epoch)) (RevIbeRange G₂ mLen)).bind fun f' =>
        PMF.pure (Function.extend e f' H0) := by
    simp_rw [show ∀ f gId gEp, revIbePatchGrpRaw a (Function.extend e f H0) gId gEp =
        Function.extend e (fun r => (Sum.elim gId gEp r, (f r).2)) H0 from
      revIbePatchGrpRaw_extend a H0]
    let φ₁ : (Id ⊕ (Id × Epoch) → RevIbeRange G₂ mLen) ≃
        (Id ⊕ (Id × Epoch) → G₂) × (Id ⊕ (Id × Epoch) → BitString mLen) :=
      ⟨fun f => (fun r => (f r).1, fun r => (f r).2), fun p r => (p.1 r, p.2 r),
        fun _ => rfl, fun _ => rfl⟩
    let φ₃ : (Id ⊕ (Id × Epoch) → BitString mLen) × (Id ⊕ (Id × Epoch) → G₂) ≃
        (Id ⊕ (Id × Epoch) → RevIbeRange G₂ mLen) :=
      ⟨fun p r => (p.2 r, p.1 r), fun f => (fun r => (f r).2, fun r => (f r).1),
        fun _ => rfl, fun _ => rfl⟩
    have hsplit : ∀ f : Id ⊕ (Id × Epoch) → RevIbeRange G₂ mLen,
        ((uniformOracle Id G₂).bind fun gId =>
          (uniformOracle (Id × Epoch) G₂).bind fun gEp =>
            PMF.pure (Function.extend e (fun r => (Sum.elim gId gEp r, (f r).2)) H0)) =
        (uniformOracle (Id ⊕ (Id × Epoch)) G₂).bind fun g =>
          PMF.pure (Function.extend e (fun r => (g r, (f r).2)) H0) := fun f =>
      Probability.PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.sumArrowEquivProdArrow Id (Id × Epoch) G₂).symm
        (fun g => PMF.pure (Function.extend e (fun r => (g r, (f r).2)) H0))
    simp_rw [hsplit]
    have hdrop :
        ((uniformOracle (Id ⊕ (Id × Epoch)) (RevIbeRange G₂ mLen)).bind fun f =>
          (uniformOracle (Id ⊕ (Id × Epoch)) G₂).bind fun g =>
            PMF.pure (Function.extend e (fun r => (g r, (f r).2)) H0)) =
        (uniformOracle (Id ⊕ (Id × Epoch)) (BitString mLen)).bind fun b =>
          (uniformOracle (Id ⊕ (Id × Epoch)) G₂).bind fun g =>
            PMF.pure (Function.extend e (fun r => (g r, b r)) H0) := by
      simp only [uniformOracle]
      rw [← Probability.PMF.uniformOfFintype_prod_map_snd
          (α := Id ⊕ (Id × Epoch) → G₂) (β := Id ⊕ (Id × Epoch) → BitString mLen),
        ← Probability.PMF.uniformOfFintype_map_equiv φ₁, PMF.map_comp, PMF.bind_map]
      rfl
    rw [hdrop]
    simpa only [uniformOracle, φ₃, Equiv.coe_fn_mk] using
      Probability.PMF.uniformOfFintype_bind_bind_equiv φ₃
        (fun f' => PMF.pure (Function.extend e f' H0))
  simp_rw [hinner]
  exact (O.toPMF_bind_bind_extend he hfree PMF.pure).trans (PMF.bind_pure O.toPMF)

/-- On any fresh salt `a`, `O.toPMF` factors as drawing `H0 <- O.toPMF` and independent uniform
scalar tables `tId : Id -> F`, `tEp : Id x Epoch -> F`, then patching salt `a`'s `.idHash` and
`.epHash` group entries to `t * g2`. -/
public theorem toPMF_eq_bind_patchGrp {F Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen P : ℕ}
    [Field F] [Fintype F]
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (g₂ : G₂) (hg₂ : Function.Bijective fun k : F => k • g₂)
    (a : Salt) (hfresh : ∀ tag, (a, tag) ∉ O.fixed) :
    O.toPMF = O.toPMF.bind fun H0 =>
      (uniformOracle Id F).bind fun tId =>
      (uniformOracle (Id × Epoch) F).bind fun tEp =>
        PMF.pure (revIbePatchGrp g₂ a H0 tId tEp) := by
  have : Nonempty G₂ := ⟨0⟩
  let e : F ≃ G₂ := Equiv.ofBijective (fun k : F => k • g₂) hg₂
  have hid : uniformOracle Id G₂ = (uniformOracle Id F).map (fun tId id => tId id • g₂) := by
    have hf : ⇑(Equiv.piCongrRight fun _ : Id => e) = fun tId id => tId id • g₂ := rfl
    simpa [uniformOracle, hf] using
      (Probability.PMF.uniformOfFintype_map_equiv (Equiv.piCongrRight fun _ : Id => e)).symm
  have hep : uniformOracle (Id × Epoch) G₂ =
      (uniformOracle (Id × Epoch) F).map (fun tEp p => tEp p • g₂) := by
    have hf : ⇑(Equiv.piCongrRight fun _ : Id × Epoch => e) = fun tEp p => tEp p • g₂ := rfl
    simpa [uniformOracle, hf] using
      (Probability.PMF.uniformOfFintype_map_equiv
        (Equiv.piCongrRight fun _ : Id × Epoch => e)).symm
  conv_lhs => rw [toPMF_eq_bind_patchGrpRaw O a hfresh, hid, hep]
  refine congrArg (PMF.bind O.toPMF) (funext fun H0 => ?_)
  simp only [PMF.bind_map, revIbePatchGrp]
  rfl

end PatchGrp

/-! ### Passive Tracking State, Oracle, and Loops -/

section TrackerDefs

/-- Passive tracking state mirroring `RevIbePlantState` without depending on `targetIdx`:
`roOrder` records the exact ordered list of fresh adversary RO queries in the planted tag family.
-/
public structure RevIbeTrackState (Id Epoch G₁ Gₜ : Type) where
  /-- Targets seen on the planted hash family (either RO or key oracle). -/
  seen : List (Id ⊕ (Id × Epoch))
  /-- Fresh adversary RO queries on the planted hash family, in query order. -/
  roOrder : List (Id ⊕ (Id × Epoch))
  /-- Salt-`a` `.padHash` queries `(id, ep, eph, shared)` made by the adversary. -/
  padLog : List (Id × Epoch × G₁ × Gₜ)
  deriving DecidableEq

/-- Project a passive `RevIbeTrackState` to a `RevIbePlantState` for a given `targetIdx`. -/
@[expose] public def RevIbeTrackState.toPlant {Id Epoch G₁ Gₜ : Type} (targetIdx : ℕ)
    (tr : RevIbeTrackState Id Epoch G₁ Gₜ) : RevIbePlantState Id Epoch G₁ Gₜ :=
  { seen := tr.seen
    roCount := tr.roOrder.length
    planted := tr.roOrder[targetIdx]?
    padLog := tr.padLog }

/-- Single-query passive tracker update on the planted hash family. -/
@[expose] public def revIbeTrackStep {Id Epoch G₁ Gₜ : Type}
    [DecidableEq Id] [DecidableEq Epoch]
    (key : Id ⊕ (Id × Epoch)) (tr : RevIbeTrackState Id Epoch G₁ Gₜ) :
    RevIbeTrackState Id Epoch G₁ Gₜ :=
  if key ∈ tr.seen then tr
  else { tr with seen := key :: tr.seen, roOrder := tr.roOrder ++ [key] }

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]

/-- Deterministic passive tracking oracle whose reply on every query `q` equals
`revIbePatchGrp g2 a H0 tId tEp q` while recording `seen`, `roOrder`, and `padLog`. -/
@[expose] public def revIbeTrackOracle (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeTrackState Id Epoch G₁ Gₜ →
      RevIbeRange G₂ mLen × RevIbeTrackState Id Epoch G₁ Gₜ :=
  fun q tr =>
    let ans := revIbePatchGrp g₂ a H0 tId tEp q
    match q with
    | (a', tag) =>
      if a' ≠ a then (ans, tr)
      else
        match tag with
        | .padHash id ep u k =>
          (ans, { tr with padLog := (id, ep, u, k) :: tr.padLog })
        | .idHash id =>
          (ans, if mode then revIbeTrackStep (.inl id) tr else tr)
        | .epHash id ep =>
          (ans, if mode then tr else revIbeTrackStep (.inr (id, ep)) tr)

variable [LE Epoch] [DecidableLE Epoch]

/-- Passive Phase 1 tracking loop mirroring `revIbeBdhSimPhase1` without aborting. -/
@[expose] public def revIbeTrackPhase1 (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ℕ → List Id → List (Id × Epoch) → List (Id × Epoch) →
      Option State → RevIbeReply G₁ G₂ mLen → RevIbeTrackState Id Epoch G₁ Gₜ →
      ProbComp (RevIbePhase1Out Id Epoch State Req × RevIbeTrackState Id Epoch G₁ Gₜ)
  | rem, skLog, kuLog, revLog, st, rep, tr => do
    let (act, tr') ←
      (ProbOracleComp.runState (B ⟨a, pk₁, st, rep⟩)
        (fun q u => pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u))).run tr
    match act with
    | .guess b => return (.halt b, tr')
    | .challenge id ep req st' =>
      if id ∈ skLog ∧ ((id, ep) ∈ kuLog ∨ revIbeIsRevoked revLog id ep = false) then
        return (.halt false, tr')
      else return (.challenged id ep req st' skLog kuLog revLog, tr')
    | .extract id st' =>
      match rem with
      | 0 => return (.halt false, tr')
      | rem' + 1 =>
        let tr'' := if mode then { tr' with seen := .inl id :: tr'.seen } else tr'
        revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
          rem' (id :: skLog) kuLog revLog (some st') (.extracted (some (tId id • pk₂))) tr''
    | .keyUpdate id ep st' =>
      match rem with
      | 0 => return (.halt false, tr')
      | rem' + 1 =>
        if revIbeIsRevoked revLog id ep then
          revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
            rem' skLog kuLog revLog (some st') (.keyUpdated none) tr'
        else
          let tr'' := if !mode then { tr' with seen := .inr (id, ep) :: tr'.seen } else tr'
          revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
            rem' skLog ((id, ep) :: kuLog) revLog (some st')
            (.keyUpdated (some (tEp (id, ep) • pk₂))) tr''
    | .revoke id ep st' =>
      match rem with
      | 0 => return (.halt false, tr')
      | rem' + 1 =>
        revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
          rem' skLog kuLog ((id, ep) :: revLog) (some st') .revoked tr'

/-- Passive Phase 2 tracking loop returning final `(skLog2, kuLog2, tr2)` without aborting. -/
@[expose] public def revIbeTrackPhase2 (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (chalId : Id) (chalEp : Epoch)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ℕ → List Id → List (Id × Epoch) → List (Id × Epoch) →
      Option State → RevIbeReply G₁ G₂ mLen → RevIbeTrackState Id Epoch G₁ Gₜ →
      ProbComp (List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ)
  | rem, skLog, kuLog, revLog, st, rep, tr => do
    let (act, tr') ←
      (ProbOracleComp.runState (B ⟨a, pk₁, st, rep⟩)
        (fun q u => pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u))).run tr
    match act with
    | .guess _ | .challenge _ _ _ _ => return (skLog, kuLog, tr')
    | .extract id st' =>
      match rem with
      | 0 => return (skLog, kuLog, tr')
      | rem' + 1 =>
        if id = chalId ∧ ((chalId, chalEp) ∈ kuLog ∨ revIbeIsRevoked revLog chalId chalEp = false)
        then
          revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem' skLog kuLog revLog (some st') (.extracted none) tr'
        else
          let tr'' := if mode then { tr' with seen := .inl id :: tr'.seen } else tr'
          revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem' (id :: skLog) kuLog revLog (some st') (.extracted (some (tId id • pk₂))) tr''
    | .keyUpdate id ep st' =>
      match rem with
      | 0 => return (skLog, kuLog, tr')
      | rem' + 1 =>
        if revIbeIsRevoked revLog id ep ∨ (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog) then
          revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem' skLog kuLog revLog (some st') (.keyUpdated none) tr'
        else
          let tr'' := if !mode then { tr' with seen := .inr (id, ep) :: tr'.seen } else tr'
          revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem' skLog ((id, ep) :: kuLog) revLog (some st')
            (.keyUpdated (some (tEp (id, ep) • pk₂))) tr''
    | .revoke id ep st' =>
      match rem with
      | 0 => return (skLog, kuLog, tr')
      | rem' + 1 =>
        revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
          rem' skLog kuLog ((id, ep) :: revLog) (some st') .revoked tr'

/-- Complete passive tracker execution returning `some (id, ep, skLog2, kuLog2, tr2)` on an
admissible challenge and `none` if Phase 1 halts without an admissible challenge. -/
@[expose] public noncomputable def revIbeTrackExec (mode : Bool) (g₂ : G₂)
    (pk₁ : G₁) (pk₂ : G₂) (uStar : G₁) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbComp (Option (Id × Epoch × List Id × List (Id × Epoch) ×
      RevIbeTrackState Id Epoch G₁ Gₜ)) := do
  match ← revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
      q₁ [] [] [] none .init ⟨[], [], []⟩ with
  | (.halt _, _) => return none
  | (.challenged id ep _ st' skLog kuLog revLog, tr₁) =>
    let uPad ← $ᵗ BitString mLen
    let (skLog₂, kuLog₂, tr₂) ← revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp id ep B
      q₂ skLog kuLog revLog (some st') (.challenged ⟨uStar, uPad⟩) tr₁
    return some (id, ep, skLog₂, kuLog₂, tr₂)

end TrackerDefs

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
