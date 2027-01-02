/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs

/-!
# Information-Theoretic Receiver Privacy for Salted Chou-Orlandi OT

Proves exact information-theoretic receiver privacy against malicious senders for salted
Chou-Orlandi 1-out-of-2 OT:

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.map_saltedCoOtReceiverMsg_eq_uniform`: under bijective
  `k |-> k smul g`, `B = b smul g + (if c then A else 0)` is uniformly distributed in `G` for every
  (even malicious) sender message `A : G` and choice bit `c : Bool`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOt_receiver_privacy`: under surjective
  `k |-> k smul g`, `B` has identical distribution for `c = false` and `c = true` for every
  `A : G`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOt_receiver_privacy_adv`: any unbounded sender
  distinguisher `D : G -> ProbComp Bool` has exact advantage `0`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOt_receiver_privacy_airom`: any `(S, T)`-`AI-ROM`
  malicious sender (even with unbounded advice `S` and unbounded online queries) has exact
  advantage `0` distinguishing `c = false` from `c = true`.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section ReceiverPrivacy

variable {Salt G State : Type} {q mLen S : ℕ}

/-- Under bijective `k |-> k smul g`, `B = b smul g + (if c then A else 0)` is uniformly
distributed in `G` for every (even malicious) sender message `A : G` and choice bit `c : Bool`. -/
public theorem map_saltedCoOtReceiverMsg_eq_uniform [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
    (g : G) (hg : Function.Bijective fun k : ZMod q => k • g) (A : G) (c : Bool) :
    (PMF.uniformOfFintype (ZMod q)).map (saltedCoOtReceiverMsg g A c) =
      PMF.uniformOfFintype G := by
  let e : ZMod q ≃ G := (Equiv.ofBijective _ hg).trans (Equiv.addRight (if c then A else 0))
  have hfn : saltedCoOtReceiverMsg g A c = e := rfl
  rw [hfn]
  exact Probability.PMF.uniformOfFintype_map_equiv e

/-- **Exact Receiver Privacy.** Under surjective `k |-> k smul g`, for every (even malicious) sender
message `A : G`, the distribution of `saltedCoOtReceiverMsg g A c b` under uniform `b <- $t ZMod q`
is identical for `c = false` and `c = true`. -/
public theorem saltedCoOt_receiver_privacy [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (hg : Function.Surjective fun k : ZMod q => k • g) (A : G) :
    (PMF.uniformOfFintype (ZMod q)).map (saltedCoOtReceiverMsg g A false) =
      (PMF.uniformOfFintype (ZMod q)).map (saltedCoOtReceiverMsg g A true) := by
  obtain ⟨a, ha⟩ := hg A
  dsimp only at ha
  have hcomp : saltedCoOtReceiverMsg g A true =
      saltedCoOtReceiverMsg g A false ∘ Equiv.addRight a := by
    funext b
    change b • g + A = (b + a) • g + 0
    rw [add_zero, add_smul, ha]
  rw [hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight a)]

/-- Any (even computationally unbounded) malicious sender distinguisher `D : G -> ProbComp Bool`
has exact advantage `0` distinguishing `c = false` from `c = true` for every `A : G`. -/
public theorem saltedCoOt_receiver_privacy_adv [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (hg : Function.Surjective fun k : ZMod q => k • g) (A : G)
    (D : G → ProbComp Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
        ProbComp.eval (D (saltedCoOtReceiverMsg g A false b)))
      ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
        ProbComp.eval (D (saltedCoOtReceiverMsg g A true b))) = 0 := by
  have hmap (c : Bool) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
        ProbComp.eval (D (saltedCoOtReceiverMsg g A c b))) =
      ((PMF.uniformOfFintype (ZMod q)).map (saltedCoOtReceiverMsg g A c)).bind
        (fun B => ProbComp.eval (D B)) := by
    rw [PMF.bind_map]
    rfl
  rw [hmap false, hmap true, saltedCoOt_receiver_privacy g hg A, Game.advantage_self]

/-- Stage-1 output of a malicious sender in the `AI-ROM` receiver-privacy game. -/
public structure SaltedCoOtMalSenderOut (G State : Type) where
  /-- Sender message `A` chosen maliciously. -/
  senderMsg : G
  /-- Private state forwarded to stage 2. -/
  state : State

/-- Stage-2 input to a malicious sender in the `AI-ROM` receiver-privacy game. -/
public structure SaltedCoOtMalSenderIn2 (Salt G State : Type) where
  /-- Public salt `s`. -/
  salt : Salt
  /-- Stage-1 private state. -/
  state : State
  /-- Honest receiver message `B`. -/
  recvMsg : G

/-- Two-stage online malicious sender for the `AI-ROM` receiver-privacy game. -/
public abbrev SaltedCoOtReceiverOnline (Salt G State : Type) (mLen : ℕ) : Type :=
  Salt ⊕ SaltedCoOtMalSenderIn2 Salt G State →
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen)
      (SaltedCoOtMalSenderOut G State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` malicious sender type for receiver privacy. -/
public abbrev SaltedCoOtReceiverAdversary (Salt G State : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedCoOtDomain Salt G) (BitString mLen) S
    (Salt ⊕ SaltedCoOtMalSenderIn2 Salt G State)
    (SaltedCoOtMalSenderOut G State ⊕ Bool)

/-- Malicious-sender receiver-privacy experiment for choice bit `c`. -/
@[expose] public noncomputable def saltedCoOtReceiverExp (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [AddZeroClass G] [SMul (ZMod q) G]
    (g : G) (c : Bool) (B : SaltedCoOtReceiverOnline Salt G State mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let s ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B (Sum.inl s) with
  | Sum.inr guess => return guess
  | Sum.inl out1 =>
    let b ← ProbOracleComp.sample ($ᵗ ZMod q)
    match ← B (Sum.inr ⟨s, out1.state, saltedCoOtReceiverMsg g out1.senderMsg c b⟩) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- `AI-ROM` malicious-sender receiver-privacy game for choice bit `c`. -/
@[expose] public noncomputable def saltedCoOtReceiverGame (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddZeroClass G] [SMul (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (c : Bool) (A : SaltedCoOtReceiverAdversary Salt G State mLen S) : Game :=
  airomGame (saltedCoOtReceiverExp q g c) A

/-- **Exact `AI-ROM` Malicious-Sender Receiver Privacy.** Even against an arbitrary
`(S, T)`-`AI-ROM` malicious sender with unbounded advice `S` and unbounded online queries, the
advantage distinguishing `c = false` from `c = true` is identically `0`. -/
public theorem saltedCoOt_receiver_privacy_airom (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Surjective fun k : ZMod q => k • g)
    (A : SaltedCoOtReceiverAdversary Salt G State mLen S) :
    Game.advantage (saltedCoOtReceiverGame q g false A)
      (saltedCoOtReceiverGame q g true A) = 0 := by
  have hgame : saltedCoOtReceiverGame q g false A = saltedCoOtReceiverGame q g true A := by
    simp only [saltedCoOtReceiverGame, airomGame, saltedCoOtReceiverExp]
    refine congrArg (PMF.bind _) (funext fun H => ?_)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun r1 => ?_))
    cases r1 with
    | inr guess => rfl
    | inl out1 =>
      let tail (Bmsg : G) : Game :=
        (ProbComp.eval ((A.online (A.preprocess H) (Sum.inr ⟨s, out1.state, Bmsg⟩)).run
          fun x => pure (H x))).bind fun r2 =>
          match r2 with
          | Sum.inr guess => PMF.pure guess
          | Sum.inl _ => PMF.pure false
      have hbody (c : Bool) :
          (PMF.uniformOfFintype (ZMod q)).bind (fun b =>
            (ProbComp.eval ((A.online (A.preprocess H)
              (Sum.inr ⟨s, out1.state, saltedCoOtReceiverMsg g out1.senderMsg c b⟩)).run
              fun x => pure (H x))).bind fun r2 =>
              ProbComp.eval ((match r2 with
                | Sum.inr guess => (pure guess : ProbOracleComp _ Bool)
                | Sum.inl _ => pure false).run fun x => pure (H x))) =
          ((PMF.uniformOfFintype (ZMod q)).map (saltedCoOtReceiverMsg g out1.senderMsg c)).bind
            tail := by
        rw [PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun r2 => ?_))
        cases r2 with
        | inr guess => simp only [run_pure, ProbComp.eval_pure]
        | inl _ => simp only [run_pure, ProbComp.eval_pure]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      rw [hbody false, hbody true, saltedCoOt_receiver_privacy g hg out1.senderMsg]
  rw [hgame, Game.advantage_self]

/-- Closed non-vacuity witness for `saltedCoOt_receiver_privacy_airom` on `ZMod 17` with a
two-stage malicious sender that inspects all stage-2 fields (`salt`, `state`, `recvMsg`). -/
private example :
    let A : SaltedCoOtReceiverAdversary (BitString 4) (ZMod 17) (ZMod 17) 8 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          match c with
          | Sum.inl _ => pure (Sum.inl ⟨3, 5⟩)
          | Sum.inr in2 =>
            ProbOracleComp.query (in2.salt, ⟨in2.state, in2.recvMsg, 0⟩) >>= fun _ =>
              pure (Sum.inr false) }
    Game.advantage (saltedCoOtReceiverGame 17 (1 : ZMod 17) false A)
      (saltedCoOtReceiverGame 17 (1 : ZMod 17) true A) = 0 := by
  intro A
  refine saltedCoOt_receiver_privacy_airom 17 (1 : ZMod 17) ?_ A
  intro y
  exact ⟨y, by simp [smul_eq_mul]⟩

/-- Winning witness confirming `saltedCoOtReceiverGame` is satisfiable (`succProbability = 1`). -/
private example :
    let A : SaltedCoOtReceiverAdversary (BitString 4) (ZMod 17) (ZMod 17) 8 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (Sum.inr true) }
    Game.succProbability (saltedCoOtReceiverGame 17 (1 : ZMod 17) false A) = 1 := by
  intro A
  have hg : saltedCoOtReceiverGame 17 (1 : ZMod 17) false A = PMF.pure true := by
    unfold saltedCoOtReceiverGame airomGame saltedCoOtReceiverExp A
    simp only [run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const]
  rw [hg]
  simp [Game.succProbability]

end ReceiverPrivacy

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
