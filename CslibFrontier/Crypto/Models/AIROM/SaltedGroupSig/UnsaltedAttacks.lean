/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith

/-!
# Concrete Specification and Unsalted Preprocessing Attacks for Group Signatures

This module constructs a concrete keyed `BitString` group-signature specification and proves exact
zero-RO-query preprocessing attacks against unsalted (`Salt = Unit`) group signatures:

* `bitStringGroupSigSpec rLen kLen`: concrete group-signature specification with `MPK = MSK = OPK =
  OSK = Bool`, `Rnd = CTHead = BitString rLen`, `Cert = ComRnd = Com = Resp = BitString kLen`,
  and `M = Bool`, with key-dependent certificates and opener trapdoor headers.
* `unsaltedGroupSigAnonTableAdversary`: zero-RO-query preprocessing adversary against any unsalted
  (`Salt = Unit`) group signature with `0 < kLen` and `|OPK x CTHead -> Bool| <= 2 ^ S`, achieving
  exact Left-vs-Right signer-anonymity advantage `1` and exact Real-vs-Ideal advantage `1 / 2`.
* `unsaltedGroupSigTraceTableAdversary`: zero-RO-query preprocessing adversary against the unsalted
  `bitStringGroupSigSpec rLen kLen` with `|Bool -> BitString kLen| <= 2 ^ S`, achieving exact
  adaptive traceability success probability `1` for every `q : Nat`.

## Main definitions

* `Cslib.Crypto.AIROM.bitStringGroupSigSpec`
* `Cslib.Crypto.AIROM.unsaltedGroupSigAnonTableAdversary`
* `Cslib.Crypto.AIROM.unsaltedGroupSigTraceTableAdversary`

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedGroupSigAnonTableAdversary`
* `Cslib.Crypto.AIROM.advantage_unsaltedGroupSigAnonLR_eq`
* `Cslib.Crypto.AIROM.advantage_unsaltedGroupSigAnonRealIdeal_eq`
* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedGroupSigTraceTableAdversary`
* `Cslib.Crypto.AIROM.succProbability_unsaltedGroupSigTraceTableAdversary_eq`
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Concrete Keyed BitString Group Signature Specification -/

/-- Concrete keyed group-signature specification with `MPK = MSK = OPK = OSK = Bool`,
`Rnd = CTHead = BitString rLen`, `Cert = ComRnd = Com = Resp = BitString kLen`, and `M = Bool`. -/
@[expose] public noncomputable def bitStringGroupSigSpec (rLen kLen : ℕ) :
    SaltedGroupSigSpec Bool Bool Bool Bool (BitString kLen) (BitString rLen) (BitString rLen)
      Bool (BitString kLen) (BitString kLen) (BitString kLen) kLen where
  mpkOf := id
  issue msk id := if msk then id + (fun _ => true) else id
  verifyCert mpk id cert := decide (cert = if mpk then id + (fun _ => true) else id)
  issue_valid _ _ := by simp
  opkOf := id
  encHead opk r := if opk then r + (fun _ => true) else r
  decHead osk h := if osk then h + (fun _ => true) else h
  decHead_encHead osk r := by
    cases osk with
    | false => rfl
    | true => exact BitString.add_cancel_right r (fun _ => true)
  commit _ _ _ _ _ rho := rho
  respond mpk _ id cert _ rho _ _ c :=
    rho + c + cert + (if mpk then id + (fun _ => true) else id)
  verifyProof _ _ _ _ com c z := decide (z = com + c)
  complete mpk _ id cert _ rho _ _ c hcert _ := by
    have hc : cert = if mpk then id + (fun _ => true) else id := of_decide_eq_true hcert
    rw [hc, BitString.add_cancel_right]
    simp
  uniqueChal _ _ _ _ com c₁ c₂ z h₁ h₂ := by
    have eq1 : z = com + c₁ := of_decide_eq_true h₁
    have eq2 : z = com + c₂ := of_decide_eq_true h₂
    exact add_left_cancel (eq1.symm.trans eq2)
  simProof _ _ _ _ c := (fun rho => (rho, rho + c)) <$> ($ᵗ BitString kLen)
  hvzk mpk _ id cert _ _ _ c hcert _ := by
    have hc : cert = if mpk then id + (fun _ => true) else id := of_decide_eq_true hcert
    simp only [hc, BitString.add_cancel_right]

/-! ### Unsalted Zero-RO-Query Signer-Anonymity Attack -/

private noncomputable def tableEmbOf {α : Type} [Fintype α] {S : ℕ}
    (hS : Fintype.card α ≤ 2 ^ S) : α ↪ BitString S :=
  (Fintype.equivFin α).toEmbedding.trans
    ((Fin.castLEEmb hS).trans (BitString.equivFin S).symm.toEmbedding)

private noncomputable def unsaltedAnonBitTable
    {MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type}
    [Fintype ComRnd] [Nonempty ComRnd] {kLen : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (hk : 0 < kLen)
    (H : SaltedGroupSigDomain Unit OPK Rnd MPK CTHead M Com kLen → BitString kLen) :
    OPK × CTHead → Bool :=
  open scoped Classical in
  fun p =>
    if h : ∃ r : Rnd, spec.encHead p.1 r = p.2 then
      H ((), .enc p.1 (Classical.choose h)) ⟨0, hk⟩
    else false

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) group signature when
`0 < kLen` and `|OPK x CTHead -> Bool| <= 2 ^ S`. Offline it stores the 1-bit opener pad lookup
table `(opk, head) |-> H((), .enc opk r)[0]`, and online it submits `(0, 1, m0)` and unmasks bit
`0` of the challenge ciphertext. -/
public noncomputable def unsaltedGroupSigAnonTableAdversary
    {MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type}
    [Fintype OPK] [DecidableEq OPK] [Fintype CTHead] [DecidableEq CTHead]
    [Fintype ComRnd] [Nonempty ComRnd] {kLen S : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (hk : 0 < kLen) (m0 : M)
    (hS : Fintype.card (OPK × CTHead → Bool) ≤ 2 ^ S) :
    SaltedGroupSigAnonAdversary Unit MPK MSK OPK Rnd CTHead M Com Resp Unit kLen S where
  preprocess H := tableEmbOf hS (unsaltedAnonBitTable spec hk H)
  online σ inp :=
    let (_, _, opk, st) := inp
    match st with
    | none => pure (.inl (⟨fun _ => false, fun _ => true, m0⟩, ()))
    | some ((), sig) =>
      let padBit := Function.invFun (tableEmbOf hS) σ (opk, sig.ct.head)
      pure (.inr (decide (sig.ct.maskedId ⟨0, hk⟩ ≠ padBit)))

/-- `unsaltedGroupSigAnonTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedGroupSigAnonTableAdversary
    {MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type}
    [Fintype OPK] [DecidableEq OPK] [Fintype CTHead] [DecidableEq CTHead]
    [Fintype ComRnd] [Nonempty ComRnd] {kLen S : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (hk : 0 < kLen) (m0 : M)
    (hS : Fintype.card (OPK × CTHead → Bool) ≤ 2 ^ S) :
    (unsaltedGroupSigAnonTableAdversary spec hk m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedGroupSigAnonTableAdversary]
    rcases inp with ⟨_, _, _, none | ⟨⟨⟩, _⟩⟩
    · exact OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 0

section UnsaltedAnonBounds

variable {MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type}
  [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] {kLen S : ℕ}

private theorem unsaltedAnon_real_eq
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (hk : 0 < kLen) (m0 : M)
    (hS : Fintype.card (OPK × CTHead → Bool) ≤ 2 ^ S) (side : Bool) :
    saltedGroupSigAnonRealGame (Salt := Unit) spec mskGen oskGen side
      (unsaltedGroupSigAnonTableAdversary spec hk m0 hS) = PMF.pure side := by
  have hbody (H : SaltedGroupSigDomain Unit OPK Rnd MPK CTHead M Com kLen → BitString kLen)
      (msk : MSK) (osk : OSK) (r : Rnd) :
      ProbComp.eval ((saltedGroupSigAnonRealBody spec side
        ((unsaltedGroupSigAnonTableAdversary spec hk m0 hS).online
          ((unsaltedGroupSigAnonTableAdversary spec hk m0 hS).preprocess H))
        () msk (spec.opkOf osk) r).run fun d => pure (H d)) = PMF.pure side := by
    have htab : unsaltedAnonBitTable spec hk H (spec.opkOf osk, spec.encHead (spec.opkOf osk) r) =
        H ((), .enc (spec.opkOf osk) r) ⟨0, hk⟩ := by
      classical
      unfold unsaltedAnonBitTable
      have hex : ∃ r' : Rnd, spec.encHead (spec.opkOf osk) r' = spec.encHead (spec.opkOf osk) r :=
        ⟨r, rfl⟩
      rw [dite_eq_left hex]
      have hr : Classical.choose hex = r := by
        have h1 := congrArg (spec.decHead osk) (Classical.choose_spec hex)
        simpa only [spec.decHead_encHead] using h1
      rw [hr]
    have hinv : Function.invFun (tableEmbOf hS) (tableEmbOf hS (unsaltedAnonBitTable spec hk H))
        (spec.opkOf osk, spec.encHead (spec.opkOf osk) r) =
        H ((), .enc (spec.opkOf osk) r) ⟨0, hk⟩ := by
      rw [Function.leftInverse_invFun (tableEmbOf hS).injective, htab]
    simp only [saltedGroupSigAnonRealBody, saltedGroupSigAnonStage2,
      unsaltedGroupSigAnonTableAdversary, run_bind, run_sample, run_pure, run_saltedGroupSigSignM,
      saltedGroupSigSign, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, hinv]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    cases side with
    | false =>
      change PMF.pure (decide ((false ^^ H ((), .enc (spec.opkOf osk) r) ⟨0, hk⟩) ≠
        H ((), .enc (spec.opkOf osk) r) ⟨0, hk⟩)) = PMF.pure false
      simp
    | true =>
      change PMF.pure (decide ((true ^^ H ((), .enc (spec.opkOf osk) r) ⟨0, hk⟩) ≠
        H ((), .enc (spec.opkOf osk) r) ⟨0, hk⟩)) = PMF.pure true
      simp
  simp only [saltedGroupSigAnonRealGame, airomGame, saltedGroupSigAnonRealExperiment, run_bind,
    run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun H _ =>
    (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun a _ => ?_).trans
      (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  cases a
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun msk _ =>
    (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun osk _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun r _ =>
        hbody H msk osk r).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
    (PMF.bind_const _ _)

private theorem uniform_bitString_bit_ne_half (hk : 0 < kLen) (b : Bool) :
    (((PMF.uniformOfFintype (BitString kLen)).bind fun u =>
      PMF.pure (decide (u ⟨0, hk⟩ ≠ b))) true).toReal = 1 / 2 := by
  let ν : Game := (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
    PMF.pure (decide (u ⟨0, hk⟩ ≠ b))
  have hsym : ν true = ν false := by
    let e : BitString kLen := fun _ => true
    have hshift := Probability.PMF.uniformOfFintype_bind_add_left e
      (fun u => PMF.pure (decide (u ⟨0, hk⟩ ≠ b)))
    change ((PMF.uniformOfFintype (BitString kLen)).bind _) true = _
    rw [← hshift, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun u => congrArg _ ?_
    have hbit : decide ((e + u) ⟨0, hk⟩ ≠ b) = !(decide (u ⟨0, hk⟩ ≠ b)) := by
      change decide ((true ^^ u ⟨0, hk⟩) ≠ b) = !(decide (u ⟨0, hk⟩ ≠ b))
      cases u ⟨0, hk⟩ with
      | false =>
        cases b with
        | false => rfl
        | true => rfl
      | true =>
        cases b with
        | false => rfl
        | true => rfl
    rw [hbit]
    cases decide (u ⟨0, hk⟩ ≠ b) with
    | false => simp
    | true => simp
  have hsum : (ν true).toReal + (ν false).toReal = 1 := by
    have h1 : ν true + ν false = 1 := by
      simpa only [tsum_fintype, Fintype.sum_bool] using ν.tsum_coe
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  rw [hsym] at hsum
  linarith [congrArg ENNReal.toReal hsym]

private theorem unsaltedAnon_ideal_eq_half
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (hk : 0 < kLen) (m0 : M)
    (hS : Fintype.card (OPK × CTHead → Bool) ≤ 2 ^ S) :
    (Game.succProbability (saltedGroupSigAnonIdealGame (Salt := Unit) spec mskGen oskGen
      (unsaltedGroupSigAnonTableAdversary spec hk m0 hS)) : ℝ) = 1 / 2 := by
  have hbody (H : SaltedGroupSigDomain Unit OPK Rnd MPK CTHead M Com kLen → BitString kLen)
      (msk : MSK) (osk : OSK) (r : Rnd) :
      (ProbComp.eval ((saltedGroupSigAnonIdealBody spec
        ((unsaltedGroupSigAnonTableAdversary spec hk m0 hS).online
          ((unsaltedGroupSigAnonTableAdversary spec hk m0 hS).preprocess H))
        () msk (spec.opkOf osk) (spec.encHead (spec.opkOf osk) r)).run
          fun d => pure (H d)) true).toReal = 1 / 2 := by
    let padBit := Function.invFun (tableEmbOf hS)
      (tableEmbOf hS (unsaltedAnonBitTable spec hk H))
      (spec.opkOf osk, spec.encHead (spec.opkOf osk) r)
    have heval : ProbComp.eval ((saltedGroupSigAnonIdealBody spec
        ((unsaltedGroupSigAnonTableAdversary spec hk m0 hS).online
          ((unsaltedGroupSigAnonTableAdversary spec hk m0 hS).preprocess H))
        () msk (spec.opkOf osk) (spec.encHead (spec.opkOf osk) r)).run
          fun d => pure (H d)) =
        (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
          PMF.pure (decide (u ⟨0, hk⟩ ≠ padBit)) := by
      simp only [saltedGroupSigAnonIdealBody, saltedGroupSigAnonStage2,
        unsaltedGroupSigAnonTableAdversary, simulate_pure, run_bind, run_sample,
        run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      refine congrArg (PMF.bind _) (funext fun u => ?_)
      refine (Probability.PMF.bind_congr_on_support _ _
        (fun _ => PMF.pure (decide (u ⟨0, hk⟩ ≠ padBit))) fun c _ =>
        (Probability.PMF.bind_congr_on_support _ _
          (fun _ => PMF.pure (decide (u ⟨0, hk⟩ ≠ padBit))) fun _ _ => rfl).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    rw [heval]
    exact uniform_bitString_bit_ne_half hk padBit
  have henn (H : SaltedGroupSigDomain Unit OPK Rnd MPK CTHead M Com kLen → BitString kLen)
      (msk : MSK) (osk : OSK) (r : Rnd) :
      ProbComp.eval ((saltedGroupSigAnonIdealBody spec
        ((unsaltedGroupSigAnonTableAdversary spec hk m0 hS).online
          ((unsaltedGroupSigAnonTableAdversary spec hk m0 hS).preprocess H))
        () msk (spec.opkOf osk) (spec.encHead (spec.opkOf osk) r)).run
          fun d => pure (H d)) true = ENNReal.ofReal (1 / 2) := by
    rw [← hbody H msk osk r, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have htrue : saltedGroupSigAnonIdealGame (Salt := Unit) spec mskGen oskGen
      (unsaltedGroupSigAnonTableAdversary spec hk m0 hS) true = ENNReal.ofReal (1 / 2) := by
    simp only [saltedGroupSigAnonIdealGame, airomGame, saltedGroupSigAnonIdealExperiment,
      run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    simp_rw [henn, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, htrue, ENNReal.toReal_ofReal (by norm_num)]

/-- **Unsalted Signer-Anonymity Left-vs-Right Fixed-Advice Break.** Whenever `0 < kLen` and
`|OPK x CTHead -> Bool| <= 2 ^ S`, the zero-RO-query adversary `unsaltedGroupSigAnonTableAdversary`
breaks unsalted (`Salt = Unit`) Left-vs-Right signer-anonymity with exact advantage `1`. -/
public theorem advantage_unsaltedGroupSigAnonLR_eq
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (hk : 0 < kLen) (m0 : M)
    (hS : Fintype.card (OPK × CTHead → Bool) ≤ 2 ^ S) :
    (Game.advantage
      (saltedGroupSigAnonRealGame (Salt := Unit) spec mskGen oskGen false
        (unsaltedGroupSigAnonTableAdversary spec hk m0 hS))
      (saltedGroupSigAnonRealGame (Salt := Unit) spec mskGen oskGen true
        (unsaltedGroupSigAnonTableAdversary spec hk m0 hS)) : ℝ) = 1 := by
  rw [Game.coe_advantage, unsaltedAnon_real_eq spec mskGen oskGen hk m0 hS false,
    unsaltedAnon_real_eq spec mskGen oskGen hk m0 hS true]
  simp [Game.coe_succProbability]

/-- **Unsalted Signer-Anonymity Real-vs-Ideal Fixed-Advice Break.** Whenever `0 < kLen` and
`|OPK x CTHead -> Bool| <= 2 ^ S`, the zero-RO-query adversary `unsaltedGroupSigAnonTableAdversary`
breaks unsalted (`Salt = Unit`) Real-vs-Ideal signer-anonymity with exact advantage `1 / 2`. -/
public theorem advantage_unsaltedGroupSigAnonRealIdeal_eq
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (hk : 0 < kLen) (m0 : M)
    (hS : Fintype.card (OPK × CTHead → Bool) ≤ 2 ^ S) (side : Bool) :
    (Game.advantage
      (saltedGroupSigAnonRealGame (Salt := Unit) spec mskGen oskGen side
        (unsaltedGroupSigAnonTableAdversary spec hk m0 hS))
      (saltedGroupSigAnonIdealGame (Salt := Unit) spec mskGen oskGen
        (unsaltedGroupSigAnonTableAdversary spec hk m0 hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_advantage, unsaltedAnon_real_eq spec mskGen oskGen hk m0 hS side,
    unsaltedAnon_ideal_eq_half spec mskGen oskGen hk m0 hS]
  cases side with
  | false => norm_num [Game.coe_succProbability]
  | true => norm_num [Game.coe_succProbability]

end UnsaltedAnonBounds

/-! ### Unsalted Zero-RO-Query Traceability Attack -/

private noncomputable def unsaltedTraceTable (rLen kLen : ℕ)
    (H : SaltedGroupSigDomain Unit Bool (BitString rLen) Bool (BitString rLen) Bool
      (BitString kLen) kLen → BitString kLen) : Bool → BitString kLen :=
  let ct₀ : OpenerCiphertext (BitString rLen) kLen := ⟨0, 0⟩
  fun mpk => H ((), .sig mpk ct₀ false 0)

/-- Zero-RO-query preprocessing adversary against traceability of the unsalted (`Salt = Unit`)
`bitStringGroupSigSpec rLen kLen` whenever `|Bool -> BitString kLen| <= 2 ^ S`. Offline it stores
`mpk |-> H((), .sig mpk (0, 0) false 0)`, and online it outputs that response directly as a valid
forgery without making any signing, corruption, or random-oracle queries. -/
public noncomputable def unsaltedGroupSigTraceTableAdversary {rLen kLen S : ℕ}
    (hS : Fintype.card (Bool → BitString kLen) ≤ 2 ^ S) :
    SaltedGroupSigTraceAdversary Unit Bool Bool Bool (BitString kLen) (BitString rLen)
      (BitString rLen) Bool (BitString kLen) (BitString kLen) Unit kLen S where
  preprocess H := tableEmbOf hS (unsaltedTraceTable rLen kLen H)
  online σ inp :=
    let (_, mpk, _, _) := inp
    let ct₀ : OpenerCiphertext (BitString rLen) kLen := ⟨0, 0⟩
    pure (.forge false ⟨ct₀, 0, Function.invFun (tableEmbOf hS) σ mpk⟩)

/-- `unsaltedGroupSigTraceTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedGroupSigTraceTableAdversary {rLen kLen S : ℕ}
    (hS : Fintype.card (Bool → BitString kLen) ≤ 2 ^ S) :
    (unsaltedGroupSigTraceTableAdversary (rLen := rLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => by
    dsimp only [unsaltedGroupSigTraceTableAdversary]
    exact OracleComp.IsCostBounded.pure _ 0

/-- **Unsalted Traceability Fixed-Advice Break.** Whenever `|Bool -> BitString kLen| <= 2 ^ S`,
`unsaltedGroupSigTraceTableAdversary` wins adaptive traceability on unsalted (`Salt = Unit`)
`bitStringGroupSigSpec rLen kLen` with exact probability `1` at `0` RO queries for every `q`. -/
public theorem succProbability_unsaltedGroupSigTraceTableAdversary_eq {rLen kLen S : ℕ}
    (mskGen oskGen : ProbComp Bool) (q : ℕ)
    (hS : Fintype.card (Bool → BitString kLen) ≤ 2 ^ S) :
    (Game.succProbability (saltedGroupSigTraceGame (Salt := Unit)
      (bitStringGroupSigSpec rLen kLen) mskGen oskGen q
      (unsaltedGroupSigTraceTableAdversary (rLen := rLen) hS)) : ℝ) = 1 := by
  have hloop (H : SaltedGroupSigDomain Unit Bool (BitString rLen) Bool (BitString rLen) Bool
      (BitString kLen) kLen → BitString kLen) (msk osk : Bool) :
      ProbComp.eval ((saltedGroupSigTraceLoop (bitStringGroupSigSpec rLen kLen) () msk osk
        ((unsaltedGroupSigTraceTableAdversary (rLen := rLen) hS).online
          ((unsaltedGroupSigTraceTableAdversary (rLen := rLen) hS).preprocess H))
        q [] [] none).run fun d => pure (H d)) = PMF.pure true := by
    have hinv : Function.invFun (tableEmbOf hS)
        (tableEmbOf hS (unsaltedTraceTable rLen kLen H)) msk =
        H ((), .sig msk ⟨0, 0⟩ false 0) := by
      rw [Function.leftInverse_invFun (tableEmbOf hS).injective]
      rfl
    unfold saltedGroupSigTraceLoop
    simp only [unsaltedGroupSigTraceTableAdversary, saltedGroupSigTraceCheckM,
      saltedGroupSigVerifyM, bitStringGroupSigSpec, id_eq, run_bind, run_pure, run_query,
      pure_bind, hinv, zero_add, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil, not_false_eq_true, and_self]
    cases osk with
    | false => simp [run_map, run_query, ProbComp.eval_pure]
    | true => simp [BitString.add_self, run_map, run_query, ProbComp.eval_pure]
  have hgame : saltedGroupSigTraceGame (Salt := Unit) (bitStringGroupSigSpec rLen kLen)
      mskGen oskGen q (unsaltedGroupSigTraceTableAdversary (rLen := rLen) hS) = PMF.pure true := by
    simp only [saltedGroupSigTraceGame, airomGame, saltedGroupSigTraceExperiment, run_bind,
      run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun msk _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun osk _ =>
        hloop H msk osk).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  simp [hgame, Game.coe_succProbability]

end Cslib.Crypto.AIROM
