/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Bounds
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.EncLen

/-!
# Outgoing Request-Cost Bounds for `hComMulSimWord`

Proves the per-activation outgoing `WordInterface.requestCost` bound `isCostBounded_simHandleWord`
for `hComMulSimWord` (`HComMulSimWord.Core`, #1212) over `hcomMulIdealNetPort`, reusing the slot
and wire-length lemmas from `HComMulSimWord.Bounds`. Because `reqGet` filters `MulSpec` entries by
`MulSpec.inBounds c`, the cost bound depends only on the incoming query length and
`slotBits (cap κ) κ`, not on the current simulator state or untruncated oracle replies.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.isCostBounded_simHandleWord`: outgoing
  `WordInterface.requestCost` bound for `simHandleWord` over `hcomMulIdealNetPort`.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model; no equivalence with
[Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Turing.MultiTapeTM Cslib.BitString

/-! ### Outgoing ideal-network request-cost bounds -/

private abbrev idealCost := (WordInterface.net hcomMulIdealNetPort).requestCost

private theorem cost_sample {α : Type} (p : ProbComp α) :
    (ProbOracleComp.sample (spec := HComMulIdealNetSpec) p).IsCostBounded idealCost 0 := by
  induction p with
  | pure a => exact .pure a 0
  | liftBind k cont ih =>
    exact OracleComp.IsCostBounded.liftBind (Sum.inl k) _ 0 ih

private theorem cost_sampleOrPure (K : ℕ) (o : Option (List Bool)) :
    (sampleOrPure K o).IsCostBounded idealCost 0 := by
  cases o with
  | some bs => exact .pure bs 0
  | none => exact cost_sample (uniformBits K)

private theorem cost_ite {α : Type} {P : Prop} [Decidable P]
    {a b : ProbOracleComp HComMulIdealNetSpec α} {B : ℕ}
    (ha : P → a.IsCostBounded idealCost B) (hb : ¬ P → b.IsCostBounded idealCost B) :
    (if P then a else b).IsCostBounded idealCost B := by
  by_cases h : P
  · rw [ite_eq_left h]
    exact ha h
  · rw [ite_eq_right h]
    exact hb h

private theorem cost_bind_pure {α β : Type} {p : ProbOracleComp HComMulIdealNetSpec α}
    {f : α → β} {B : ℕ} (hp : p.IsCostBounded idealCost B) :
    (p >>= fun a => pure (f a)).IsCostBounded idealCost B :=
  (hp.bind (m := 0) fun _ => .pure _ 0).mono (by omega)

private theorem cost_qIdealParty (i : Fin 2) (x : HComMulInput) :
    (qIdealParty i x).IsCostBounded idealCost ((encHComMulInput x).length + 6) := by
  have hi := length_fin2_le i
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl (i, x))) _ 0 fun r => by
    cases r <;> exact .pure _ 0).mono ?_
  change 0 + ((false :: encProd (encFinEnum (Fin 2)) encHComMulInput (i, x)).length + 1) ≤ _
  enc_len [hi]

private theorem cost_qIdealBack (bq : HComMulBackdoor) :
    (qIdealBack bq).IsCostBounded idealCost ((encHComMulBackdoor bq).length + 2) := by
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr bq)) _ 0 fun r => by
    cases r <;> exact .pure _ 0).mono ?_
  change 0 + ((true :: encHComMulBackdoor bq).length + 1) ≤ _
  simp only [List.length_cons, Nat.zero_add]
  omega

private theorem cost_qIdealHComBack (bq : HComAndBackdoor) :
    (qIdealHComBack bq).IsCostBounded idealCost ((encHComAndBackdoor bq).length + 3) := by
  refine ((cost_qIdealBack (.hcomAnd bq)).bind (m := 0) fun r => by
    cases r <;> exact .pure _ 0).mono ?_
  rw [encHComMulBackdoor_apply]
  enc_len [encHComMulBackdoor_toSum]

private theorem cost_qCommit_le {c κ id : ℕ} (p : Fin 2) (hid : id < c) :
    (qIdealHComBack (.hcom ⟨p, .queryCommit id⟩)).IsCostBounded idealCost (slotBits c κ + 12) := by
  have hp := length_fin2_le p
  have hL := length_lt_c_le_slotBits (κ := κ) hid
  refine (cost_qIdealHComBack _).mono ?_
  rw [encHComAndBackdoor_apply]
  enc_len [encHComAndBackdoor_toSum, encHCom2Backdoor_apply, encHCom2BackdoorFields,
    encHComBackdoor_apply, encHComBackdoor_toSum, hp, hL]

private theorem cost_queryMul_le {c κ mId : ℕ} (hm : mId < c) :
    (qIdealBack (.queryMul mId)).IsCostBounded idealCost (2 * slotBits c κ + 12) := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  refine (cost_qIdealBack _).mono ?_
  rw [encHComMulBackdoor_apply]
  enc_len [encHComMulBackdoor_toSum, hmL]

private theorem cost_computeMul_le {c κ mId : ℕ} (hm : mId < c) (b : Bool) :
    (qIdealBack (.computeMul mId b)).IsCostBounded idealCost (2 * slotBits c κ + 12) := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  have hb := length_bool b
  refine (cost_qIdealBack _).mono ?_
  rw [encHComMulBackdoor_apply]
  enc_len [encHComMulBackdoor_toSum, hmL, hb]

private theorem cost_commitMulOut_le {c κ mId : ℕ} (hm : mId < c) (p : Fin 2) :
    (qIdealBack (.commitMulOut mId p)).IsCostBounded idealCost (2 * slotBits c κ + 12) := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  have hp := length_fin2_le p
  refine (cost_qIdealBack _).mono ?_
  rw [encHComMulBackdoor_apply]
  enc_len [encHComMulBackdoor_toSum, hmL, hp]

private theorem cost_deliverMul_pure {β : Type} {c κ mId : ℕ} (hm : mId < c) (p : Fin 2) (v : β) :
    (qIdealBack (.deliverMul mId p) >>= fun _ => pure v).IsCostBounded idealCost
      (64 * (slotBits c κ + 1)) := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  have hp := length_fin2_le p
  refine cost_bind_pure ((cost_qIdealBack _).mono ?_)
  rw [encHComMulBackdoor_apply]
  enc_len [encHComMulBackdoor_toSum, hmL, hp]

private theorem cost_abortMul_pure {β : Type} {c κ mId B : ℕ} (hm : mId < c) (p : Fin 2)
    (v : β) (hB : 2 * slotBits c κ + 12 ≤ B) :
    (qIdealBack (.abortMul mId p) >>= fun _ => pure v).IsCostBounded idealCost B := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  have hp := length_fin2_le p
  refine cost_bind_pure ((cost_qIdealBack _).mono ?_)
  rw [encHComMulBackdoor_apply]
  enc_len [encHComMulBackdoor_toSum, hmL, hp, hB]

private theorem cost_reqMul_le {c κ mId : ℕ} {sp : MulSpec} (p : Fin 2)
    (hm : mId < c) (hsp : sp.inBounds c = true) :
    (qIdealParty p (.reqMul mId sp)).IsCostBounded idealCost (9 * slotBits c κ + 24) := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  have hspL := length_encMulSpec_of_inBounds (κ := κ) hsp
  refine (cost_qIdealParty _ _).mono ?_
  rw [encHComMulInput_apply]
  enc_len [encHComMulInput_toSum, hmL, hspL]

private theorem cost_sub0Party (c κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    (s : HComMulSimWordState) :
    (simSub0PartyWord c C i x s).IsCostBounded idealCost
      (((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length + 64 * (slotBits c κ + 1)) := by
  have hx : (encHComAndInput x).length ≤
      ((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length := by
    change _ ≤ (false :: encProd (encFinEnum (Fin 2)) encHComAndInput (i, x)).length
    enc_len
  have hfwd (x' : HComMulInput) (hle : (encHComMulInput x').length ≤
      (encHComAndInput x).length + 1) :
      (qIdealParty i x').IsCostBounded idealCost
        (((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length + 64 * (slotBits c κ + 1)) :=
    (cost_qIdealParty i x').mono (by omega)
  dsimp only [simSub0PartyWord]
  refine cost_ite (fun _ => .pure _ _) fun _ => ?_
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ _ | queryCommit _ | queryOpen _ =>
    refine cost_ite (fun _ => cost_bind_pure (hfwd _ ?_)) (fun _ => .pure _ _)
    rw [encHComMulInput_apply, encHComAndInput_apply]
    enc_len [encHComMulInput_toSum, encHComAndInput_toSum]
  | queryAnd _ _ idD =>
    refine cost_ite (fun hg1 => ?_) (fun _ => .pure _ _)
    refine cost_ite (fun _ => cost_bind_pure (hfwd _ ?_)) (fun _ => ?_)
    · rw [encHComMulInput_apply, encHComAndInput_apply]
      enc_len [encHComMulInput_toSum, encHComAndInput_toSum]
    · have hD : idD < c := by simp_all
      have hDL := length_lt_c_le_slotBits (κ := κ) hD
      have hp := length_fin2_le (1 - i)
      refine ((cost_qIdealHComBack (.queryAnd (1 - i) idD)).bind (m := 0) fun _ =>
        cost_ite (fun _ => .pure _ 0) (fun _ => .pure _ 0)).mono ?_
      rw [encHComAndBackdoor_apply]
      enc_len [encHComAndBackdoor_toSum, hp, hDL]

private theorem cost_sub0Back (c κ : ℕ) (C : Finset (Fin 2)) (bq : HComAndBackdoor)
    (s : HComMulSimWordState) :
    (simSub0BackWord c C bq s).IsCostBounded idealCost
      (((hcomMulSubRoutedNetPort 0).query (.inr bq)).length + 64 * (slotBits c κ + 1)) := by
  have hbq : (encHComAndBackdoor bq).length ≤
      ((hcomMulSubRoutedNetPort 0).query (.inr bq)).length := by
    change _ ≤ (true :: encHComAndBackdoor bq).length
    simp
  have hB1 : (qIdealHComBack bq).IsCostBounded idealCost
      (((hcomMulSubRoutedNetPort 0).query (.inr bq)).length + 64 * (slotBits c κ + 1)) :=
    (cost_qIdealHComBack bq).mono (by omega)
  have hB2 : (qIdealBack (.hcomAnd bq)).IsCostBounded idealCost
      (((hcomMulSubRoutedNetPort 0).query (.inr bq)).length + 64 * (slotBits c κ + 1)) := by
    refine (cost_qIdealBack _).mono ?_
    rw [encHComMulBackdoor_apply]
    enc_len [encHComMulBackdoor_toSum, hbq]
  rcases bq with ⟨_, cmd⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · cases cmd with
    | queryCommit _ | queryOpen _ =>
      exact cost_ite (fun _ => cost_bind_pure hB1) (fun _ => .pure _ _)
    | deliverCommit _ | deliverOpen _ =>
      exact cost_ite (fun _ => cost_bind_pure hB2) (fun _ => .pure _ _)
    | abort => exact cost_bind_pure hB2
  · exact cost_ite (fun _ => cost_bind_pure hB1) (fun _ => .pure _ _)
  · exact cost_ite (fun _ => cost_bind_pure hB2) (fun _ => .pure _ _)
  · exact cost_ite (fun _ => cost_bind_pure hB2) (fun _ => .pure _ _)

private theorem cost_sub1 (c κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (s : HComMulSimWordState) :
    (simSub1Word c κ C subQ s).IsCostBounded idealCost 0 := by
  rcases subQ with ⟨i, x⟩ | bq
  · exact cost_ite (fun _ => .pure _ 0) (fun _ => .pure _ 0)
  · dsimp only [simSub1Word, simSub1BackWord]
    refine cost_ite (fun _ => ?_) (fun _ => .pure _ 0)
    cases s.ot.choice.lookup bq.ssid with
    | none => exact .pure _ 0
    | some _ =>
      exact (cost_sample unifBool).bind fun _ =>
        (cost_sampleOrPure _ _).bind fun _ =>
          (cost_sampleOrPure _ _).bind fun _ => .pure _ 0

private theorem cost_commitU (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) :
    (simCommitUWord c κ C mId s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simCommitUWord]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  have hm : mId < c := by simp_all
  cases hr : reqGet c s.p0.req mId <;> cases s.p0.beaverD.lookup mId <;> dsimp only
  case some.some sp d =>
    have hsp := reqGet_inBounds hr
    obtain ⟨-, -, hU, -⟩ := mulSpec_bounds hsp
    refine ((cost_qCommit_le (κ := κ) 0 hU).bind
      (m := 13 * slotBits c κ + 48) fun _ => ?_).mono (by omega)
    refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
    cases classifyOpen (s.hcom.stepInput 0 (.queryOpen (linE c κ mId sp.idB))).1 with
    | waiting => exact .pure _ _
    | aborted => exact cost_abortMul_pure (κ := κ) hm 0 _ (by omega)
    | opened e =>
      refine cost_ite (fun _ => ?_) (fun _ => ?_)
      · exact ((cost_reqMul_le (κ := κ) 1 hm hsp).bind fun _ =>
          (cost_computeMul_le (κ := κ) hm _).bind fun _ =>
            (cost_commitMulOut_le (κ := κ) hm 0).bind fun _ => .pure _ 0).mono (by omega)
      · exact ((cost_computeMul_le (κ := κ) hm false).bind fun _ =>
          (cost_commitMulOut_le (κ := κ) hm 0).bind fun _ => .pure _ 0).mono (by omega)
  all_goals exact .pure _ _

private theorem cost_commitV (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) :
    (simCommitVWord c κ C mId s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simCommitVWord]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  have hm : mId < c := by simp_all
  cases hr : reqGet c s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;> dsimp only
  case some.some sp e =>
    have hsp := reqGet_inBounds hr
    obtain ⟨-, -, -, hV⟩ := mulSpec_bounds hsp
    refine ((cost_qCommit_le (κ := κ) 1 hV).bind
      (m := 13 * slotBits c κ + 48) fun _ => ?_).mono (by omega)
    refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
    cases classifyOpen (s.hcom.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1 with
    | waiting => exact .pure _ _
    | aborted => exact cost_abortMul_pure (κ := κ) hm 1 _ (by omega)
    | opened d =>
      refine cost_ite (fun _ => ?_) (fun _ => ?_)
      · exact ((cost_reqMul_le (κ := κ) 0 hm hsp).bind fun _ =>
          (cost_computeMul_le (κ := κ) hm _).bind fun _ =>
            (cost_commitMulOut_le (κ := κ) hm 1).bind fun _ => .pure _ 0).mono (by omega)
      · exact ((cost_computeMul_le (κ := κ) hm false).bind fun _ =>
          (cost_commitMulOut_le (κ := κ) hm 1).bind fun _ => .pure _ 0).mono (by omega)
  all_goals exact .pure _ _

private theorem cost_initR (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    (simInitRWord c κ C mId s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simInitRWord]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  exact ((cost_queryMul_le (κ := κ) (by simp_all : mId < c)).bind (m := 0) fun r => by
    cases extractMulReq r 0 with
    | none => exact .pure _ 0
    | some _ => exact cost_ite (fun _ => .pure _ 0) (fun _ => .pure _ 0)).mono (by omega)

private theorem cost_startOT1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    (simStartOT1Word c κ C mId j s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simStartOT1Word]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  exact ((cost_queryMul_le (κ := κ) (by simp_all : mId < c)).bind (m := 0) fun r => by
    cases extractMulReq r 1 with
    | none => exact .pure _ 0
    | some _ => exact cost_ite (fun _ => .pure _ 0) (fun _ => .pure _ 0)).mono (by omega)

private theorem cost_commitOT1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    (simCommitOT1Word c κ C mId j s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simCommitOT1Word]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  cases reqGet c s.p1.req mId with
  | none => exact .pure _ _
  | some sp =>
    dsimp only
    cases classifyOT (mulOTLen κ) (s.ot.recvOut κ ⟨sp, mId, j⟩) with
    | waiting => exact .pure _ _
    | opened b => cases b <;> exact .pure _ _
    | aborted => exact cost_abortMul_pure (κ := κ) (by simp_all : mId < c) 1 _ (by omega)

private theorem cost_check0Com (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    (simCheck0ComWord c κ C mId j s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simCheck0ComWord]
  refine cost_ite (fun _ => cost_ite (fun _ => cost_ite (fun _ => ?_)
    (fun _ => .pure _ _)) (fun _ => .pure _ _)) (fun _ => .pure _ _)
  cases reqGet c s.p1.req mId with
  | none => exact .pure _ _
  | some _ => exact ((cost_sample _).bind fun _ => .pure _ 0).mono (Nat.zero_le _)

private theorem cost_sendChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    (simSendChal1Word c κ C mId j s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simSendChal1Word]
  refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
  cases s.p1.chal1.lookup (mId, j) with
  | some _ => exact .pure _ _
  | none =>
    refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
    exact ((cost_sample _).bind fun _ => .pure _ 0).mono (Nat.zero_le _)

private theorem cost_respondChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) :
    (simRespondChal1Word c κ C mId j es s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simRespondChal1Word]
  refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
  cases reqGet c s.p0.req mId with
  | none => exact .pure _ _
  | some _ =>
    exact ((cost_sample _).bind fun _ =>
      (cost_sampleOrPure _ _).bind fun _ => .pure _ 0).mono (Nat.zero_le _)

private theorem cost_verifyChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    (simVerifyChal1Word c κ C mId j s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simVerifyChal1Word]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
    cases s.p1.chal1.lookup (mId, j) <;> dsimp only
  case some.some.some ch vs es' =>
    cases check1Outcome c κ C mId j ch vs es' s.hcom with
    | waiting | opened _ => exact .pure _ _
    | aborted => exact cost_abortMul_pure (κ := κ) (by simp_all : mId < c) 1 _ (by omega)
  all_goals exact .pure _ _

private theorem cost_sendChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    (simSendChal2Word c κ C mId j s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simSendChal2Word]
  refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
  cases s.p0.chal2.lookup (mId, j) with
  | some _ => exact .pure _ _
  | none =>
    refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
    cases reqGet c s.p0.req mId with
    | none => exact .pure _ _
    | some _ =>
      refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
      exact ((cost_sample _).bind fun _ => (cost_sample _).bind fun _ =>
        (cost_sampleOrPure _ _).bind fun _ => .pure _ 0).mono (Nat.zero_le _)

private theorem cost_respondChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) :
    (simRespondChal2Word c κ C mId j es s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simRespondChal2Word]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;> dsimp only
  case some.some ch vs =>
    cases (check2Outcome c κ C mId j ch vs es s.hcom).1 with
    | waiting | opened _ => exact .pure _ _
    | aborted => exact cost_abortMul_pure (κ := κ) (by simp_all : mId < c) 1 _ (by omega)
  all_goals exact .pure _ _

private theorem cost_verifyChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    (simVerifyChal2Word c κ C mId j s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simVerifyChal2Word]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  cases s.chal2Data.lookup (mId, j) with
  | none => exact .pure _ _
  | some tr =>
    dsimp only
    cases verifyB2SimWord c κ mId j tr (mulCheckReps κ) s.hcom with
    | waiting | passed _ => exact .pure _ _
    | failed => exact cost_abortMul_pure (κ := κ) (by simp_all : mId < c) 0 _ (by omega)

private theorem cost_openD (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    (simOpenDWord c κ C mId s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simOpenDWord]
  refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
  cases hr : reqGet c s.p0.req mId with
  | none => exact .pure _ _
  | some sp =>
    exact ((cost_qCommit_le (κ := κ) 0 (mulSpec_bounds (reqGet_inBounds hr)).1).bind
      (m := 0) fun _ => cost_ite
        (fun _ => (cost_sample _).bind fun _ => .pure _ 0)
        (fun _ => .pure _ 0)).mono (by omega)

private theorem cost_openE (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    (simOpenEWord c κ C mId s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simOpenEWord]
  refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
  cases hr : reqGet c s.p1.req mId with
  | none => exact .pure _ _
  | some sp =>
    exact ((cost_qCommit_le (κ := κ) 1 (mulSpec_bounds (reqGet_inBounds hr)).2.1).bind
      (m := 0) fun _ => cost_ite
        (fun _ => (cost_sample _).bind fun _ => .pure _ 0)
        (fun _ => .pure _ 0)).mono (by omega)

private theorem cost_finish0 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    (simFinish0Word c κ C mId s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simFinish0Word]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  have hm : mId < c := by simp_all
  cases reqGet c s.p0.req mId <;> cases s.p0.beaverD.lookup mId <;>
    cases s.p0.beaverU.lookup mId <;> dsimp only
  case some.some.some sp d _ =>
    cases classifyOpen (s.hcom.stepInput 0 (.queryOpen (linCheckV c κ mId sp.idV d))).1 with
    | waiting => exact .pure _ _
    | aborted => exact cost_abortMul_pure (κ := κ) hm 0 _ (by omega)
    | opened b =>
      cases b with
      | false => exact cost_deliverMul_pure hm 0 _
      | true => exact cost_abortMul_pure (κ := κ) hm 0 _ (by omega)
  all_goals exact .pure _ _

private theorem cost_finish1 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    (simFinish1Word c κ C mId s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simFinish1Word]
  refine cost_ite (fun hg => ?_) (fun _ => .pure _ _)
  have hm : mId < c := by simp_all
  cases reqGet c s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;>
    cases s.p1.beaverV.lookup mId <;> dsimp only
  case some.some.some sp e _ =>
    cases finish1Poll
        (classifyOpen (s.hcom.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1)
        (classifyOpen (s.hcom.stepInput 1 (.queryOpen (linCheckU c κ mId sp.idU e))).1) e with
    | waiting => exact .pure _ _
    | opened _ => exact cost_deliverMul_pure hm 1 _
    | aborted => exact cost_abortMul_pure (κ := κ) hm 1 _ (by omega)
  all_goals exact .pure _ _

private theorem cost_abortParty (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (p : Fin 2)
    (s : HComMulSimWordState) :
    (simAbortPartyWord c C mId p s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  dsimp only [simAbortPartyWord]
  refine cost_ite
    (fun _ => cost_ite
      (fun hg => cost_abortMul_pure (κ := κ) (by simp_all : mId < c) 0 _ (by omega))
      (fun _ => .pure _ _))
    (fun _ => cost_ite
      (fun hg => cost_abortMul_pure (κ := κ) (by simp_all : mId < c) 1 _ (by omega))
      (fun _ => .pure _ _))

private theorem cost_simNetWord (c κ : ℕ) (C : Finset (Fin 2)) (nq : MulNetQ)
    (s : HComMulSimWordState) :
    (simNetWord c κ C nq s).IsCostBounded idealCost (64 * (slotBits c κ + 1)) := by
  cases nq with
  | initR m => exact cost_initR c κ C m s
  | startOT0 _ _ => exact .pure _ _
  | startOT1 m j => exact cost_startOT1 c κ C m j s
  | commitOT1 m j => exact cost_commitOT1 c κ C m j s
  | check0Com m j => exact cost_check0Com c κ C m j s
  | sendChal1 m j => exact cost_sendChal1 c κ C m j s
  | respondChal1 m j es => exact cost_respondChal1 c κ C m j es s
  | verifyChal1 m j => exact cost_verifyChal1 c κ C m j s
  | sendChal2 m j => exact cost_sendChal2 c κ C m j s
  | respondChal2 m j es => exact cost_respondChal2 c κ C m j es s
  | verifyChal2 m j => exact cost_verifyChal2 c κ C m j s
  | openD m => exact cost_openD c κ C m s
  | openE m => exact cost_openE c κ C m s
  | commitU m => exact cost_commitU c κ C m s
  | commitV m => exact cost_commitV c κ C m s
  | finish0 m => exact cost_finish0 c κ C m s
  | finish1 m => exact cost_finish1 c κ C m s
  | abortParty m p => exact cost_abortParty c κ C m p s

/-- Outgoing `WordInterface.requestCost` bound for one activation of `simHandleWord` over
`hcomMulIdealNetPort`, independent of the current state and of untruncated oracle replies. -/
theorem isCostBounded_simHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (s : HComMulSimWordState) :
    OracleComp.IsCostBounded (WordInterface.net hcomMulIdealNetPort).requestCost
      (simHandleWord cap κ C q s)
      ((hcomMulRealNetPort.query q).length + 64 * (slotBits (cap κ) κ + 1)) := by
  match q with
  | .inl _ => exact .pure _ _
  | .inr (.outer nq) =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((cost_simNetWord (cap κ) κ C nq s).mono (Nat.le_add_left _ _))
  | .inr (.sub 0 subQ) =>
    have hq := length_realQuery_sub_ge 0 subQ
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    rcases subQ with ⟨i, x⟩ | bq
    · exact (cost_sub0Party (cap κ) κ C i x s).mono (by omega)
    · exact (cost_sub0Back (cap κ) κ C bq s).mono (by omega)
  | .inr (.sub 1 subQ) =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((cost_sub1 (cap κ) κ C subQ s).mono (Nat.zero_le _))

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end
