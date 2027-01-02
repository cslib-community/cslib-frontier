/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonHelpers
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Per-Tuple Signer-Anonymity Coupling for Salted Group Signatures

This internal helper module establishes the unfixed-opener real-vs-ideal signer-anonymity coupling
`adv_unfixed_anon_le` for a fixed `(a, msk, opk, r)` tuple with `(a, .enc opk r) notin O.fixed`.
Using `runWithHitFlag` from `CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonHelpers`, the
proof:

1. Replaces the challenge opener pad with a fresh uniform mask `u` outside the opener-hit event.
2. Reprograms the challenge `.sig` query to an independent random challenge `c` and applies the
   honest-verifier zero-knowledge simulator `spec.hvzk` whenever `u` avoids all fixed and stage-1
   queried masks.
3. Combines upper/lower `runWithHitFlag` sandwiches with the latch-handler union bound to obtain
   `((fixedSaltSigCount a O.fixed + T) / 2 ^ kLen) + Pr[AnonHit]` at factor `1`.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.AIROM
open scoped NNReal ENNReal Probability

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : Type}
  [Fintype ComRnd] [Nonempty ComRnd] {kLen : ℕ}

private noncomputable def honestChalCont
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) (ch : SaltedGroupSigAnonChallenge M kLen)
    (st : State) (u : BitString kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool :=
  let id := if side then ch.id₁ else ch.id₀
  let mpk := spec.mpkOf msk
  let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, u⟩
  ProbOracleComp.sample ($ᵗ ComRnd) >>= fun rho =>
    let com := spec.commit mpk opk id (spec.issue msk id) r rho
    ProbOracleComp.query (a, .sig mpk ct ch.msg com) >>= fun c =>
      let resp := spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c
      saltedGroupSigAnonStage2 B a msk opk st ⟨ct, com, resp⟩

private noncomputable def idealChalCont
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (y : CTHead) (ch : SaltedGroupSigAnonChallenge M kLen)
    (st : State) (u : BitString kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool :=
  let mpk := spec.mpkOf msk
  let ct : OpenerCiphertext CTHead kLen := ⟨y, u⟩
  ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun c =>
    ProbOracleComp.sample (spec.simProof mpk opk ct ch.msg c) >>= fun proof =>
      ProbOracleComp.simulate (overrideHandler (a, .sig mpk ct ch.msg proof.1) c)
        (saltedGroupSigAnonStage2 B a msk opk st ⟨ct, proof.1, proof.2⟩)

private noncomputable def anonFixedPadBody
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) (pad : BitString kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  match ← B (a, msk, opk, none) with
  | .inr b => pure b
  | .inl (ch, st) =>
    honestChalCont spec side B a msk opk r ch st ((if side then ch.id₁ else ch.id₀) + pad)

private noncomputable def anonBlindHonestBody
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  match ← B (a, msk, opk, none) with
  | .inr b => pure b
  | .inl (ch, st) =>
    ProbOracleComp.sample ($ᵗ BitString kLen) >>= honestChalCont spec side B a msk opk r ch st

private theorem run_realBody_update_eq_fixedPad
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (pad : BitString kLen) :
    (saltedGroupSigAnonRealBody spec side B a msk opk r).run
        (fun x => pure (Function.update H₀ (a, .enc opk r) pad x)) =
      (anonFixedPadBody spec side B a msk opk r pad).run
        fun x => pure (Function.update H₀ (a, .enc opk r) pad x) := by
  simp only [saltedGroupSigAnonRealBody, anonFixedPadBody, run_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr b => rfl
  | inl p =>
    rcases p with ⟨ch, st⟩
    simp [honestChalCont, saltedGroupSigSignM]

private theorem bind_eval_hitFlag_fixedPad_eq_blindHonest
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (post : Bool → Bool → Bool) :
    (PMF.uniformOfFintype (BitString kLen)).bind (fun pad =>
        ProbComp.eval ((runWithHitFlag (a, .enc opk r)
          (anonFixedPadBody spec side B a msk opk r pad) false
          fun b h => pure (post b h)).run fun x => pure (H₀ x))) =
      ProbComp.eval ((runWithHitFlag (a, .enc opk r)
        (anonBlindHonestBody spec side B a msk opk r) false
        fun b h => pure (post b h)).run fun x => pure (H₀ x)) := by
  unfold anonFixedPadBody anonBlindHonestBody
  conv_lhs =>
    arg 2
    ext pad
    rw [runWithHitFlag_bind, runWithHitFlag_eq_bind]
  conv_rhs => rw [runWithHitFlag_bind, runWithHitFlag_eq_bind]
  simp only [run_bind, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun vb => ?_)
  rcases vb with ⟨resp, hit1⟩
  cases resp with
  | inr b => simp [PMF.bind_const]
  | inl p =>
    rcases p with ⟨ch, st⟩
    simp only [runWithHitFlag_bind, runWithHitFlag_sample, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    let k (u : BitString kLen) : Game :=
      ProbComp.eval ((runWithHitFlag (a, .enc opk r)
        (honestChalCont spec side B a msk opk r ch st u) hit1
        fun b h => pure (post b h)).run fun x => pure (H₀ x))
    exact Probability.PMF.uniformOfFintype_bind_add_left (if side then ch.id₁ else ch.id₀) k

private theorem cylinderAcc_query_sig_eq_override
    [Fintype Salt] [DecidableEq Salt] [Fintype OPK] [DecidableEq OPK]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype MPK] [DecidableEq MPK]
    [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M]
    [Fintype Com] [DecidableEq Com] {P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (xEnc xSig : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
    (hne : xSig ≠ xEnc) (hxO : xSig ∉ O.fixed)
    {J : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)}
    (hJI : Disjoint J O.fixed) (hxJ : xSig ∉ J)
    (z : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (cont : BitString kLen → ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool)
    (hit1 : Bool) (post : Bool → Bool → Bool) :
    cylinderAcc O.toPMF J z (ProbOracleComp.query xSig >>= fun c =>
        runWithHitFlag xEnc (cont c) hit1 fun b h => pure (post b h)) =
      (Fintype.card (BitString kLen) : ℝ)⁻¹ * ∑ c : BitString kLen,
        cylinderAcc O.toPMF J z (runWithHitFlag xEnc
          (ProbOracleComp.simulate (overrideHandler xSig c) (cont c)) hit1
          fun b h => pure (post b h)) := by
  change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr xSig) >>= _) = _
  rw [cylinderAcc_split_coord O.toPMF z hxJ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Eq.trans (Finset.sum_congr rfl fun H _ => ?_)
    (cylinderAcc_insert_eq_of_neverQueries O hxO c
      (neverQueries_runWithHitFlag (neverQueries_simulate_overrideHandler xSig c _)
        (fun _ _ => NeverQueries.pure _) hit1) hJI hxJ z)
  by_cases hH : ∀ x ∈ insert xSig J, H x = Function.update z xSig c x
  · rw [ite_eq_left hH, ite_eq_left hH, run_runWithHitFlag_simulate_overrideHandler xEnc xSig hne
      c H (by simpa using hH xSig (Finset.mem_insert_self xSig J))]
    rfl
  · rw [ite_eq_right hH, ite_eq_right hH]

private theorem cylinderAcc_blindHonest_goodU_eq
    [Fintype Salt] [DecidableEq Salt] [Fintype OPK] [DecidableEq OPK]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype MPK] [DecidableEq MPK]
    [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M]
    [Fintype Com] [DecidableEq Com] {P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) (ch : SaltedGroupSigAnonChallenge M kLen)
    (st : State) (hit1 : Bool) (post : Bool → Bool → Bool)
    {J : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)}
    (hJI : Disjoint J O.fixed)
    (z : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    {u : BitString kLen}
    (hu : u ∉ badMasks a (spec.mpkOf msk) O.fixed ∪ badMasks a (spec.mpkOf msk) J) :
    cylinderAcc O.toPMF J z (runWithHitFlag (a, .enc opk r)
        (honestChalCont spec side B a msk opk r ch st u) hit1 fun b h => pure (post b h)) =
      cylinderAcc O.toPMF J z (runWithHitFlag (a, .enc opk r)
        (idealChalCont spec B a msk opk (spec.encHead opk r) ch st u) hit1
        fun b h => pure (post b h)) := by
  let mpk := spec.mpkOf msk
  let id := if side then ch.id₁ else ch.id₀
  let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, u⟩
  have hrho (rho : ComRnd) :=
    cylinderAcc_query_sig_eq_override O (a, .enc opk r)
      (a, .sig mpk ct ch.msg (spec.commit mpk opk id (spec.issue msk id) r rho)) (by simp)
      (notMem_of_notMem_badMasks (fun h => hu (Finset.mem_union_left _ h)) ct rfl ch.msg _) hJI
      (notMem_of_notMem_badMasks (fun h => hu (Finset.mem_union_right _ h)) ct rfl ch.msg _) z
      (fun c => saltedGroupSigAnonStage2 B a msk opk st ⟨ct,
        spec.commit mpk opk id (spec.issue msk id) r rho,
        spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c⟩) hit1 post
  simp only [honestChalCont, idealChalCont, runWithHitFlag_bind, runWithHitFlag_sample,
    runWithHitFlag_query_ne (show (a, SaltedGroupSigInput.sig (spec.mpkOf msk) _ _ _) ≠
      (a, SaltedGroupSigInput.enc opk r) by simp)]
  rw [cylinderAcc_sample_unif_eq, show (∑ rho : ComRnd, _) = ∑ rho : ComRnd, _ from
    Finset.sum_congr rfl fun rho _ => hrho rho]
  simp_rw [← Finset.mul_sum]
  rw [mul_left_comm (Fintype.card ComRnd : ℝ)⁻¹, Finset.sum_comm, Finset.mul_sum]
  refine (congrArg ((Fintype.card (BitString kLen) : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun c _ => ?_)).trans (cylinderAcc_sample_unif_eq ..).symm
  let stage2Ovr (proof : Com × Resp) := runWithHitFlag (a, .enc opk r)
    (ProbOracleComp.simulate (overrideHandler (a, .sig mpk ct ch.msg proof.1) c)
      (saltedGroupSigAnonStage2 B a msk opk st ⟨ct, proof.1, proof.2⟩))
    hit1 fun b h => pure (post b h)
  rw [← cylinderAcc_sample_unif_eq O.toPMF J z (fun rho => stage2Ovr
      (spec.commit mpk opk id (spec.issue msk id) r rho,
        spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c)),
    ← cylinderAcc_sample_map O.toPMF J z ($ᵗ ComRnd) (fun rho =>
      (spec.commit mpk opk id (spec.issue msk id) r rho,
        spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c)) stage2Ovr]
  exact cylinderAcc_sample_congr O.toPMF J z
    (spec.hvzk mpk opk id (spec.issue msk id) r ct ch.msg c (spec.issue_valid msk _) rfl) _

private theorem abs_cylinderAcc_challenge_u_le
    [Fintype Salt] [DecidableEq Salt] [Fintype OPK] [DecidableEq OPK]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype MPK] [DecidableEq MPK]
    [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M]
    [Fintype Com] [DecidableEq Com] {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) (ch : SaltedGroupSigAnonChallenge M kLen)
    (st : State) (hit1 : Bool) (post : Bool → Bool → Bool)
    {J : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)}
    (z : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (hJI : Disjoint J O.fixed) (hcard : J.card ≤ T) :
    |cylinderAcc O.toPMF J z (runWithHitFlag (a, .enc opk r)
          (ProbOracleComp.sample ($ᵗ BitString kLen) >>=
            honestChalCont spec side B a msk opk r ch st)
          hit1 fun b h => pure (post b h)) -
      cylinderAcc O.toPMF J z (runWithHitFlag (a, .enc opk r)
          (ProbOracleComp.sample ($ᵗ BitString kLen) >>=
            idealChalCont spec B a msk opk (spec.encHead opk r) ch st)
          hit1 fun b h => pure (post b h))| ≤
      ((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen *
        Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by
  let badU := badMasks a (spec.mpkOf msk) O.fixed ∪ badMasks a (spec.mpkOf msk) J
  rw [runWithHitFlag_bind, runWithHitFlag_sample, runWithHitFlag_bind, runWithHitFlag_sample,
    cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib,
    show (Fintype.card (BitString kLen) : ℝ) = (2 : ℝ) ^ kLen by simp [BitString]]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun u =>
          if u ∈ badU then Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] else 0) fun u _ => ?_).trans_eq
        (by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]))
    (by positivity)).trans ?_
  · by_cases hu : u ∈ badU
    · rw [ite_eq_left hu]
      exact abs_sub_le_iff.mpr
        ⟨sub_le_iff_le_add.mpr ((cylinderAcc_le_cylinder _ _ _ _).trans
            (le_add_of_nonneg_right (cylinderAcc_nonneg _ _ _ _))),
          sub_le_iff_le_add.mpr ((cylinderAcc_le_cylinder _ _ _ _).trans
            (le_add_of_nonneg_right (cylinderAcc_nonneg _ _ _ _)))⟩
    · rw [ite_eq_right hu,
        cylinderAcc_blindHonest_goodU_eq O spec side B a msk opk r ch st hit1 post hJI z hu,
        sub_self, abs_zero]
  · have hbad_card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_badMasks_le_fixedSaltSigCount a (spec.mpkOf msk) O.fixed)
        ((card_badMasks_le a (spec.mpkOf msk) J).trans hcard))
    rw [← mul_assoc, ← div_eq_inv_mul]
    gcongr

private theorem abs_cylinderAcc_blindHonest_sub_ideal_le
    [Fintype Salt] [DecidableEq Salt] [Fintype OPK] [DecidableEq OPK]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype MPK] [DecidableEq MPK]
    [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M]
    [Fintype Com] [DecidableEq Com] {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) (post : Bool → Bool → Bool) :
    |Pr[evalAgainstOracle O.toPMF
          (runWithHitFlag (a, .enc opk r) (anonBlindHonestBody spec side B a msk opk r) false
            fun b h => pure (post b h))] -
      Pr[evalAgainstOracle O.toPMF
          (runWithHitFlag (a, .enc opk r)
            (saltedGroupSigAnonIdealBody spec B a msk opk (spec.encHead opk r)) false
            fun b h => pure (post b h))]| ≤
      ((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen := by
  let wrap (k : SaltedGroupSigAnonChallenge M kLen → State →
      ProbOracleComp (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen =>
        BitString kLen) Bool)
      (vb : ((SaltedGroupSigAnonChallenge M kLen × State) ⊕ Bool) × Bool) :=
    runWithHitFlag (a, .enc opk r) (match vb.1 with | .inr b => pure b | .inl (ch, st) => k ch st)
      vb.2 fun b h => pure (post b h)
  rw [← cylinderAcc_empty O.toPMF (fun _ _ => false),
    ← cylinderAcc_empty O.toPMF (fun _ _ => false),
    show runWithHitFlag (a, .enc opk r) (anonBlindHonestBody spec side B a msk opk r) false
        (fun b h => pure (post b h)) =
      (runWithHitFlag (a, .enc opk r) (B (a, msk, opk, none)) false fun v b => pure (v, b)) >>=
        wrap fun ch st => ProbOracleComp.sample ($ᵗ BitString kLen) >>=
          honestChalCont spec side B a msk opk r ch st by
      rw [anonBlindHonestBody, runWithHitFlag_bind, runWithHitFlag_eq_bind],
    show runWithHitFlag (a, .enc opk r)
        (saltedGroupSigAnonIdealBody spec B a msk opk (spec.encHead opk r)) false
        (fun b h => pure (post b h)) =
      (runWithHitFlag (a, .enc opk r) (B (a, msk, opk, none)) false fun v b => pure (v, b)) >>=
        wrap fun ch st => ProbOracleComp.sample ($ᵗ BitString kLen) >>=
          idealChalCont spec B a msk opk (spec.encHead opk r) ch st by
      rw [saltedGroupSigAnonIdealBody, runWithHitFlag_bind, runWithHitFlag_eq_bind]
      rfl]
  refine (abs_cylinderAcc_bind_le_of_queryBounded O
    (isQueryBounded_runWithHitFlag_pair (a, .enc opk r) (hB (a, msk, opk, none)) false) _ _
    (C := ((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen)
    (fun _ _ => false) (Finset.disjoint_empty_left O.fixed) fun vb J z hJI hcard => ?_).trans_eq
      (by
        rw [O.toPMF_cylinder_toReal (Finset.disjoint_empty_left O.fixed) (fun _ _ => false)]
        simp)
  rcases vb with ⟨⟨ch, st⟩ | b, hit1⟩
  · exact abs_cylinderAcc_challenge_u_le O spec side B a msk opk r ch st hit1 post z hJI
      (by simpa using hcard)
  · simp only [wrap, sub_self, abs_zero]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

private theorem ideal_hitFlag_or_and_bounds
    [Fintype Salt] [DecidableEq Salt] [Fintype OPK] [DecidableEq OPK]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype MPK] [DecidableEq MPK]
    [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M]
    [Fintype Com] [DecidableEq Com] {P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (xEnc : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
    (idealBody : ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool) :
    let idealG : Game := O.toPMF.bind fun H => ProbComp.eval (idealBody.run fun x => pure (H x))
    let hitG : Game := O.toPMF.bind fun H =>
      (ProbComp.eval (((simulateState logHandler idealBody).run []).run fun x => pure (H x))).bind
        fun z => PMF.pure (List.any z.2 fun entry => decide (entry.1 = xEnc))
    Pr[evalAgainstOracle O.toPMF
        (runWithHitFlag xEnc idealBody false fun b h => pure (b || h))] ≤
        (idealG true).toReal + (hitG true).toReal ∧
      (idealG true).toReal ≤
        Pr[evalAgainstOracle O.toPMF
          (runWithHitFlag xEnc idealBody false fun b h => pure (b && !h))] +
          (hitG true).toReal := by
  intro idealG hitG
  let μJoint : PMF (Bool × Bool) := O.toPMF.bind fun H =>
    ProbOracleComp.runWith
      (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => decide (q = xEnc)))
      idealBody false
  have hpost (post : Bool → Bool → Bool) :
      Pr[evalAgainstOracle O.toPMF
        (runWithHitFlag xEnc idealBody false fun b h => pure (post b h))] =
        ((μJoint.map fun vb => post vb.1 vb.2) true).toReal := by
    refine congrArg (fun ν : Game => (ν true).toReal) ?_
    simp only [evalAgainstOracle, μJoint, PMF.map_bind, eval_run_runWithHitFlag_eq_latchHandler]
  have hfst : μJoint.map Prod.fst = idealG := by
    simp only [μJoint, idealG, PMF.map_bind]
    refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
    rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.eval_run]
    rfl
  have hsnd : μJoint.map Prod.snd = hitG := by
    simp only [μJoint, hitG, PMF.map_bind]
    refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
    have hlog := ProbOracleComp.runWith_latchHandler_eq_eval_runLog
      (fun q => (pure (H q) : ProbComp (BitString kLen))) (fun q _ => decide (q = xEnc)) idealBody
    simp only [ProbComp.eval_pure] at hlog
    rw [hlog, PMF.map_comp, run_simulateState]
    rfl
  rw [hpost, hpost, ← hfst, ← hsnd,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ⟨ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      (Probability.PMF.map_true_le_add μJoint fun _ _ h => Bool.or_eq_true_iff.mp h),
    ?_⟩
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    (Probability.PMF.map_true_le_add μJoint fun vb _ h => ?_)
  cases vb.2 with
  | false => exact Or.inl (by simp [h])
  | true => exact Or.inr rfl

/-- Per-tuple real-vs-ideal signer-anonymity bound whenever `(a, .enc opk r) notin O.fixed`. -/
public theorem adv_unfixed_anon_le
    [Fintype Salt] [DecidableEq Salt] [Fintype OPK] [DecidableEq OPK]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype MPK] [DecidableEq MPK]
    [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M]
    [Fintype Com] [DecidableEq Com] {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) (hfree : (a, .enc opk r) ∉ O.fixed) :
    (Game.advantage
      (O.toPMF.bind fun H =>
        ProbComp.eval ((saltedGroupSigAnonRealBody spec side B a msk opk r).run
          fun x => pure (H x)))
      (O.toPMF.bind fun H =>
        ProbComp.eval ((saltedGroupSigAnonIdealBody spec B a msk opk (spec.encHead opk r)).run
          fun x => pure (H x))) : ℝ) ≤
      ((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen +
        (Game.succProbability (O.toPMF.bind fun H =>
          (ProbComp.eval (((simulateState logHandler
            (saltedGroupSigAnonIdealBody spec B a msk opk (spec.encHead opk r))).run []).run
              fun x => pure (H x))).bind fun z =>
            PMF.pure (List.any z.2 fun entry => decide (entry.1 = (a, .enc opk r)))) : ℝ) := by
  let xEnc : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen := (a, .enc opk r)
  let idealBody := saltedGroupSigAnonIdealBody spec B a msk opk (spec.encHead opk r)
  let realG : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedGroupSigAnonRealBody spec side B a msk opk r).run fun x => pure (H x))
  have hreal_rew : realG = O.toPMF.bind fun H₀ => (PMF.uniformOfFintype (BitString kLen)).bind
      fun pad => ProbComp.eval ((anonFixedPadBody spec side B a msk opk r pad).run
        fun x => pure (Function.update H₀ xEnc pad x)) := by
    dsimp only [realG]
    conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def, run_realBody_update_eq_fixedPad, xEnc]
  have hU1 : (realG true).toReal ≤ Pr[evalAgainstOracle O.toPMF
      (runWithHitFlag xEnc (anonBlindHonestBody spec side B a msk opk r) false
        fun b h => pure (b || h))] := by
    rw [hreal_rew, evalAgainstOracle]
    simp only [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H₀ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← bind_eval_hitFlag_fixedPad_eq_blindHonest spec side B a msk opk r H₀ (fun b h => b || h),
      Probability.PMF.bind_apply_toReal]
    exact Finset.sum_le_sum fun pad _ => mul_le_mul_of_nonneg_left
      (run_update_bounds_via_hitFlag H₀ xEnc pad (anonFixedPadBody spec side B a msk opk r pad)).2
      ENNReal.toReal_nonneg
  have hL1 : Pr[evalAgainstOracle O.toPMF
      (runWithHitFlag xEnc (anonBlindHonestBody spec side B a msk opk r) false
        fun b h => pure (b && !h))] ≤ (realG true).toReal := by
    rw [hreal_rew, evalAgainstOracle]
    simp only [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H₀ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← bind_eval_hitFlag_fixedPad_eq_blindHonest spec side B a msk opk r H₀
        (fun b h => b && !h), Probability.PMF.bind_apply_toReal]
    exact Finset.sum_le_sum fun pad _ => mul_le_mul_of_nonneg_left
      (run_update_bounds_via_hitFlag H₀ xEnc pad (anonFixedPadBody spec side B a msk opk r pad)).1
      ENNReal.toReal_nonneg
  have hC_or :=
    abs_cylinderAcc_blindHonest_sub_ideal_le O spec side hB a msk opk r (fun b h => b || h)
  have hC_and :=
    abs_cylinderAcc_blindHonest_sub_ideal_le O spec side hB a msk opk r (fun b h => b && !h)
  obtain ⟨hOr_le, hAnd_ge⟩ := ideal_hitFlag_or_and_bounds O xEnc idealBody
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability]
  exact abs_sub_le_iff.mpr ⟨by linarith [(abs_le.mp hC_or).2], by linarith [(abs_le.mp hC_and).1]⟩

end Cslib.Crypto.AIROM.SaltedGroupSig
