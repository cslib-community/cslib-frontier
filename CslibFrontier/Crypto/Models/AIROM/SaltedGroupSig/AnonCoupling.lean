/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonHelpers
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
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

/-- Real signer-anonymity body with a fixed externally supplied opener pad `pad`. -/
@[expose] public noncomputable def anonFixedPadBody
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) (pad : BitString kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  match ← B (a, msk, opk, none) with
  | .inr b => pure b
  | .inl (ch, st) =>
    let id := if side then ch.id₁ else ch.id₀
    let rho ← ProbOracleComp.sample ($ᵗ ComRnd)
    let mpk := spec.mpkOf msk
    let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, id + pad⟩
    let com := spec.commit mpk opk id (spec.issue msk id) r rho
    let c ← ProbOracleComp.query (a, .sig mpk ct ch.msg com)
    let z := spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c
    saltedGroupSigAnonStage2 B a msk opk st ⟨ct, com, z⟩

/-- Signer-anonymity body with a fresh uniform blinded mask `u` and honest signing proof. -/
@[expose] public noncomputable def anonBlindHonestBody
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  match ← B (a, msk, opk, none) with
  | .inr b => pure b
  | .inl (ch, st) =>
    let id := if side then ch.id₁ else ch.id₀
    let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
    let rho ← ProbOracleComp.sample ($ᵗ ComRnd)
    let mpk := spec.mpkOf msk
    let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, u⟩
    let com := spec.commit mpk opk id (spec.issue msk id) r rho
    let c ← ProbOracleComp.query (a, .sig mpk ct ch.msg com)
    let z := spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c
    saltedGroupSigAnonStage2 B a msk opk st ⟨ct, com, z⟩

/-- Running `saltedGroupSigAnonRealBody` against `Function.update H0 (a, .enc opk r) pad` agrees
with running `anonFixedPadBody` against the same oracle. -/
public theorem run_realBody_update_eq_fixedPad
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
    simp [saltedGroupSigSignM]

/-- Averaging `runWithHitFlag` of `anonFixedPadBody` over a uniform pad `pad` shifts `id + pad` to
a uniform mask `u`, yielding `runWithHitFlag` of `anonBlindHonestBody`. -/
public theorem bind_eval_hitFlag_fixedPad_eq_blindHonest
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
    let id := if side then ch.id₁ else ch.id₀
    let mpk := spec.mpkOf msk
    let k (u : BitString kLen) : Game :=
      (PMF.uniformOfFintype ComRnd).bind fun rho =>
        let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, u⟩
        let com := spec.commit mpk opk id (spec.issue msk id) r rho
        ProbComp.eval ((runWithHitFlag (a, .enc opk r) (ProbOracleComp.query
            (a, .sig mpk ct ch.msg com)) hit1 fun v flag' =>
            runWithHitFlag (a, .enc opk r) (saltedGroupSigAnonStage2 B a msk opk st
              ⟨ct, com, spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg v⟩) flag'
              fun b h => pure (post b h)).run fun x => pure (H₀ x))
    exact Probability.PMF.uniformOfFintype_bind_add_left id k

/-- Single-commitment reprogramming step: querying an unfixed, unqueried `.sig` point `xSig`
different from `xEnc` averages over uniform `c` with `overrideHandler xSig c`. -/
public theorem cylinderAcc_query_sig_eq_override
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
  refine Finset.sum_congr rfl fun c _ => ?_
  have hovr : cylinderAcc O.toPMF (insert xSig J) (Function.update z xSig c)
      (runWithHitFlag xEnc (cont c) hit1 fun b h => pure (post b h)) =
      cylinderAcc O.toPMF (insert xSig J) (Function.update z xSig c)
        (runWithHitFlag xEnc (ProbOracleComp.simulate (overrideHandler xSig c) (cont c)) hit1
          fun b h => pure (post b h)) := by
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : ∀ x ∈ insert xSig J, H x = Function.update z xSig c x
    · have hHx : H xSig = c := by simpa using hH xSig (Finset.mem_insert_self xSig J)
      rw [ite_eq_left hH, ite_eq_left hH,
        run_runWithHitFlag_simulate_overrideHandler xEnc xSig hne c H hHx]
    · rw [ite_eq_right hH, ite_eq_right hH]
  rw [hovr]
  exact cylinderAcc_insert_eq_of_neverQueries O hxO c
    (neverQueries_runWithHitFlag (neverQueries_simulate_overrideHandler xSig c _)
      (fun _ _ => NeverQueries.pure _) hit1) hJI hxJ z

/-- For any mask `u` avoiding `badMasks a mpk O.fixed` and `badMasks a mpk J`, exact challenge
reprogramming plus `spec.hvzk` equates the honest blind body with the simulated ideal body. -/
public theorem cylinderAcc_blindHonest_goodU_eq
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
    let mpk := spec.mpkOf msk
    let xEnc : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen := (a, .enc opk r)
    let id := if side then ch.id₁ else ch.id₀
    let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, u⟩
    cylinderAcc O.toPMF J z
      (ProbOracleComp.sample ($ᵗ ComRnd) >>= fun rho =>
        let com := spec.commit mpk opk id (spec.issue msk id) r rho
        ProbOracleComp.query (a, .sig mpk ct ch.msg com) >>= fun c =>
          let resp := spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c
          runWithHitFlag xEnc (saltedGroupSigAnonStage2 B a msk opk st ⟨ct, com, resp⟩) hit1
            fun b h => pure (post b h)) =
    cylinderAcc O.toPMF J z
      (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun c =>
        ProbOracleComp.sample (spec.simProof mpk opk ct ch.msg c) >>= fun proof =>
          runWithHitFlag xEnc
            (ProbOracleComp.simulate (overrideHandler (a, .sig mpk ct ch.msg proof.1) c)
              (saltedGroupSigAnonStage2 B a msk opk st ⟨ct, proof.1, proof.2⟩)) hit1
            fun b h => pure (post b h)) := by
  intro mpk xEnc id ct
  have huO : u ∉ badMasks a mpk O.fixed := fun h => hu (Finset.mem_union_left _ h)
  have huJ : u ∉ badMasks a mpk J := fun h => hu (Finset.mem_union_right _ h)
  let stage2Ovr (com : Com) (resp : Resp) (c : BitString kLen) :=
    runWithHitFlag xEnc
      (ProbOracleComp.simulate (overrideHandler (a, .sig mpk ct ch.msg com) c)
        (saltedGroupSigAnonStage2 B a msk opk st ⟨ct, com, resp⟩)) hit1
      fun b h => pure (post b h)
  have hrho (rho : ComRnd) :=
    cylinderAcc_query_sig_eq_override O xEnc
      (a, .sig mpk ct ch.msg (spec.commit mpk opk id (spec.issue msk id) r rho))
      (by simp [xEnc]) (notMem_of_notMem_badMasks huO ct rfl ch.msg _) hJI
      (notMem_of_notMem_badMasks huJ ct rfl ch.msg _) z
      (fun c => saltedGroupSigAnonStage2 B a msk opk st
        ⟨ct, spec.commit mpk opk id (spec.issue msk id) r rho,
          spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c⟩) hit1 post
  rw [cylinderAcc_sample_unif_eq]
  simp_rw [hrho, ← Finset.mul_sum]
  rw [mul_left_comm (Fintype.card ComRnd : ℝ)⁻¹, Finset.sum_comm, Finset.mul_sum]
  refine (congrArg ((Fintype.card (BitString kLen) : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun c _ => ?_)).trans (cylinderAcc_sample_unif_eq ..).symm
  rw [← cylinderAcc_sample_unif_eq O.toPMF J z (fun rho =>
    stage2Ovr (spec.commit mpk opk id (spec.issue msk id) r rho)
      (spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c) c),
    ← cylinderAcc_sample_map O.toPMF J z ($ᵗ ComRnd)
      (fun rho => (spec.commit mpk opk id (spec.issue msk id) r rho,
        spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c))
      (fun proof => stage2Ovr proof.1 proof.2 c)]
  exact cylinderAcc_sample_congr O.toPMF J z
    (spec.hvzk mpk opk id (spec.issue msk id) r ct ch.msg c (spec.issue_valid msk id) rfl)
    (fun proof => stage2Ovr proof.1 proof.2 c)

/-- Averaging over a uniform challenge mask `u` bounds the cylinder-acceptance gap between the
honest blind body and the simulated ideal body by `(fixedSaltSigCount a O.fixed + T) / 2 ^ kLen`.
-/
public theorem abs_cylinderAcc_challenge_u_le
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
    let mpk := spec.mpkOf msk
    let xEnc : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen := (a, .enc opk r)
    let id := if side then ch.id₁ else ch.id₀
    |cylinderAcc O.toPMF J z
        (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          ProbOracleComp.sample ($ᵗ ComRnd) >>= fun rho =>
            let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, u⟩
            let com := spec.commit mpk opk id (spec.issue msk id) r rho
            ProbOracleComp.query (a, .sig mpk ct ch.msg com) >>= fun c =>
              let resp := spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c
              runWithHitFlag xEnc (saltedGroupSigAnonStage2 B a msk opk st ⟨ct, com, resp⟩) hit1
                fun b h => pure (post b h)) -
      cylinderAcc O.toPMF J z
        (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun c =>
            ProbOracleComp.sample (spec.simProof mpk opk ⟨spec.encHead opk r, u⟩ ch.msg c) >>=
              fun proof =>
                runWithHitFlag xEnc
                  (ProbOracleComp.simulate
                    (overrideHandler (a, .sig mpk ⟨spec.encHead opk r, u⟩ ch.msg proof.1) c)
                    (saltedGroupSigAnonStage2 B a msk opk st
                      ⟨⟨spec.encHead opk r, u⟩, proof.1, proof.2⟩)) hit1
                  fun b h => pure (post b h))| ≤
      ((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen *
        Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by
  intro mpk xEnc id
  let p₁ (u : BitString kLen) := ProbOracleComp.sample ($ᵗ ComRnd) >>= fun rho =>
    let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, u⟩
    let com := spec.commit mpk opk id (spec.issue msk id) r rho
    ProbOracleComp.query (a, .sig mpk ct ch.msg com) >>= fun c =>
      let resp := spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c
      runWithHitFlag xEnc (saltedGroupSigAnonStage2 B a msk opk st ⟨ct, com, resp⟩) hit1
        fun b h => pure (post b h)
  let p₂ (u : BitString kLen) := ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun c =>
    ProbOracleComp.sample (spec.simProof mpk opk ⟨spec.encHead opk r, u⟩ ch.msg c) >>= fun proof =>
      runWithHitFlag xEnc
        (ProbOracleComp.simulate
          (overrideHandler (a, .sig mpk ⟨spec.encHead opk r, u⟩ ch.msg proof.1) c)
          (saltedGroupSigAnonStage2 B a msk opk st
            ⟨⟨spec.encHead opk r, u⟩, proof.1, proof.2⟩)) hit1
        fun b h => pure (post b h)
  change |cylinderAcc O.toPMF J z (ProbOracleComp.sample ($ᵗ BitString kLen) >>= p₁) -
      cylinderAcc O.toPMF J z (ProbOracleComp.sample ($ᵗ BitString kLen) >>= p₂)| ≤ _
  rw [cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  let badU := badMasks a mpk O.fixed ∪ badMasks a mpk J
  have hsum_le : |∑ u : BitString kLen, (cylinderAcc O.toPMF J z (p₁ u) -
      cylinderAcc O.toPMF J z (p₂ u))| ≤
      (badU.card : ℝ) * Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun u =>
        if u ∈ badU then Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] else 0) fun u _ => ?_).trans_eq
      (by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul])
    by_cases hu : u ∈ badU
    · rw [ite_eq_left hu]
      have hle1 := cylinderAcc_le_cylinder O.toPMF J z (p₁ u)
      have hle2 := cylinderAcc_le_cylinder O.toPMF J z (p₂ u)
      have hnn1 := cylinderAcc_nonneg O.toPMF J z (p₁ u)
      have hnn2 := cylinderAcc_nonneg O.toPMF J z (p₂ u)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hu,
        cylinderAcc_blindHonest_goodU_eq O spec side B a msk opk r ch st hit1 post hJI z hu,
        sub_self, abs_zero]
  have hbad_card : badU.card ≤ fixedSaltSigCount a O.fixed + T :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_badMasks_le_fixedSaltSigCount a mpk O.fixed)
        ((card_badMasks_le a mpk J).trans hcard))
  have hcard_bs : (Fintype.card (BitString kLen) : ℝ) = (2 : ℝ) ^ kLen := by simp [BitString]
  rw [hcard_bs]
  calc ((2 : ℝ) ^ kLen)⁻¹ * |∑ u : BitString kLen,
          (cylinderAcc O.toPMF J z (p₁ u) - cylinderAcc O.toPMF J z (p₂ u))|
      ≤ ((2 : ℝ) ^ kLen)⁻¹ * ((badU.card : ℝ) * Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}]) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ ((2 : ℝ) ^ kLen)⁻¹ *
          (((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) *
            Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}]) := by gcongr
    _ = ((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen *
          Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by ring

/-- Stage-1 bind lift bounding the gap between `runWithHitFlag` of `anonBlindHonestBody` and
`saltedGroupSigAnonIdealBody` by `(fixedSaltSigCount a O.fixed + T) / 2 ^ kLen`. -/
public theorem abs_cylinderAcc_blindHonest_sub_ideal_le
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
  let xEnc : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen := (a, .enc opk r)
  let mpk := spec.mpkOf msk
  let z₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen :=
    fun _ _ => false
  let f₁ (vb : ((SaltedGroupSigAnonChallenge M kLen × State) ⊕ Bool) × Bool) :=
    runWithHitFlag xEnc (match vb.1 with
      | .inr b => pure b
      | .inl (ch, st) =>
        let id := if side then ch.id₁ else ch.id₀
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
        ProbOracleComp.sample ($ᵗ ComRnd) >>= fun rho =>
          let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, u⟩
          let com := spec.commit mpk opk id (spec.issue msk id) r rho
          ProbOracleComp.query (a, .sig mpk ct ch.msg com) >>= fun c =>
            let resp := spec.respond mpk opk id (spec.issue msk id) r rho ct ch.msg c
            saltedGroupSigAnonStage2 B a msk opk st ⟨ct, com, resp⟩) vb.2
      fun b h => pure (post b h)
  let f₂ (vb : ((SaltedGroupSigAnonChallenge M kLen × State) ⊕ Bool) × Bool) :=
    runWithHitFlag xEnc (match vb.1 with
      | .inr b => pure b
      | .inl (ch, st) =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun c =>
        ProbOracleComp.sample (spec.simProof mpk opk ⟨spec.encHead opk r, u⟩ ch.msg c) >>=
          fun proof =>
            ProbOracleComp.simulate
              (overrideHandler (a, .sig mpk ⟨spec.encHead opk r, u⟩ ch.msg proof.1) c)
              (saltedGroupSigAnonStage2 B a msk opk st
                ⟨⟨spec.encHead opk r, u⟩, proof.1, proof.2⟩)) vb.2
      fun b h => pure (post b h)
  rw [← cylinderAcc_empty O.toPMF z₀, ← cylinderAcc_empty O.toPMF z₀]
  have h1 : runWithHitFlag xEnc (anonBlindHonestBody spec side B a msk opk r) false
      (fun b h => pure (post b h)) =
      (runWithHitFlag xEnc (B (a, msk, opk, none)) false fun v b => pure (v, b)) >>= f₁ := by
    rw [anonBlindHonestBody, runWithHitFlag_bind, runWithHitFlag_eq_bind]
  have h2 : runWithHitFlag xEnc
      (saltedGroupSigAnonIdealBody spec B a msk opk (spec.encHead opk r)) false
      (fun b h => pure (post b h)) =
      (runWithHitFlag xEnc (B (a, msk, opk, none)) false fun v b => pure (v, b)) >>= f₂ := by
    rw [saltedGroupSigAnonIdealBody, runWithHitFlag_bind, runWithHitFlag_eq_bind]
    rfl
  rw [h1, h2]
  have hemp : Pr[O.toPMF, {H | ∀ x ∈ (∅ : Finset _), H x = z₀ x}] = 1 := by
    simpa using O.toPMF_cylinder_toReal (Finset.disjoint_empty_left O.fixed) z₀
  refine (abs_cylinderAcc_bind_le_of_queryBounded O
    (isQueryBounded_runWithHitFlag_pair xEnc (hB (a, msk, opk, none)) false) f₁ f₂
    (C := ((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen)
    z₀ (Finset.disjoint_empty_left O.fixed) fun vb J z hJI hcard => ?_).trans_eq (by
      rw [hemp, mul_one])
  rcases vb with ⟨resp, hit1⟩
  cases resp with
  | inr b =>
    simp only [f₁, f₂, sub_self, abs_zero]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  | inl p =>
    rcases p with ⟨ch, st⟩
    simp only [f₁, f₂, runWithHitFlag_bind, runWithHitFlag_sample,
      runWithHitFlag_query_ne (show (a, .sig mpk _ _ _) ≠ xEnc by simp [xEnc])]
    exact abs_cylinderAcc_challenge_u_le O spec side B a msk opk r ch st hit1 post z hJI
      (by simpa using hcard)

/-- Union-bound split of `runWithHitFlag` post-processed with `or` and `and-not` into
marginal acceptance probability and opener-hitting probability. -/
public theorem ideal_hitFlag_or_and_bounds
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
