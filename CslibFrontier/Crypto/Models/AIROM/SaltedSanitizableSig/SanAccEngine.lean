/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TargetGames

/-!
# Internal Event-Splitting and Nonce-Tag-Hit Engine for Sanitizer-Accountability

Internal proof scaffolding for `SanitizerAccountability.lean` (not re-exported by the umbrella
module). Splits `sanAccLoop` into:

1. **Event 1 (`saltedSanitProof = none`)**: bounded by `saltedFdhLoop` on `sanitSignToFdh`.
2. **Event 2 (`saltedSanitProof = some e`)**: forces `H (a, .tag e.nonce m*.fixed m*.mutable) =
   sig*.tag` for some logged entry `e` with `e.msg.fixed = m*.fixed` and
   `e.msg.mutable != m*.mutable`. Bounded over signing rounds `k < q` via `NonceSlice` and
   `SaltedSlice.bfrom_weighted_resample_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped Probability

section EventSplit

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce] [Fintype R]
  [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R]

/-- Valid signer-log invariant: every recorded entry matches the RO table `H` on salt `a`. -/
private def LogEntryValid (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt)
    (e : SanitLogEntry SanPK FixMsg MutMsg Nonce R) : Prop :=
  e.tagCom = H (a, .com e.nonce) ∧
  e.tag = H (a, .tag e.nonce e.msg.fixed e.msg.mutable) ∧
  e.chDigest = H (a, .cham ⟨e.msg.fixed, e.tagCom, e.msg.mutable, e.tag⟩) + fSan e.pkSan e.rand

/-- Predicate that `(m, sig)` hits the `.tag` value of a logged signing entry on a distinct
mutable block with the same fixed part. -/
private abbrev EntryTagHit (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt)
    (e : SanitLogEntry SanPK FixMsg MutMsg Nonce R)
    (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) : Prop :=
  m.fixed = e.msg.fixed ∧ m.mutable ≠ e.msg.mutable ∧
    H (a, .tag e.nonce m.fixed m.mutable) = sig.tag

/-- Oracle subroutine checking whether `(m, sig)` hits `.tag` for any entry in `log`. -/
private def logTagHitOracle (a : Salt) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) :
    List (SanitLogEntry SanPK FixMsg MutMsg Nonce R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | [] => pure false
  | e :: rest => do
    let t ← ProbOracleComp.query (a, .tag e.nonce m.fixed m.mutable)
    let b ← logTagHitOracle a m sig rest
    return (decide (m.fixed = e.msg.fixed ∧ m.mutable ≠ e.msg.mutable ∧ t = sig.tag) || b)

/-- Auxiliary loop returning `true` iff `B`'s forgery triggers `EntryTagHit` for some entry in `log`
(including future signing rounds). -/
private noncomputable def sanAccTagHitAnyLoop
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → List (SanitLogEntry SanPK FixMsg MutMsg Nonce R) → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, log, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge _ m sig => logTagHitOracle a m sig log
    | .sign pkSan m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let (sig, entry) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        sanAccTagHitAnyLoop fSig fSan pkSig a B r' (entry :: log) (some (st', sig))

/-- Auxiliary loop checking whether `B`'s forgery triggers `EntryTagHit` against a single fixed
signing round `k < q`. -/
@[expose] public noncomputable def sanAccRoundHitLoop
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt) (k : ℕ)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (Nonce × FixMsg × MutMsg) → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, target, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge _ m sig =>
      match target with
      | none => return false
      | some (x, mFix, mMut) => do
        let t ← ProbOracleComp.query (a, .tag x m.fixed m.mutable)
        return decide (m.fixed = mFix ∧ m.mutable ≠ mMut ∧ t = sig.tag)
    | .sign pkSan m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let (sig, entry) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        let target' := if r' = k then some (entry.nonce, m.fixed, m.mutable) else target
        sanAccRoundHitLoop fSig fSan pkSig a k B r' target' (some (st', sig))

omit [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce] [Fintype R] [DecidableEq SanPK]
  [DecidableEq Salt] in
private theorem run_logTagHitOracle (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (a : Salt) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) :
    ∀ log : List (SanitLogEntry SanPK FixMsg MutMsg Nonce R),
      (logTagHitOracle a m sig log).run (fun q => pure (H q)) =
      pure (decide (∃ e ∈ log, EntryTagHit H a e m sig))
  | [] => by simp [logTagHitOracle]
  | e :: rest => by
    simp only [logTagHitOracle, run_bind, run_query, run_pure, pure_bind,
      run_logTagHitOracle H a m sig rest]
    congr 1
    by_cases h1 : EntryTagHit H a e m sig <;>
      by_cases h2 : ∃ e' ∈ rest, EntryTagHit H a e' m sig <;>
      simp [h1, h2]

omit [Fintype Nonce] [Nonempty Nonce] [Fintype R] in
private theorem sanAcc_forge_split
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (log : List (SanitLogEntry SanPK FixMsg MutMsg Nonce R))
    (fdhLog : List (SanitRoQuery SanPK FixMsg MutMsg Nonce R))
    (hvalid : ∀ e ∈ log, LogEntryValid fSan H a e)
    (hlog : ∀ pkSan fm tc h, SanitRoQuery.sig pkSan fm tc h ∈ fdhLog →
      ∃ e ∈ log, e.pkSan = pkSan ∧ e.msg.fixed = fm ∧ e.tagCom = tc ∧ e.chDigest = h)
    (pkSan : SanPK) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) :
    let h1 := H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand
    let ver := saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig
    let verdict := saltedSanitJudge (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig
      (saltedSanitProof log pkSan m sig h1)
    ver = true → (∀ e ∈ log, ¬ (e.pkSan = pkSan ∧ e.msg = m)) → verdict = .signer →
      (SanitRoQuery.sig pkSan m.fixed sig.tagCom h1 ∉ fdhLog ∧
        sig.salt = a ∧ fSig pkSig sig.fdhPreimage = H (a, .sig pkSan m.fixed sig.tagCom h1)) ∨
      (∃ e ∈ log, EntryTagHit H a e m sig) := by
  intro h1 ver verdict hver hfresh hjudge
  cases hfind : log.find? (fun e =>
      decide (e.pkSan = pkSan ∧ e.msg.fixed = m.fixed ∧ e.tagCom = sig.tagCom ∧
        e.chDigest = h1)) with
  | none =>
    left
    have hnotMem : SanitRoQuery.sig pkSan m.fixed sig.tagCom h1 ∉ fdhLog := by
      intro hm
      rcases hlog _ _ _ _ hm with ⟨e, he, h1', h2', h3', h4'⟩
      have hfalse := List.find?_eq_none.mp hfind e he
      exact hfalse (decide_eq_true ⟨h1', h2', h3', h4'⟩)
    have hv := of_decide_eq_true (show decide (sig.salt = a ∧ fSig pkSig sig.fdhPreimage =
      H (a, .sig pkSan m.fixed sig.tagCom h1)) = true from hver)
    exact ⟨hnotMem, hv.1, hv.2⟩
  | some e =>
    right
    have heMem : e ∈ log := List.mem_of_find?_eq_some hfind
    rcases of_decide_eq_true (List.find?_some (p := fun (e : SanitLogEntry SanPK FixMsg MutMsg
      Nonce R) => decide (e.pkSan = pkSan ∧ e.msg.fixed = m.fixed ∧ e.tagCom = sig.tagCom ∧
      e.chDigest = h1)) hfind) with ⟨hpk, hfix, htc, hch⟩
    rcases hvalid e heMem with ⟨hvCom, hvTag, hvCh⟩
    have hmutNe : m.mutable ≠ e.msg.mutable := fun heq => by
      refine hfresh e heMem ⟨hpk, ?_⟩
      cases hm : e.msg
      cases m
      simp only [hm] at hfix heq
      rw [hfix, heq]
    simp only [verdict, saltedSanitProof, hfind, saltedSanitJudge] at hjudge
    by_contra hnot
    have htagNe : H (a, .tag e.nonce m.fixed m.mutable) ≠ sig.tag := fun hEq =>
      hnot ⟨e, heMem, hfix.symm, hmutNe, hEq⟩
    have hall : (e.msg.mutable, e.tag) ≠ (m.mutable, sig.tag) ∧
        H (a, .cham ⟨m.fixed, sig.tagCom, e.msg.mutable, e.tag⟩) + fSan pkSan e.rand = h1 ∧
        H (a, .com e.nonce) = sig.tagCom ∧
        H (a, .tag e.nonce m.fixed e.msg.mutable) = e.tag ∧
        H (a, .tag e.nonce m.fixed m.mutable) ≠ sig.tag := by
      refine ⟨fun h => hmutNe (congrArg Prod.fst h).symm, ?_, ?_, ?_, htagNe⟩
      · rw [← hch, ← htc, ← hfix, ← hpk]
        exact hvCh.symm
      · rw [← htc]
        exact hvCom.symm
      · rw [← hfix]
        exact hvTag.symm
    simp [show saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig =
      true from hver, hall, h1] at hjudge

omit [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt]
  [DecidableEq R] in
private theorem eval_signOracle_bind_le_add
    (F G1 G2 : Nonce → R → ENNReal) (hle : ∀ x r, F x r ≤ G1 x r + G2 x r) :
    ∑' x : Nonce, PMF.uniformOfFintype Nonce x * ∑' r : R, PMF.uniformOfFintype R r * F x r ≤
      (∑' x : Nonce, PMF.uniformOfFintype Nonce x *
        ∑' r : R, PMF.uniformOfFintype R r * G1 x r) +
      (∑' x : Nonce, PMF.uniformOfFintype Nonce x *
        ∑' r : R, PMF.uniformOfFintype R r * G2 x r) := by
  rw [← tsum_add]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← tsum_add]
  refine tsum_le_tsum fun r => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hle x r) zero_le

private theorem prob_sanAccLoop_le_fdh_add_tagHit [DecidableEq Nonce]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (rem : ℕ) (log : List (SanitLogEntry SanPK FixMsg MutMsg Nonce R))
      (fdhLog : List (SanitRoQuery SanPK FixMsg MutMsg Nonce R))
      (fdhSt : Option (SanitSignFdhState Salt R State × SaltedFdhSig Salt R)),
      (∀ e ∈ log, LogEntryValid fSan H a e) →
      (∀ pkSan fm tc h, SanitRoQuery.sig pkSan fm tc h ∈ fdhLog →
        ∃ e ∈ log, e.pkSan = pkSan ∧ e.msg.fixed = fm ∧ e.tagCom = tc ∧ e.chDigest = h) →
      ProbComp.eval ((sanAccLoop fSig fSan pkSig a B rem log
        (fdhSt.map fun (fs, fdhSig) =>
          (fs.advState, ⟨fs.salt, fs.tagCom, fs.tag, fs.rand, fdhSig.preimage⟩))).run
          fun q => pure (H q)) true ≤
      ProbComp.eval ((saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) rem
        fdhLog fdhSt).run fun q => pure (H q)) true +
      ProbComp.eval ((sanAccTagHitAnyLoop fSig fSan pkSig a B rem log
        (fdhSt.map fun (fs, fdhSig) =>
          (fs.advState, ⟨fs.salt, fs.tagCom, fs.tag, fs.rand, fdhSig.preimage⟩))).run
          fun q => pure (H q)) true
  | rem, log, fdhLog, fdhSt, hvalid, hlog => by
    rw [sanAccLoop, saltedFdhLoop, sanAccTagHitAnyLoop, sanitSignToFdh]
    dsimp only
    rw [bind_assoc, run_bind, run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun resp => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases resp with
      | forge pkSan m sig =>
        have hjudgeRun := run_saltedSanitJudgeOracle (fun pk => fSig pk) (fun pk => fSan pk) H
          pkSig pkSan a m sig (saltedSanitProof log pkSan m sig
            (H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand))
        simp only [run_bind, run_saltedSanitVerifyOracle, pure_bind] at hjudgeRun
        simp only [run_bind, run_query, run_pure, pure_bind, run_saltedSanitVerifyOracle,
          run_logTagHitOracle, hjudgeRun, ProbComp.eval_pure]
        by_cases hwin : saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m
              sig = true ∧ (∀ e ∈ log, e.pkSan = pkSan → ¬ e.msg = m) ∧
            saltedSanitJudge (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig
              (saltedSanitProof log pkSan m sig
                (H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand)) = .signer
        · have ⟨hw1, hw2, hw3⟩ := hwin
          rcases sanAcc_forge_split fSig fSan pkSig a H log fdhLog hvalid hlog pkSan m sig
            hw1 (fun e he h => hw2 e he h.1 h.2) hw3 with hleft | hright
          · simp [hw1, hw3, hleft, eq_true hw2]
          · simp [hw1, hw3, hright, eq_true hw2]
        · simp [hwin]
      | sign pkSan m st' =>
        cases rem with
        | zero => simp [run_bind, run_sample, run_query, run_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_const]
        | succ rem' =>
          simp only [saltedSanitSignOracle, run_bind, run_sample, run_query, run_pure, pure_bind,
            ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
            PMF.pure_bind, PMF.bind_apply]
          refine eval_signOracle_bind_le_add _ _ _ fun x r => ?_
          let entry : SanitLogEntry SanPK FixMsg MutMsg Nonce R :=
            ⟨pkSan, m, x, H (a, .com x), H (a, .tag x m.fixed m.mutable), r,
              H (a, .cham ⟨m.fixed, H (a, .com x), m.mutable, H (a, .tag x m.fixed m.mutable)⟩) +
                fSan pkSan r⟩
          exact prob_sanAccLoop_le_fdh_add_tagHit fSig fSan pkSig a H B rem' (entry :: log)
            (.sig pkSan m.fixed entry.tagCom entry.chDigest :: fdhLog)
            (some (⟨st', entry.tagCom, entry.tag, r, a⟩,
              ⟨a, (fSig pkSig).symm (H (a, .sig pkSan m.fixed entry.tagCom entry.chDigest))⟩))
            (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl⟩) (hvalid e))
            (fun pkSan' fm' tc' h' hm => (List.mem_cons.mp hm).elim
              (fun heq => by
                injection heq with h1 h2 h3 h4
                exact ⟨entry, List.mem_cons_self, h1.symm, h2.symm, h3.symm, h4.symm⟩)
              (fun hm' => (hlog _ _ _ _ hm').imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩))

/-- Auxiliary loop testing only the pre-existing `log` (ignoring future signing entries). -/
private noncomputable def sanAccOldHitLoop
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → List (SanitLogEntry SanPK FixMsg MutMsg Nonce R) → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, log, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge _ m sig => logTagHitOracle a m sig log
    | .sign pkSan m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        sanAccOldHitLoop fSig fSan pkSig a B r' log (some (st', sig))

omit [DecidableEq SanPK] [DecidableEq Salt] in
private theorem sanAccRoundHitLoop_some_eq_oldHit_singleton
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (e : SanitLogEntry SanPK FixMsg MutMsg Nonce R) :
    ∀ (r : ℕ) (k : ℕ) (st : Option (State × SanitSig Salt R)), r ≤ k →
      ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig a k B r
        (some (e.nonce, e.msg.fixed, e.msg.mutable)) st).run fun q => pure (H q)) true =
      ProbComp.eval ((sanAccOldHitLoop fSig fSan pkSig a B r [e] st).run fun q => pure (H q)) true
  | r, k, st, hrk => by
    rw [sanAccRoundHitLoop, sanAccOldHitLoop, run_bind, run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun resp => congrArg (_ * ·) ?_
    cases resp with
    | forge _ m sig =>
      simp [logTagHitOracle, run_query, ProbComp.eval_pure]
    | sign pkSan m st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        have hne : r' ≠ k := by omega
        simp only [hne, ↓reduceIte, run_bind, ProbComp.eval_bind, PMF.bind_apply]
        refine tsum_congr fun res => congrArg (_ * ·) ?_
        exact sanAccRoundHitLoop_some_eq_oldHit_singleton fSig fSan pkSig a H B e r' k
          (some (st', res.1)) (by omega)

omit [DecidableEq SanPK] [DecidableEq Salt] in
private theorem prob_sanAccOldHitLoop_cons_le
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (e : SanitLogEntry SanPK FixMsg MutMsg Nonce R)
    (log : List (SanitLogEntry SanPK FixMsg MutMsg Nonce R)) :
    ∀ (r : ℕ) (st : Option (State × SanitSig Salt R)),
      ProbComp.eval ((sanAccOldHitLoop fSig fSan pkSig a B r (e :: log) st).run
          fun q => pure (H q)) true ≤
      ProbComp.eval ((sanAccOldHitLoop fSig fSan pkSig a B r [e] st).run
          fun q => pure (H q)) true +
      ProbComp.eval ((sanAccOldHitLoop fSig fSan pkSig a B r log st).run
          fun q => pure (H q)) true
  | r, st => by
    rw [sanAccOldHitLoop, sanAccOldHitLoop, sanAccOldHitLoop, run_bind, run_bind, run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply,
      PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun resp => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases resp with
      | forge _ m sig =>
        simp only [run_logTagHitOracle, ProbComp.eval_pure]
        by_cases h1 : EntryTagHit H a e m sig <;>
          by_cases h2 : ∃ e' ∈ log, EntryTagHit H a e' m sig <;>
          simp [h1, h2]
      | sign pkSan m st' =>
        cases r with
        | zero => simp [run_pure, ProbComp.eval_pure]
        | succ r' =>
          simp only [run_bind, ProbComp.eval_bind, PMF.bind_apply]
          rw [← tsum_add]
          refine tsum_le_tsum fun res => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left
            (prob_sanAccOldHitLoop_cons_le fSig fSan pkSig a H B e log r' (some (st', res.1)))
            zero_le

omit [DecidableEq SanPK] [DecidableEq Salt] in
private theorem prob_sanAccTagHitAny_le_old_add_rounds
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (log : List (SanitLogEntry SanPK FixMsg MutMsg Nonce R))
      (st : Option (State × SanitSig Salt R)),
      ProbComp.eval ((sanAccTagHitAnyLoop fSig fSan pkSig a B r log st).run
          fun q => pure (H q)) true ≤
      ProbComp.eval ((sanAccOldHitLoop fSig fSan pkSig a B r log st).run
          fun q => pure (H q)) true +
      ∑ k ∈ Finset.range r,
        ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig a k B r none st).run
          fun q => pure (H q)) true
  | r, log, st => by
    rw [sanAccTagHitAnyLoop, sanAccOldHitLoop, run_bind, run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
    conv_rhs =>
      arg 2
      arg 2
      ext k
      rw [sanAccRoundHitLoop, run_bind, ProbComp.eval_bind, PMF.bind_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    simp_rw [← Finset.mul_sum]
    rw [← tsum_add]
    refine tsum_le_tsum fun resp => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases resp with
      | forge _ _ _ => simp [run_pure, ProbComp.eval_pure]
      | sign pkSan m st' =>
        cases r with
        | zero => simp [run_pure, ProbComp.eval_pure]
        | succ r' =>
          simp only [Finset.sum_range_succ, saltedSanitSignOracle, run_bind, run_sample, run_query,
            run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
          have hpull (F : ℕ → Nonce → R → ENNReal) :
              ∑ k ∈ Finset.range r', ∑' x : Nonce, PMF.uniformOfFintype Nonce x *
                  ∑' r : R, PMF.uniformOfFintype R r * F k x r =
                ∑' x : Nonce, PMF.uniformOfFintype Nonce x * ∑' r : R, PMF.uniformOfFintype R r *
                  ∑ k ∈ Finset.range r', F k x r := by
            rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
            exact tsum_congr fun x => by
              rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
              exact congrArg _ (tsum_congr fun r => (Finset.mul_sum _ _ _).symm)
          rw [hpull, ← add_assoc, add_right_comm]
          refine (eval_signOracle_bind_le_add _ _ _ fun x r => by
            let entry : SanitLogEntry SanPK FixMsg MutMsg Nonce R :=
              ⟨pkSan, m, x, H (a, .com x), H (a, .tag x m.fixed m.mutable), r,
                H (a, .cham ⟨m.fixed, H (a, .com x), m.mutable,
                  H (a, .tag x m.fixed m.mutable)⟩) + fSan pkSan r⟩
            let sig : SanitSig Salt R := ⟨a, entry.tagCom, entry.tag, r,
              (fSig pkSig).symm (H (a, .sig pkSan m.fixed entry.tagCom entry.chDigest))⟩
            have hih := prob_sanAccTagHitAny_le_old_add_rounds fSig fSan pkSig a H B r'
              (entry :: log) (some (st', sig))
            have hcons := prob_sanAccOldHitLoop_cons_le fSig fSan pkSig a H B entry log r'
              (some (st', sig))
            have hlast := sanAccRoundHitLoop_some_eq_oldHit_singleton fSig fSan pkSig a H B entry
              r' r' (some (st', sig)) le_rfl
            have hsumEq : ∑ k ∈ Finset.range r', ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig
                  a k B r' (if r' = k then some (x, m.fixed, m.mutable) else none)
                  (some (st', sig))).run fun q => pure (H q)) true =
                ∑ k ∈ Finset.range r', ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig
                  a k B r' none (some (st', sig))).run fun q => pure (H q)) true :=
              Finset.sum_congr rfl fun k hk => by simp [Nat.ne_of_gt (Finset.mem_range.mp hk)]
            simp only [↓reduceIte] at hlast ⊢
            exact hih.trans ((add_le_add hcons le_rfl).trans_eq (by
              rw [← hlast, ← hsumEq]
              ring))).trans
            (add_le_add (eval_signOracle_bind_le_add _ _ _ fun _ _ => le_rfl) le_rfl)

omit [DecidableEq SanPK] [DecidableEq Salt] in
private theorem sanAccOldHitLoop_nil_eval
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × SanitSig Salt R)),
      ProbComp.eval ((sanAccOldHitLoop fSig fSan pkSig a B r [] st).run
        fun q => pure (H q)) true = 0
  | r, st => by
    rw [sanAccOldHitLoop, run_bind, ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun resp => ?_
    cases resp with
    | forge _ _ _ => simp [logTagHitOracle, run_pure, ProbComp.eval_pure]
    | sign pkSan m st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ r' =>
        simp only [run_bind, ProbComp.eval_bind, PMF.bind_apply]
        simp_rw [sanAccOldHitLoop_nil_eval fSig fSan pkSig a H B r']
        simp

/-- Event-splitting bound for `sanAccLoop`: at any fixed `(pkSig, a, H)`, the probability of
breaking Sanitizer-Accountability is at most the `saltedFdhLoop` probability on `sanitSignToFdh`
plus the sum over signing rounds `k < q` of `sanAccRoundHitLoop`. -/
public theorem prob_sanAccLoop_le_fdh_add_sum_rounds [DecidableEq Nonce]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) (q : ℕ) :
    Pr[(sanAccLoop fSig fSan pkSig a B q [] none).run fun q => pure (H q)] ≤
      Pr[(saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) q [] none).run
          fun q => pure (H q)] +
      ∑ k ∈ Finset.range q,
        Pr[(sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run fun q => pure (H q)] := by
  have h1 := prob_sanAccLoop_le_fdh_add_tagHit fSig fSan pkSig a H B q [] [] none
    (by simp) (by simp)
  have h2 := prob_sanAccTagHitAny_le_old_add_rounds fSig fSan pkSig a H B q [] none
  rw [sanAccOldHitLoop_nil_eval, zero_add] at h2
  have hcomb : ProbComp.eval ((sanAccLoop fSig fSan pkSig a B q [] none).run
        fun q => pure (H q)) true ≤
      ProbComp.eval ((saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) q []
        none).run fun q => pure (H q)) true +
      ∑ k ∈ Finset.range q,
        ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run
          fun q => pure (H q)) true := h1.trans (add_le_add le_rfl h2)
  have hneSum : ∑ k ∈ Finset.range q,
      ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run
        fun q => pure (H q)) true ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ => lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hneSum⟩) hcomb
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hneSum,
    ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hreal
  exact hreal

end EventSplit

end Cslib.Crypto.AIROM.SaltedSanitizableSig
