/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TargetGames

/-!
# Internal Event-Splitting Engine for Sanitizer-Accountability

Internal proof scaffolding for `SanitizerAccountability.lean` (not re-exported by the umbrella
module). Defines the single-round loop `sanAccRoundHitLoop` and splits `sanAccLoop` into:

1. **Event 1 (`saltedSanitProof = none`)**: bounded by `saltedFdhLoop` on `sanitSignToFdh`.
2. **Event 2 (`saltedSanitProof = some e`)**: forces `H (a, .tag e.nonce m*.fixed m*.mutable) =
   sig*.tag` for some logged entry `e` with `e.msg.fixed = m*.fixed` and
   `e.msg.mutable != m*.mutable`. Decomposed over signing rounds `k < q` into
   `sanAccRoundHitLoop` (which is then bounded via `NonceSlice` and
   `SaltedSlice.bfrom_weighted_resample_le` in `SanAccHit.lean` / `SanitizerAccountability.lean`).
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

/-- Trace-recording loop executing `B` and `saltedSanitSignOracle` once, returning
`some (entries, pkSan, m, sig)` on `.forge`. -/
private noncomputable def sanAccTrace
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → List (ℕ × SanitLogEntry SanPK FixMsg MutMsg Nonce R) → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
        (Option (List (ℕ × SanitLogEntry SanPK FixMsg MutMsg Nonce R) ×
          SanPK × SanitMsg FixMsg MutMsg × SanitSig Salt R))
  | r, entries, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge pkSan m sig => return some (entries, pkSan, m, sig)
    | .sign pkSan m st' =>
      match r with
      | 0 => return none
      | r' + 1 =>
        let (sig, entry) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        sanAccTrace fSig fSan pkSig a B r' ((r', entry) :: entries) (some (st', sig))

/-- Auxiliary loop checking whether `B`'s forgery triggers a `.tag` hit (`m*.fixed = mFix`,
`m*.mutable != mMut`, `H (a, .tag x m*.fixed m*.mutable) = sig*.tag`) against a single fixed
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

private def mkSignEntry (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (pkSan : SanPK) (a : Salt)
    (m : SanitMsg FixMsg MutMsg) (x : Nonce) (r : R) :
    SanitLogEntry SanPK FixMsg MutMsg Nonce R :=
  ⟨pkSan, m, x, H (a, .com x), H (a, .tag x m.fixed m.mutable), r,
    H (a, .cham ⟨m.fixed, H (a, .com x), m.mutable, H (a, .tag x m.fixed m.mutable)⟩) +
      fSan pkSan r⟩

omit [Fintype Nonce] [Nonempty Nonce] [Fintype R] [DecidableEq SanPK] [DecidableEq FixMsg]
  [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R] in
private theorem mkSignEntry_valid (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (pkSan : SanPK) (a : Salt)
    (m : SanitMsg FixMsg MutMsg) (x : Nonce) (r : R) :
    LogEntryValid fSan H a (mkSignEntry fSan H pkSan a m x r) :=
  ⟨rfl, rfl, rfl⟩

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
    refine ⟨fun hm => ?_, of_decide_eq_true hver⟩
    rcases hlog _ _ _ _ hm with ⟨e, he, h1', h2', h3', h4'⟩
    exact List.find?_eq_none.mp hfind e he (decide_eq_true ⟨h1', h2', h3', h4'⟩)
  | some e =>
    right
    have heMem := List.mem_of_find?_eq_some hfind
    rcases of_decide_eq_true (List.find?_some (p := fun (e : SanitLogEntry SanPK FixMsg MutMsg
      Nonce R) => decide (e.pkSan = pkSan ∧ e.msg.fixed = m.fixed ∧ e.tagCom = sig.tagCom ∧
      e.chDigest = h1)) hfind) with ⟨hpk, hfix, htc, hch⟩
    rcases hvalid e heMem with ⟨hvCom, hvTag, hvCh⟩
    have hmutNe : m.mutable ≠ e.msg.mutable := fun heq => hfresh e heMem ⟨hpk, by
      rcases m with ⟨mf, mm⟩
      rcases hm : e.msg with ⟨ef, em⟩
      simp only [hm] at hfix heq
      rw [hfix, heq]⟩
    by_contra hnot
    have htagNe : H (a, .tag e.nonce m.fixed m.mutable) ≠ sig.tag := fun hEq =>
      hnot ⟨e, heMem, hfix.symm, hmutNe, hEq⟩
    simp only [verdict, saltedSanitProof, hfind, saltedSanitJudge,
      show saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig =
        true from hver, Bool.true_and] at hjudge
    have hall : (e.msg.mutable, e.tag) ≠ (m.mutable, sig.tag) ∧
        H (a, .cham ⟨m.fixed, sig.tagCom, e.msg.mutable, e.tag⟩) + fSan pkSan e.rand = h1 ∧
        H (a, .com e.nonce) = sig.tagCom ∧ H (a, .tag e.nonce m.fixed e.msg.mutable) = e.tag ∧
        H (a, .tag e.nonce m.fixed m.mutable) ≠ sig.tag :=
      ⟨fun h => hmutNe (congrArg Prod.fst h).symm,
        by rw [← hch, ← htc, ← hfix, ← hpk]; exact hvCh.symm,
        by rw [← htc]; exact hvCom.symm, by rw [← hfix]; exact hvTag.symm, htagNe⟩
    simp [hall, h1] at hjudge

omit [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt]
  [DecidableEq R] in
private theorem eval_signBind_le_add (F G1 G2 : Nonce → R → PMF Bool)
    (hle : ∀ x r, F x r true ≤ G1 x r true + G2 x r true) :
    ((PMF.uniformOfFintype Nonce).bind fun x =>
        (PMF.uniformOfFintype R).bind fun r => F x r) true ≤
      ((PMF.uniformOfFintype Nonce).bind fun x =>
        (PMF.uniformOfFintype R).bind fun r => G1 x r) true +
      ((PMF.uniformOfFintype Nonce).bind fun x =>
        (PMF.uniformOfFintype R).bind fun r => G2 x r) true := by
  simp only [PMF.bind_apply]
  rw [← tsum_add]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_add, ← tsum_add]
  refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun r => ?_) zero_le
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hle x r) zero_le

private theorem prob_sanAccLoop_le_fdh_add_trace [DecidableEq Nonce]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (rem : ℕ) (entries : List (ℕ × SanitLogEntry SanPK FixMsg MutMsg Nonce R))
      (fdhLog : List (SanitRoQuery SanPK FixMsg MutMsg Nonce R))
      (fdhSt : Option (SanitSignFdhState Salt R State × SaltedFdhSig Salt R)),
      (∀ p ∈ entries, LogEntryValid fSan H a p.2) →
      (∀ pkSan fm tc h, SanitRoQuery.sig pkSan fm tc h ∈ fdhLog →
        ∃ p ∈ entries, p.2.pkSan = pkSan ∧ p.2.msg.fixed = fm ∧ p.2.tagCom = tc ∧
          p.2.chDigest = h) →
      ProbComp.eval ((sanAccLoop fSig fSan pkSig a B rem (entries.map Prod.snd)
        (fdhSt.map fun (fs, fdhSig) =>
          (fs.advState, ⟨fs.salt, fs.tagCom, fs.tag, fs.rand, fdhSig.preimage⟩))).run
          fun q => pure (H q)) true ≤
      ProbComp.eval ((saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) rem
        fdhLog fdhSt).run fun q => pure (H q)) true +
      ProbComp.eval (((sanAccTrace fSig fSan pkSig a B rem entries
        (fdhSt.map fun (fs, fdhSig) =>
          (fs.advState, ⟨fs.salt, fs.tagCom, fs.tag, fs.rand, fdhSig.preimage⟩))).run
          fun q => pure (H q)) >>= fun
            | none => pure false
            | some (es, _, m, sig) => pure (decide (∃ p ∈ es, EntryTagHit H a p.2 m sig))) true
  | rem, entries, fdhLog, fdhSt, hvalid, hlog => by
    rw [sanAccLoop, saltedFdhLoop, sanAccTrace, sanitSignToFdh]
    dsimp only
    simp only [bind_assoc, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun resp => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases resp with
      | forge pkSan m sig =>
        have hjudgeRun := run_saltedSanitJudgeOracle (fun pk => fSig pk) (fun pk => fSan pk) H
          pkSig pkSan a m sig (saltedSanitProof (entries.map Prod.snd) pkSan m sig
            (H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand))
        simp only [run_bind, run_saltedSanitVerifyOracle, pure_bind] at hjudgeRun
        simp only [run_bind, run_query, run_pure, pure_bind, run_saltedSanitVerifyOracle,
          hjudgeRun, ProbComp.eval_pure]
        by_cases hwin : saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m
              sig = true ∧ (∀ e ∈ entries.map Prod.snd, ¬ (e.pkSan = pkSan ∧ e.msg = m)) ∧
            saltedSanitJudge (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig
              (saltedSanitProof (entries.map Prod.snd) pkSan m sig
                (H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand)) = .signer
        · rcases sanAcc_forge_split fSig fSan pkSig a H (entries.map Prod.snd) fdhLog
            (fun _ he => (List.mem_map.mp he).elim fun p hp => hp.2 ▸ hvalid p hp.1)
            (fun _ _ _ _ hm => (hlog _ _ _ _ hm).elim fun p h =>
              ⟨p.2, List.mem_map_of_mem h.1, h.2⟩)
            pkSan m sig hwin.1 hwin.2.1 hwin.2.2 with hleft | ⟨e, he, hhit⟩
          · simp [hwin.1, hwin.2.2, hleft, decide_eq_true hwin.2.1]
          · rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
            simp [hwin.1, hwin.2.2, decide_eq_true hwin.2.1,
              show ∃ p ∈ entries, EntryTagHit H a p.2 m sig from ⟨p, hp, hhit⟩]
        · simp [decide_eq_false hwin]
      | sign pkSan m st' =>
        cases rem with
        | zero => simp [run_bind, run_sample, run_query, run_pure, ProbComp.eval_bind,
            ProbComp.eval_pure]
        | succ rem' =>
          simp only [saltedSanitSignOracle, run_bind, run_sample, run_query, run_pure, pure_bind,
            bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind]
          refine eval_signBind_le_add (Nonce := Nonce) (R := R) _ _ _ fun x r => ?_
          rw [← ProbComp.eval_bind]
          let entry := mkSignEntry fSan H pkSan a m x r
          exact prob_sanAccLoop_le_fdh_add_trace fSig fSan pkSig a H B rem'
            ((rem', entry) :: entries)
            (.sig pkSan m.fixed entry.tagCom entry.chDigest :: fdhLog)
            (some (⟨st', entry.tagCom, entry.tag, r, a⟩,
              ⟨a, (fSig pkSig).symm (H (a, .sig pkSan m.fixed entry.tagCom entry.chDigest))⟩))
            (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ mkSignEntry_valid ..)
              (hvalid p))
            (fun pkSan' fm' tc' h' hm => (List.mem_cons.mp hm).elim
              (fun heq => by
                injection heq with h1 h2 h3 h4
                exact ⟨(rem', entry), List.mem_cons_self, h1.symm, h2.symm, h3.symm, h4.symm⟩)
              (fun hm' => (hlog _ _ _ _ hm').imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩))

omit [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce] [Fintype R] [DecidableEq SanPK]
  [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R] in
private theorem eq_of_nodup_fst {α β : Type} :
    ∀ {l : List (α × β)} (_ : (l.map Prod.fst).Nodup) {k : α} {v1 v2 : β},
      (k, v1) ∈ l → (k, v2) ∈ l → v1 = v2
  | [], _, _, _, _, h1, _ => by cases h1
  | (a, b) :: rest, hn, k, v1, v2, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · exact (Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm
    · exact absurd (List.mem_map.mpr ⟨(k, v2), h2', (Prod.mk.inj h1').1⟩) hn.1
    · exact absurd (List.mem_map.mpr ⟨(k, v1), h1', (Prod.mk.inj h2').1⟩) hn.1
    · exact eq_of_nodup_fst hn.2 h1' h2'

omit [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce] [Fintype R] [DecidableEq SanPK]
  [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R] in
private theorem tsum_mul_sum_range_le {α : Type} (w : α → ENNReal) (F : α → ENNReal)
    (G : ℕ → α → ENNReal) (q : ℕ) (hle : ∀ a, F a ≤ ∑ k ∈ Finset.range q, G k a) :
    (∑' a, w a * F a) ≤ ∑ k ∈ Finset.range q, ∑' a, w a * G k a := by
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun a => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hle a) zero_le

omit [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce] [Fintype R] [DecidableEq SanPK]
  [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R] in
private theorem find_cons_entry_target {rem' k : ℕ}
    (entry : SanitLogEntry SanPK FixMsg MutMsg Nonce R)
    (entries : List (ℕ × SanitLogEntry SanPK FixMsg MutMsg Nonce R)) :
    (((rem', entry) :: entries).find? fun p => p.1 == k).map
        (fun p => (p.2.nonce, p.2.msg.fixed, p.2.msg.mutable)) =
      if rem' = k then some (entry.nonce, entry.msg.fixed, entry.msg.mutable)
      else (entries.find? fun p => p.1 == k).map
        (fun p => (p.2.nonce, p.2.msg.fixed, p.2.msg.mutable)) := by
  by_cases hk : rem' = k
  · subst hk
    simp
  · simp [hk, show (rem' == k) = false from beq_false_of_ne hk]

omit [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt]
  [DecidableEq R] in
private theorem eval_signBind_sum_range_le (F : Nonce → R → PMF Bool)
    (G : ℕ → Nonce → R → PMF Bool) (q : ℕ)
    (hle : ∀ x r, F x r true ≤ ∑ k ∈ Finset.range q, G k x r true) :
    ((PMF.uniformOfFintype Nonce).bind fun x =>
        (PMF.uniformOfFintype R).bind fun r => F x r) true ≤
      ∑ k ∈ Finset.range q, ((PMF.uniformOfFintype Nonce).bind fun x =>
        (PMF.uniformOfFintype R).bind fun r => G k x r) true := by
  rw [PMF.bind_apply]
  conv_rhs =>
    arg 2
    ext k
    rw [PMF.bind_apply]
  refine tsum_mul_sum_range_le _ _ _ q fun x => ?_
  rw [PMF.bind_apply]
  conv_rhs =>
    arg 2
    ext k
    rw [PMF.bind_apply]
  exact tsum_mul_sum_range_le _ _ _ q (hle x)

omit [DecidableEq SanPK] [DecidableEq Salt] in
private theorem eval_sanAccTrace_any_le_rounds
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) (q : ℕ) :
    ∀ (rem : ℕ) (entries : List (ℕ × SanitLogEntry SanPK FixMsg MutMsg Nonce R))
      (st : Option (State × SanitSig Salt R)),
      rem ≤ q → (∀ p ∈ entries, rem ≤ p.1 ∧ p.1 < q) → (entries.map Prod.fst).Nodup →
      ProbComp.eval (((sanAccTrace fSig fSan pkSig a B rem entries st).run
          fun q => pure (H q)) >>= fun
            | none => pure false
            | some (es, _, m, sig) => pure (decide (∃ p ∈ es, EntryTagHit H a p.2 m sig))) true ≤
        ∑ k ∈ Finset.range q,
          ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig a k B rem
            ((entries.find? fun p => p.1 == k).map fun p =>
              (p.2.nonce, p.2.msg.fixed, p.2.msg.mutable)) st).run fun q => pure (H q)) true
  | rem, entries, st, hrem, hent, hnodup => by
    rw [sanAccTrace, run_bind, ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_bind,
      PMF.bind_apply]
    conv_rhs =>
      arg 2
      ext k
      rw [sanAccRoundHitLoop, run_bind, ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_mul_sum_range_le _ _ _ q fun resp => ?_
    cases resp with
    | forge pkSan m sig =>
      simp only [run_pure, ProbComp.eval_pure]
      by_cases hhit : ∃ p ∈ entries, EntryTagHit H a p.2 m sig
      · rcases hhit with ⟨⟨k0, e0⟩, hp, hhit0⟩
        have hsome : (entries.find? fun p => p.1 == k0).isSome :=
          List.find?_isSome.mpr ⟨(k0, e0), hp, beq_self_eq_true k0⟩
        obtain ⟨⟨k', e'⟩, hfind⟩ := Option.isSome_iff_exists.mp hsome
        have hk' : k' = k0 := by
          simpa using List.find?_some (p := fun p : ℕ × SanitLogEntry SanPK FixMsg MutMsg Nonce R =>
            p.1 == k0) hfind
        subst hk'
        have heq := eq_of_nodup_fst hnodup (List.mem_of_find?_eq_some hfind) hp
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_range.mpr (hent _ hp).2))
        rw [hfind, heq]
        simp only [Option.map_some, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure]
        rw [← hhit0.1]
        simp [hhit0.2.1, hhit0.2.2, show ∃ p ∈ entries, EntryTagHit H a p.2 m sig from
          ⟨(k', e0), hp, hhit0⟩]
      · simp [hhit]
    | sign pkSan m st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [saltedSanitSignOracle, run_bind, run_sample, run_query, pure_bind, bind_assoc,
          ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
        refine eval_signBind_sum_range_le (Nonce := Nonce) (R := R) _ _ q fun x r => ?_
        rw [← ProbComp.eval_bind]
        let entry := mkSignEntry fSan H pkSan a m x r
        let sig : SanitSig Salt R := ⟨a, entry.tagCom, entry.tag, r,
          (fSig pkSig).symm (H (a, .sig pkSan m.fixed entry.tagCom entry.chDigest))⟩
        refine (eval_sanAccTrace_any_le_rounds fSig fSan pkSig a H B q rem'
          ((rem', entry) :: entries) (some (st', sig)) (by omega)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨le_rfl, by omega⟩)
            (fun hp' => ⟨by have := (hent p hp').1; omega, (hent p hp').2⟩))
          (List.nodup_cons.mpr ⟨fun hm => by
            rcases List.mem_map.mp hm with ⟨p, hp, _⟩
            have := (hent p hp).1
            omega, hnodup⟩)).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
        rw [find_cons_entry_target entry entries]
        rfl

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
  have h1 := prob_sanAccLoop_le_fdh_add_trace fSig fSan pkSig a H B q [] [] none
    (by simp) (by simp)
  have h2 := eval_sanAccTrace_any_le_rounds fSig fSan pkSig a H B q q [] none le_rfl
    (by simp) List.nodup_nil
  simp only [List.find?_nil, Option.map_none, List.map_nil] at h1 h2
  have hcomb := h1.trans (add_le_add le_rfl h2)
  have hneSum : ∑ k ∈ Finset.range q,
      ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run
        fun q => pure (H q)) true ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ => lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hneSum⟩) hcomb
  rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) hneSum,
    ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hreal

end EventSplit

end Cslib.Crypto.AIROM.SaltedSanitizableSig
