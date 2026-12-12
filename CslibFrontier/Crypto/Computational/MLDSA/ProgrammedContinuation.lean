/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.AdaptiveCommitmentCall
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Later ML-DSA signing requests on a programmed digest register

A terminal signing write changes the common SHAKE stream before the forger's next instruction.
The verifier reads the stream left by all later requests. We use the 814-attempt signing option
from [NISTFIPS204], Appendix C. This is an original bound on the fresh-digest forgery event.
The coherent-query estimate uses the query disturbance argument of [BBBV1997].
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204.QuantumSigningForger
open Cslib.Probability Cslib.Quantum

/-- Execute `prog` on the digest register `D` with every classical signing call served by the
terminal-write simulator `registerRequest`, scoring fresh-digest forgeries at termination. -/
@[expose] noncomputable def simulated (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (sk : PrivateKey s) (pk : List Byte) :
    C.Program Forgery → DigestMap s → C.Device → List Forgery → Game
  | .pure f, D, _, log => pure (SignedMatrixTrial.newDigestWin ⟨H.withDigestRegister s D,
      A, pk, f, log⟩)
  | .liftBind (.inl coin) k, D, dev, log =>
    (ProbComp.unifOracle coin).bind fun i => simulated C s H A sk pk (k i) D dev log
  | .liftBind (.inr (.inl cmd)) k, D, dev, log =>
    (C.deviceCommand (H.withDigestRegister s D) cmd (dev, log)).bind fun (r, next, _) =>
      simulated C s H A sk pk (k r) D next log
  | .liftBind (.inr (.inr q)) k, D, dev, log =>
    registerRequest s H A sk q D false fun T r =>
      simulated C s H A sk pk (k r) T dev (q.logReply r log)

private noncomputable def simLoop (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (pk : List Byte)
    (req : DigestMap s → SigningQuery → (DigestMap s → Option (List Byte) → Game) → Game) :
    C.Program Forgery → DigestMap s → C.Device → List Forgery → Game
  | .pure f, D, _, log => pure (SignedMatrixTrial.newDigestWin ⟨H.withDigestRegister s D,
      A, pk, f, log⟩)
  | .liftBind (.inl coin) k, D, dev, log =>
    (ProbComp.unifOracle coin).bind fun i => simLoop C s H A pk req (k i) D dev log
  | .liftBind (.inr (.inl cmd)) k, D, dev, log =>
    (C.deviceCommand (H.withDigestRegister s D) cmd (dev, log)).bind fun (r, next, _) =>
      simLoop C s H A pk req (k r) D next log
  | .liftBind (.inr (.inr q)) k, D, dev, log =>
    req D q fun T r => simLoop C s H A pk req (k r) T dev (q.logReply r log)

private theorem simulated_eq_simLoop (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (sk : PrivateKey s) (pk : List Byte) (prog : C.Program Forgery)
    (D : DigestMap s) (dev : C.Device) (log : List Forgery) :
    C.simulated s H A sk pk prog D dev log =
      C.simLoop s H A pk (fun D q done => registerRequest s H A sk q D false done)
        prog D dev log := by
  induction prog generalizing D dev log with
  | pure f => rfl
  | liftBind cmd k ih =>
    rcases cmd with coin | cmd | q <;> simp only [simulated, simLoop]
    · exact congrArg (PMF.bind _ ·) (funext fun i => ih i D dev log)
    · exact congrArg (PMF.bind _ ·) (funext fun ⟨r, next, _⟩ => ih r D next log)
    · exact congrArg (registerRequest s H A sk q D false)
        (funext fun T => funext fun r => ih r T dev (q.logReply r log))

private theorem simLoop_eq_run (C : QuantumSigningForger) (s : Level) (H base : Xofs)
    (A : PublicMatrix s) (tr : List Byte) (draw : (G : Xofs) → PMF (Option (Terminal s G)))
    (req : DigestMap s → SigningQuery → (DigestMap s → Option (List Byte) → Game) → Game)
    (hreq : ∀ q D (st : History s base tr) done
      (next : Option (List Byte) → History s base tr → Game),
      st.xofs = H.withDigestRegister s D →
      (∀ T r (state : History s base tr), state.xofs = H.withDigestRegister s T →
        state.log = q.logReply r st.log → done T r = next r state) →
      req D q done = (signingCall s tr draw q st).bind fun (r, state) => next r state)
    (pk : List Byte) (prog : C.Program Forgery) (D : DigestMap s) (dev : C.Device)
    (st : History s base tr) (current : st.xofs = H.withDigestRegister s D) :
    C.simLoop s H A pk req prog D dev st.log =
      (ProbOracleComp.runWith (C.programmedCommands s base tr draw) prog
        (dev, st)).bind fun (f, _, state) => PMF.pure (SignedMatrixTrial.newDigestWin
          ⟨state.xofs, A, pk, f, state.log⟩) := by
  induction prog generalizing D dev st with
  | pure f => simp [simLoop, interp_norm, pmf_norm, current]
  | liftBind cmd k ih =>
    rw [show PFunctor.FreeM.liftBind cmd k = (OracleComp.query cmd >>= k) from rfl]
    simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
      OracleComp.sumHandler, PMF.bind_bind]
    rcases cmd with coin | cmd | ask
    · change (ProbComp.unifOracle coin).bind _ = _
      simp only [PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind _ ·) (funext fun i => ih i D dev st current)
    · change (C.deviceCommand (H.withDigestRegister s D) cmd (dev, st.log)).bind _ = _
      simp only [programmedCommands, statefulSigningCommands, deviceCommand, OracleComp.sumHandler,
        PMF.bind_map, Function.comp_def, current]
      apply congrArg (PMF.bind _ ·)
      funext ⟨r, next⟩
      exact ih r D next st current
    · have lhs_eq : C.simLoop s H A pk req (OracleComp.query (Sum.inr (Sum.inr ask)) >>= k)
          D dev st.log = req D ask fun T r =>
            C.simLoop s H A pk req (k r) T dev (ask.logReply r st.log) := rfl
      rw [lhs_eq]
      simp only [programmedCommands, statefulSigningCommands, OracleComp.sumHandler, PMF.bind_map,
        Function.comp_def]
      let doneFn : DigestMap s → Option (List Byte) → Game := fun T r =>
        C.simLoop s H A pk req (k r) T dev (ask.logReply r st.log)
      let nextFn : Option (List Byte) → History s base tr → Game := fun r state =>
        (ProbOracleComp.runWith (C.programmedCommands s base tr draw) (k r)
          (dev, state)).bind fun x =>
          PMF.pure (SignedMatrixTrial.newDigestWin ⟨x.2.2.xofs, A, pk, x.1, x.2.2.log⟩)
      trans (signingCall s tr draw ask st).bind fun (r, state) => nextFn r state
      · refine hreq ask D st doneFn nextFn current fun T r state table log => ?_
        dsimp only [doneFn, nextFn]
        rw [← log]
        refine (ih r T dev state table).trans ?_
        exact congrArg (PMF.bind _) (funext fun ⟨_, _, _⟩ => rfl)
      · simp only [nextFn, ProbOracleComp.runWith, programmedCommands, statefulSigningCommands]

/-- `simulated` produces the same fresh-digest win law as `ProbOracleComp.runWith` under
`programmedCommands` with `freshMaskDraw`. -/
theorem simulated_eq_run (C : QuantumSigningForger) (s : Level) (H base : Xofs)
    (A : PublicMatrix s) (sk : PrivateKey s) (pk : List Byte) (prog : C.Program Forgery)
    (D : DigestMap s) (dev : C.Device) (st : History s base sk.tr)
    (current : st.xofs = H.withDigestRegister s D) :
    C.simulated s H A sk pk prog D dev st.log =
      (ProbOracleComp.runWith (C.programmedCommands s base sk.tr (freshMaskDraw s A sk)) prog
        (dev, st)).bind fun (f, _, state) => PMF.pure (SignedMatrixTrial.newDigestWin
          ⟨state.xofs, A, pk, f, state.log⟩) := by
  rw [simulated_eq_simLoop]
  exact simLoop_eq_run C s H base A sk.tr (freshMaskDraw s A sk)
    (fun D q done => registerRequest s H A sk q D false done)
    (fun q D st done next cur agree =>
      registerRequest_eq_signingCall s H base A sk q D st cur done next agree)
    pk prog D dev st current

private theorem meanAbsDiffAt_evalPure_rep_le (s : Level) (A : PublicMatrix s)
    (m : BitString 512) (D : DigestMap s) (rep : SigningMask s → CommitmentDigest s)
    (cmd : DigestReads s (List.Vector Bool 512)) (hbound : cmd.IsQueryBounded 1)
    (fn : BitString 512 → DigestMap s → Game) :
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal
    let W y := Function.update D (maskCommitmentAddress s A m y) (rep y)
    let point T := BitString.ofList 512 (OracleComp.evalPure T cmd).toList
    PMF.meanAbsDiffAt μ true (fun y => fn (point (W y)) (W y)) (fun y => fn (point D) (W y)) ≤
      δ := by
  classical
  intro μ δ W point
  let bad := {y | OracleComp.evalPure (W y) cmd ≠ OracleComp.evalPure D cmd}
  apply (PMF.meanAbsDiffAt_le_toOuterMeasure μ true _ _ bad _).trans
  · have h := prob_response_changes s A m D cmd hbound
    have le : μ.toOuterMeasure bad ≤
        commitmentGuessProbability s.params (by cases s <;> decide) A := by
      simp only [Nat.cast_one, one_mul] at h
      apply le_trans _ h
      exact μ.toOuterMeasure.mono (fun y (hy : y ∈ bad) => ⟨rep y, hy⟩)
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => PMF.coe_le_one _ _)) le
  · intro y off
    simp only [bad, Set.mem_ofPred_eq, not_not] at off
    simp only [point, off]

-- Charge the representative read once. Conditional on the same representative, both retry loops
-- draw the same sequence of masks and digests. A coinciding terminal write removes the difference.
private theorem registerRequest_gap (s : Level) (H : Xofs) (A : PublicMatrix s)
    (sk : PrivateKey s) (q : SigningQuery) (m : BitString 512) (D : DigestMap s)
    (rep : SigningMask s → CommitmentDigest s) (done : DigestMap s → Option (List Byte) → Game)
    {B : ℝ}
    (tail : ∀ T (value : SigningMask s → CommitmentDigest s) r, PMF.meanAbsDiffAt
      (signingMaskLaw s.params (by cases s <;> decide)) true
      (fun y => done (Function.update T (maskCommitmentAddress s A m y) (value y)) r)
      (fun _ => done T r) ≤ B) :
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal
    let W y := Function.update D (maskCommitmentAddress s A m y) (rep y)
    PMF.meanAbsDiffAt μ true (fun y => registerRequest s H A sk q (W y) false done)
      (fun _ => registerRequest s H A sk q D false done) ≤ δ + B := by
  classical
  intro μ δ W
  unfold registerRequest
  by_cases big : 255 < q.context.length
  · simpa only [big, ↓reduceIte] using
      (tail D rep none).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  simp only [big, ↓reduceIte, installedAttempt_eq]
  let cmd := representativeQuery H s sk.tr (formatMessage q.message q.context)
  let point T := BitString.ofList 512 (OracleComp.evalPure T cmd).toList
  let retry (p : BitString 512) T := runRetries μ (PMF.uniformOfFintype _)
    (maskCommitmentAddress s A p) (attemptResult s H A sk) done false 814 T
  have point_eq T : point T = BitString.ofList 512 ((H.withDigestRegister s T).representativeFromTr
      sk.tr (formatMessage q.message q.context)) := by simp only [point, cmd, eval_rep]
  change PMF.meanAbsDiffAt μ true (fun y => retry _ (W y)) (fun _ => retry _ D) ≤ δ + B
  simp_rw [← point_eq]
  have one : PMF.meanAbsDiffAt μ true (fun y => retry (point (W y)) (W y))
      (fun y => retry (point D) (W y)) ≤ δ :=
    meanAbsDiffAt_evalPure_rep_le s A m D rep cmd (rep_bounded ..) retry
  exact (PMF.meanAbsDiffAt_triangle μ true _ (fun y => retry (point D) (W y)) _).trans
    (add_le_add one (terminalRetries_stable μ _ _ _ done tail 814 D rep))

private theorem simLoop_readout (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (pk : List Byte)
    (req : DigestMap s → SigningQuery → (DigestMap s → Option (List Byte) → Game) → Game)
    (req_read : ∀ q D (done : DigestMap s → Option (List Byte) → C.Device → Game),
      (∀ T r, ∃ M : ReadoutTest C, ∀ d, done T r d = observe M d) →
      ∃ M : ReadoutTest C, ∀ d, req D q (fun T r => done T r d) = observe M d)
    (prog : C.Program Forgery) (D : DigestMap s) (log : List Forgery) :
    ∃ M : ReadoutTest C, ∀ d, C.simLoop s H A pk req prog D d log = observe M d := by
  classical
  induction prog generalizing D log with
  | pure f => exact ⟨POVM.const (SignedMatrixTrial.newDigestWin
      ⟨H.withDigestRegister s D, A, pk, f, log⟩), fun d => by
      simp [simLoop, observe, POVM.measureDensity_const]⟩
  | liftBind cmd k ih =>
    choose M law using ih
    let G := H.withDigestRegister s D
    rcases cmd with coin | cmd | q
    · exact ⟨POVM.mixture (ProbComp.unifOracle coin) (fun i => M i D log), fun d => by
        simp only [simLoop, law, observe, POVM.measureDensity_mixture]⟩
    · simp only [simLoop]
      exact device_readout G cmd log _ (fun r => ⟨M r D log, law r D log⟩)
    · exact req_read q D (fun T r d => C.simLoop s H A pk req (k r) T d (q.logReply r log))
        fun T r => ⟨_, law r T (q.logReply r log)⟩

private theorem registerRequest_readout (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (sk : PrivateKey s) (q : SigningQuery) (D : DigestMap s)
    (done : DigestMap s → Option (List Byte) → C.Device → Game)
    (test : ∀ T r, ∃ M : ReadoutTest C, ∀ d, done T r d = observe M d) :
    ∃ M : ReadoutTest C, ∀ d, registerRequest s H A sk q D false (fun T r => done T r d) =
      observe M d := by
  by_cases big : 255 < q.context.length
  · simpa only [registerRequest, big, ↓reduceIte] using test D none
  · simp only [registerRequest, big, ↓reduceIte]
    exact retries_readout C s H A sk _ done test false 814 D

/-- Pull `simulated` back to a single binary POVM on the incoming quantum device state. -/
theorem simulated_readout (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (sk : PrivateKey s) (pk : List Byte) (prog : C.Program Forgery)
    (D : DigestMap s) (log : List Forgery) :
    ∃ M : ReadoutTest C, ∀ d, C.simulated s H A sk pk prog D d log = observe M d := by
  simp_rw [simulated_eq_simLoop]
  exact simLoop_readout C s H A pk (fun D q done => registerRequest s H A sk q D false done)
    (registerRequest_readout C s H A sk) prog D log

private theorem simLoop_gap (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (pk : List Byte)
    (req : DigestMap s → SigningQuery → (DigestMap s → Option (List Byte) → Game) → Game)
    (req_read : ∀ q D (done : DigestMap s → Option (List Byte) → C.Device → Game),
      (∀ T r, ∃ M : ReadoutTest C, ∀ d, done T r d = observe M d) →
      ∃ M : ReadoutTest C, ∀ d, req D q (fun T r => done T r d) = observe M d)
    (req_gap : ∀ (q : SigningQuery) (m : BitString 512) (D : DigestMap s)
      (rep : SigningMask s → CommitmentDigest s) (done : DigestMap s → Option (List Byte) → Game)
      {B : ℝ},
      (∀ T (value : SigningMask s → CommitmentDigest s) r, PMF.meanAbsDiffAt
        (signingMaskLaw s.params (by cases s <;> decide)) true
        (fun y => done (Function.update T (maskCommitmentAddress s A m y) (value y)) r)
        (fun _ => done T r) ≤ B) →
      PMF.meanAbsDiffAt (signingMaskLaw s.params (by cases s <;> decide)) true
        (fun y => req (Function.update D (maskCommitmentAddress s A m y) (rep y)) q done)
        (fun _ => req D q done) ≤
          (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal + B)
    (m : BitString 512) (prog : C.Program Forgery) {qH n : ℕ}
    (hash : OracleComp.IsCostBounded (fun q => (isXofQuery q).toNat) prog qH)
    (calls : OracleComp.IsCostBounded (fun q => (isSigningCall q).toNat) prog n)
    (D : DigestMap s) (rep : SigningMask s → CommitmentDigest s) (d : C.Device)
    (log : List Forgery) :
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal
    let W y := Function.update D (maskCommitmentAddress s A m y) (rep y)
    PMF.meanAbsDiffAt μ true (fun y => C.simLoop s H A pk req prog (W y) d log)
      (fun _ => C.simLoop s H A pk req prog D d log) ≤ qH * (4 * √δ) + n * δ + 2 * δ := by
  classical
  intro μ δ W
  induction hash generalizing n D rep d log with
  | pure f qH =>
    exact (mean_verify_gap_le s H A m D rep pk f log).trans (le_add_of_nonneg_left (by positivity))
  | liftBind q k qH _ ih =>
    obtain ⟨fits, cont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp calls
    change PMF.meanAbsDiffAt μ true
      (fun y => C.simLoop s H A pk req (.liftBind q k) (W y) d log)
      (fun _ => C.simLoop s H A pk req (.liftBind q k) D d log) ≤ _
    rcases q with coin | cmd | ask
    · simp only [simLoop, isXofQuery, Bool.toNat_false, Nat.add_zero]
      apply PMF.meanAbsDiffAt_bind_le μ (ProbComp.unifOracle coin) true
      exact fun i => ih i (cont i) D rep d log
    · simp only [simLoop]
      let G := H.withDigestRegister s D
      let K y := H.withDigestRegister s (W y)
      let left y r st := C.simLoop s H A pk req (k r) (W y) st log
      let right (_ : SigningMask s) r st := C.simLoop s H A pk req (k r) D st log
      apply (device_meanGap_le μ G K cmd left right d log
        (Q := 4 * √δ) (B := qH * (4 * √δ) + n * δ + 2 * δ)
        (fun y r => C.simLoop_readout s H A pk req req_read (k r) (W y) log) ?_ ?_).trans_eq
      · rw [Nat.cast_add]
        ring
      · intro M
        exact mean_query_gap_of_root μ G K d M ENNReal.toReal_nonneg
          (H.sq_sqrt_readout_after_maskCommitment_le s A m D rep C.addressBits C.responseBytes
            C.workQubits d M true)
      · intro r st
        simpa only [left, right, isSigningCall, Sum.elim_inr, Sum.elim_inl, Bool.toNat_false,
          Nat.sub_zero, δ] using ih r (cont r) D rep st log
    · let done T r := C.simLoop s H A pk req (k r) T d (ask.logReply r log)
      have bound := req_gap ask m D rep done
        (B := qH * (4 * √δ) + ((n - 1 : ℕ) : ℝ) * δ + 2 * δ) (fun T value r => by
          simpa only [isSigningCall, Sum.elim_inr, Sum.elim_inl, Bool.toNat_true, done, δ]
            using ih r (cont r) T value d (ask.logReply r log))
      have len : n = n - 1 + 1 := by
        change 1 ≤ n at fits
        lia
      simp only [simLoop, isXofQuery, Bool.toNat_false, Nat.add_zero]
      apply bound.trans_eq
      conv_rhs => rw [len, Nat.cast_add_one]
      ring

/-- Modifying the digest register at a fresh mask commitment changes `simulated` by at most
`qH * (4 * √δ) + n * δ + 2 * δ` in mean absolute acceptance probability. -/
theorem simulated_gap (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) (sk : PrivateKey s) (pk : List Byte) (m : BitString 512)
    (prog : C.Program Forgery) {qH n : ℕ}
    (hash : OracleComp.IsCostBounded (fun q => (isXofQuery q).toNat) prog qH)
    (calls : OracleComp.IsCostBounded (fun q => (isSigningCall q).toNat) prog n)
    (D : DigestMap s) (rep : SigningMask s → CommitmentDigest s) (d : C.Device)
    (log : List Forgery) :
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) A).toReal
    let W y := Function.update D (maskCommitmentAddress s A m y) (rep y)
    PMF.meanAbsDiffAt μ true (fun y => C.simulated s H A sk pk prog (W y) d log)
      (fun _ => C.simulated s H A sk pk prog D d log) ≤ qH * (4 * √δ) + n * δ + 2 * δ := by
  simp_rw [simulated_eq_simLoop]
  exact simLoop_gap C s H A pk (fun D q done => registerRequest s H A sk q D false done)
    (registerRequest_readout C s H A sk)
    (fun q m D rep done {_B} h => registerRequest_gap s H A sk q m D rep done h)
    m prog hash calls D rep d log

private noncomputable def finiteSupportPMF {A : Type} (p : PMF A) (hp : p.support.Finite) :
    PMF hp.toFinset := by
  classical
  let S : Finset A := hp.toFinset
  have hp0 : ∀ a ∉ S, p a = 0 := fun a ha => by
    simpa only [S, Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] using ha
  have hsum_eq : ∑ a : S, p a.val = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun a => p a), ← p.tsum_coe]
    exact (tsum_eq_sum fun a ha => hp0 a ha).symm
  exact ⟨fun a => p a.val, hsum_eq ▸ hasSum_fintype (fun a : S => p a.val)⟩

private theorem pmf_bind_finiteSupportPMF {A B : Type} (p : PMF A) (hp : p.support.Finite)
    (f : A → PMF B) : p.bind f = (finiteSupportPMF p hp).bind (fun a => f a.val) := by
  classical
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  have hp0 : ∀ a ∉ hp.toFinset, p a = 0 := fun a ha => by
    simpa only [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] using ha
  rw [tsum_eq_sum (s := hp.toFinset) (fun a ha => by simp [hp0 a ha]),
    ← Finset.sum_coe_sort hp.toFinset, tsum_fintype]
  rfl

private theorem pmf_bind_readout {C : QuantumSigningForger} {A : Type} (p : PMF A)
    (hp : p.support.Finite) (body : A → C.Device → Game)
    (hbody : ∀ a, ∃ M : ReadoutTest C, ∀ d, body a d = observe M d) :
    ∃ M : ReadoutTest C, ∀ d, (p.bind fun a => body a d) = observe M d := by
  choose M law using fun a : hp.toFinset => hbody a.val
  refine ⟨POVM.mixture (finiteSupportPMF p hp) M, fun d => ?_⟩
  simp only [pmf_bind_finiteSupportPMF p hp (fun a => body a d), law, observe,
    POVM.measureDensity_mixture]

private noncomputable def publicDrawData (s : Level) (pair : MLDSA.PublicKey s.params)
    (H : Xofs) :
    PMF (Option ((Fin s.params.k → Fin 256 → ℤ) × FixedBytes (digestBytes s) ×
      Option (List Byte))) :=
  (publicDraw s pair H).map (Option.map fun t => (t.point, t.digest, t.reply))

private theorem publicDrawData_support_finite (s : Level) (pair : MLDSA.PublicKey s.params)
    (H : Xofs) : (publicDrawData s pair H).support.Finite := by
  classical
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  unfold publicDrawData publicDraw draw
  simp only [PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind]
  rw [PMF.support_map, PMF.support_bind]
  apply Set.Finite.image
  refine (Set.toFinite _).biUnion fun d _ => ?_
  split
  · rw [PMF.support_bind]
    exact (Set.toFinite _).biUnion fun y _ => by simp
  · next c _ =>
      rw [PMF.support_bind]
      exact (simulateFreshSigningAttempt_support_finite s.params 13 (hintLimit s)
        (by cases s <;> decide) pair c).biUnion fun _ _ => by simp

private theorem findSomeM_publicDrawData_support_finite (s : Level)
    (pair : MLDSA.PublicKey s.params) (H : Xofs) (xs : List ℕ) :
    (xs.findSomeM? (fun _ => publicDrawData s pair H)).support.Finite := by
  induction xs with
  | nil => simp [List.findSomeM?_nil, PMF.monad_pure_eq_pure]
  | cons _ _ ih =>
    rw [List.findSomeM?_cons]
    simp only [PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind]
    rw [PMF.support_bind]
    refine (publicDrawData_support_finite s pair H).biUnion fun o _ => ?_
    cases o with
    | none => exact ih
    | some _ => simp

private theorem publicDrawData_withDigestRegister (s : Level) (pair : MLDSA.PublicKey s.params)
    (H : Xofs) (D : DigestMap s) :
    publicDrawData s pair (H.withDigestRegister s D) = publicDrawData s pair H := by
  unfold publicDrawData publicDraw draw
  simp only [PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  have same := challenge_off H s D d
  split
  · rename_i hG
    rw [hG] at same
    split
    · simp only [PMF.map_bind, PMF.pure_map, Option.map_some]
    · rename_i _ hH
      simp [hH] at same
  · rename_i c₁ hG
    rw [hG] at same
    split
    · rename_i hH
      simp [hH] at same
    · rename_i c₂ hH
      rw [hH] at same
      cases Option.some.inj same
      simp only [PMF.map_bind, PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun out => ?_)
      cases out <;> simp [packTranscript, accepted]

private noncomputable def publicRequest (s : Level) (H : Xofs)
    (pair : MLDSA.PublicKey s.params) (tr : List Byte) (q : SigningQuery)
    (D : DigestMap s) (done : DigestMap s → Option (List Byte) → Game) : Game :=
  if 255 < q.context.length then done D none else
    let m := BitString.ofList 512 ((H.withDigestRegister s D).representativeFromTr tr
      (formatMessage q.message q.context))
    ((List.range 814).findSomeM? (fun _ => publicDrawData s pair H)).bind fun
      | none => done D none
      | some (w, d, r) =>
        done (Function.update D (BitString.ofList _ (commitmentInput s w (List.ofFn m)))
          ((Keccak.fixedBytesEquivBitsLE (digestBytes s)) d)) r

private theorem publicRequest_readout (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (pair : MLDSA.PublicKey s.params) (tr : List Byte) (q : SigningQuery) (D : DigestMap s)
    (done : DigestMap s → Option (List Byte) → C.Device → Game)
    (test : ∀ T r, ∃ M : ReadoutTest C, ∀ d, done T r d = observe M d) :
    ∃ M : ReadoutTest C, ∀ d, publicRequest s H pair tr q D (fun T r => done T r d) =
      observe M d := by
  by_cases big : 255 < q.context.length
  · simpa only [publicRequest, big, ↓reduceIte] using test D none
  · simp only [publicRequest, big, ↓reduceIte]
    set m := BitString.ofList 512 ((H.withDigestRegister s D).representativeFromTr tr
      (formatMessage q.message q.context))
    suffices ∀ xs : List ℕ, ∃ M : ReadoutTest C, ∀ dev,
        ((xs.findSomeM? (fun _ => publicDrawData s pair H)).bind fun
          | none => done D none dev
          | some (w, d, r) => done (Function.update D
              (BitString.ofList _ (commitmentInput s w (List.ofFn m)))
              ((Keccak.fixedBytesEquivBitsLE (digestBytes s)) d)) r dev) = observe M dev from
      this (List.range 814)
    intro xs
    induction xs with
    | nil =>
      simp only [List.findSomeM?_nil, pmf_norm]
      exact test D none
    | cons _ _ ih =>
      rw [List.findSomeM?_cons]
      simp only [PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.bind_bind]
      refine pmf_bind_readout _ (publicDrawData_support_finite s pair H) _ ?_
      rintro (_ | ⟨_, _, r⟩)
      · exact ih
      · simpa only [PMF.pure_bind] using test _ r

private theorem publicRequest_eq_signingCall (s : Level) (H base : Xofs)
    (pair : MLDSA.PublicKey s.params) (tr : List Byte) (q : SigningQuery) (D : DigestMap s)
    (st : History s base tr) (current : st.xofs = H.withDigestRegister s D)
    (done : DigestMap s → Option (List Byte) → Game)
    (next : Option (List Byte) → History s base tr → Game)
    (agree : ∀ T r (state : History s base tr), state.xofs = H.withDigestRegister s T →
      state.log = q.logReply r st.log → done T r = next r state) :
    publicRequest s H pair tr q D done =
      (signingCall s tr (publicDraw s pair) q st).bind fun (r, state) => next r state := by
  classical
  obtain ⟨X, log, writes, hist, exhausted, signed⟩ := st
  change X = H.withDigestRegister s D at current
  subst X
  let G := H.withDigestRegister s D
  let fmt := formatMessage q.message q.context
  let m := BitString.ofList 512 (G.representativeFromTr tr fmt)
  have mEq : List.ofFn m = G.representativeFromTr tr fmt := BitString.ofFn_ofList
    (by simp only [Xofs.representativeFromTr, Keccak.length_bytesToBitsLE, G.h256.length_read])
  by_cases ctx : 255 < q.context.length
  · simp only [publicRequest, signingCall, ctx, ↓reduceIte, pmf_norm]
    exact agree D none _ rfl rfl
  · simp only [publicRequest, signingCall, ctx, ↓reduceIte,
      PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.bind_bind]
    let g₂ : Option ((Fin s.params.k → Fin 256 → ℤ) × FixedBytes (digestBytes s) ×
        Option (List Byte)) → Game := fun
      | none => done D none
      | some (w, d, r) => done (Function.update D
          (BitString.ofList _ (commitmentInput s w (List.ofFn m)))
          ((Keccak.fixedBytesEquivBitsLE (digestBytes s)) d)) r
    have hfind : ∀ (xs : List ℕ) (g₁ : Option (Terminal s G) → Game),
        g₂ none = g₁ none →
        (∀ w : Terminal s G, g₂ (some (w.point, w.digest, w.reply)) = g₁ (some w)) →
        ((xs.findSomeM? (fun _ => publicDrawData s pair H)).bind g₂) =
          ((xs.findSomeM? (fun _ => publicDraw s pair G)).bind g₁) := by
      intro xs g₁ hnone hsome
      induction xs with
      | nil => simp only [List.findSomeM?_nil, PMF.monad_pure_eq_pure, PMF.pure_bind, hnone]
      | cons _ xs ih =>
        rw [List.findSomeM?_cons, List.findSomeM?_cons]
        simp only [PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.bind_bind]
        rw [← publicDrawData_withDigestRegister s pair H D] at ih ⊢
        unfold publicDrawData at ih ⊢
        rw [PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun o => ?_)
        cases o with
        | none => simpa only [Function.comp_def, Option.map_none, PMF.pure_bind] using ih
        | some w => simpa only [Function.comp_def, Option.map_some, PMF.pure_bind] using hsome w
    refine hfind (List.range 814) _ ?_ ?_
    · dsimp only
      rw [PMF.pure_bind]
      exact agree D none _ rfl rfl
    · intro w
      dsimp only
      rw [PMF.pure_bind]
      refine agree _ w.reply _ ?_ rfl
      have length := commitmentInput_length s w.point (μ := List.ofFn m) List.length_ofFn
      rw [Xofs.withDigestRegister_update, BitString.ofFn_ofList length, mEq]

private theorem publicRequest_gap (s : Level) (H : Xofs) (pair : MLDSA.PublicKey s.params)
    (tr : List Byte) (q : SigningQuery) (m : BitString 512) (D : DigestMap s)
    (rep : SigningMask s → CommitmentDigest s) (done : DigestMap s → Option (List Byte) → Game)
    {B : ℝ}
    (tail : ∀ T (value : SigningMask s → CommitmentDigest s) r, PMF.meanAbsDiffAt
      (signingMaskLaw s.params (by cases s <;> decide)) true
      (fun y => done (Function.update T (maskCommitmentAddress s pair.A m y) (value y)) r)
      (fun _ => done T r) ≤ B) :
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) pair.A).toReal
    let W y := Function.update D (maskCommitmentAddress s pair.A m y) (rep y)
    PMF.meanAbsDiffAt μ true (fun y => publicRequest s H pair tr q (W y) done)
      (fun _ => publicRequest s H pair tr q D done) ≤ δ + B := by
  classical
  intro μ δ W
  by_cases big : 255 < q.context.length
  · simpa only [publicRequest, big, ↓reduceIte] using
      (tail D rep none).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  let cmd := representativeQuery H s tr (formatMessage q.message q.context)
  let point T := BitString.ofList 512 (OracleComp.evalPure T cmd).toList
  let call := (List.range 814).findSomeM? (fun _ => publicDrawData s pair H)
  let run (p : BitString 512) T := call.bind fun
    | none => done T none
    | some (w, d, r) => done (Function.update T
        (BitString.ofList _ (commitmentInput s w (List.ofFn p)))
        ((Keccak.fixedBytesEquivBitsLE (digestBytes s)) d)) r
  have point_eq T : point T = BitString.ofList 512 ((H.withDigestRegister s T).representativeFromTr
      tr (formatMessage q.message q.context)) := by simp only [point, cmd, eval_rep]
  have run_eq T : publicRequest s H pair tr q T done = run (point T) T := by
    simp only [publicRequest, big, ↓reduceIte, ← point_eq T, run, call]
  simp_rw [run_eq]
  have one : PMF.meanAbsDiffAt μ true (fun y => run (point (W y)) (W y))
      (fun y => run (point D) (W y)) ≤ δ :=
    meanAbsDiffAt_evalPure_rep_le s pair.A m D rep cmd (rep_bounded ..) run
  have two : PMF.meanAbsDiffAt μ true (fun y => run (point D) (W y))
      (fun _ => run (point D) D) ≤ B := by
    have call_fin := findSomeM_publicDrawData_support_finite s pair H (List.range 814)
    have hrun (T : DigestMap s) : run (point D) T =
        (finiteSupportPMF call call_fin).bind fun a =>
          match a.val with
          | none => done T none
          | some (w, d, r) => done (Function.update T
              (BitString.ofList _ (commitmentInput s w (List.ofFn (point D))))
              ((Keccak.fixedBytesEquivBitsLE (digestBytes s)) d)) r :=
      pmf_bind_finiteSupportPMF call call_fin _
    simp_rw [hrun]
    apply PMF.meanAbsDiffAt_bind_le μ (finiteSupportPMF call call_fin) true
    rintro ⟨(_ | ⟨w, d, r⟩), _⟩
    · exact tail D rep none
    · let i := BitString.ofList s.commitmentInputBits
        (commitmentInput s w (List.ofFn (point D)))
      let v := (Keccak.fixedBytesEquivBitsLE (digestBytes s)) d
      have upd y : Function.update (W y) i v = Function.update (Function.update D i v)
          (maskCommitmentAddress s pair.A m y)
          (if maskCommitmentAddress s pair.A m y = i then v else rep y) := by
        by_cases h : maskCommitmentAddress s pair.A m y = i
        · simp only [W, h, ↓reduceIte, Function.update_idem]
        · simp only [W, h, ↓reduceIte, Function.update_comm h]
      have heq : (fun y => done (Function.update (W y) i v) r) =
          (fun y => done (Function.update (Function.update D i v)
            (maskCommitmentAddress s pair.A m y)
            (if maskCommitmentAddress s pair.A m y = i then v else rep y)) r) :=
        funext fun y => congrArg (fun T => done T r) (upd y)
      rw [heq]
      exact tail (Function.update D i v)
        (fun y => if maskCommitmentAddress s pair.A m y = i then v else rep y) r
  exact (PMF.meanAbsDiffAt_triangle μ true _ (fun y => run (point D) (W y)) _).trans
    (add_le_add one two)

/-- A fresh mask chooses one commitment in the initial SHAKE table. Even when every subsequent
signing request uses the public-pair simulator and updates that same table, replacing this digest
costs at most one classical lookup per request, two for final verification, and four times the
square root of the commitment guess probability per coherent query. Holds for any public key
pair `pair : MLDSA.PublicKey s.params`, with no short secret-key requirement. -/
theorem mean_publicPairSigning_gap_le (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (rho : FixedBytes 32) (pair : MLDSA.PublicKey s.params) (m : BitString 512)
    (D : BitString s.commitmentInputBits → BitString (8 * digestBytes s))
    (replacement : (Fin s.params.ℓ → Poly) → BitString (8 * digestBytes s))
    {qH n : ℕ} (hash : C.XofCallsLe qH) (calls : C.SigningCallsLe n) :
    let μ := signingMaskLaw s.params (by cases s <;> decide)
    let δ := (commitmentGuessProbability s.params (by cases s <;> decide) pair.A).toReal
    let win T := Game.succProbability ((C.publicPairSigning s (H.withDigestRegister s T)
      rho pair).map (·.trial.newDigestWin))
    ∑ y, (μ y).toReal * |(win (Function.update D (maskCommitmentAddress s pair.A m y)
      (replacement y)) : ℝ) - (win D : ℝ)| ≤ 4 * qH * √δ + (n + 2) * δ := by
  intro μ δ win
  let pk := encodePublic s rho.toList pair.t
  let tr := H.h256.readBytes pk 64
  have law : ∀ T, C.simLoop s H pair.A pk (fun D q done => publicRequest s H pair tr q D done)
      (C.program pk) T C.initialDevice [] =
      (C.publicPairSigning s (H.withDigestRegister s T) rho pair).map (·.trial.newDigestWin) := by
    intro T
    let G := H.withDigestRegister s T
    have len : pk.length = 32 + 320 * s.params.k := by
      simp [pk, length_encodePublic, FixedBytes.length_toList]
    have sep : 8 * pk.length ≠ s.commitmentInputBits := by
      rw [len]
      cases s <;> decide
    have key : G.h256.readBytes pk 64 = tr := by
      simp only [G, tr, ExtendableOutput.readBytes, Xofs.withDigestRegister,
        Xofs.withPrefixRegister, Xofs.withPrefixLists, ExtendableOutput.withPrefixes,
        Keccak.length_bytesToBitsLE, sep, ↓reduceIte]
    let st : History s G tr := ⟨G, [], [], .initial, by simp, by simp⟩
    have runs := simLoop_eq_run C s H G pair.A tr (publicDraw s pair)
      (fun D q done => publicRequest s H pair tr q D done)
      (fun q D' st' done next cur agree =>
        publicRequest_eq_signingCall s H G pair tr q D' st' cur done next agree)
      pk (C.program pk) T C.initialDevice st rfl
    change _ = (C.runProgrammed s G pair.A pk (G.h256.readBytes pk 64)
      (publicDraw s pair)).map (·.trial.newDigestWin)
    rw [key]
    simp only [runProgrammed, runSigningProgram, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_map]
    exact runs
  have bound := simLoop_gap C s H pair.A pk (fun D q done => publicRequest s H pair tr q D done)
    (publicRequest_readout C s H pair tr)
    (fun q m' D' rep done {_B} h => publicRequest_gap s H pair tr q m' D' rep done h)
    m (C.program pk) (hash pk) (calls pk) D replacement C.initialDevice []
  simp only [PMF.meanAbsDiffAt, law] at bound
  apply bound.trans_eq
  dsimp only [δ]
  ring

end Cslib.Crypto.MLDSA.FIPS204.QuantumSigningForger
