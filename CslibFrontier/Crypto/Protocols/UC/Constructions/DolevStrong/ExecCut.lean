/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.WordRealize
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for Word-State Dolev–Strong Broadcast

Intermediate step toward `#1212`, advancing `#10521` (and still subject to `#5293`; see the model
boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/WordRealize.lean`, the strict-PPT
word-state Dolev–Strong broadcast protocol `dsWordProtocol n sender t` (adapted from
[DolevStrong1983], §4, Theorem 3, pp. 662–663, over the ideal `fSyncSigWord` hybrid) emulates the
ideal single-sender broadcast functionality `fbc n sender (List Bool)` into the uncapped target
profile `dsWordTarget n Q R`. Because `dsWordTarget` imposes no `Computational.ExecCap`
(`Computational.AdversaryCap` or `Computational.ProtocolCap`) on untruncated `exec`, it does not
exclude environment–simulator echo-doubling interactions on unbounded control ports and does not
supply `Computational.Witness.isPPT_ideal_exec` or `Computational.BoundedEmulation` (`#10521`).

Mirroring the `Computational.Profile.execCut` hardening of joint-state signatures in
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Realize.lean`, this module
adds:

* the simulator-independent source profiles `dsWordExecCutSource` and
  `dsWordExecCutThresholdSource`, requiring `SteadyAdversaryAdmissible` and a uniform
  polynomial-time computable bound on the environment's total per-run `WordInterface.requestCost`;
* the `Computational.Profile.execCut`-hardened ideal target profile `dsWordExecCutTarget` over
  `(fbc n sender (List Bool)).toProtocol`;
* full ideal-side `Computational.ExecCap` (`Computational.AdversaryCap` and
  `Computational.ProtocolCap`) for both `dsWordSim n sender t` and
  `compSim (dsWordSim n sender t) A`, reusing `dsWordSim_isPPT`, `isPPT_compSim_dsWordSim`,
  `isCostBounded_dsWordSim`, `fbc_isPPT`, `Machine.IsPPTFamily.replyCapOn_of_cost`, and
  `isCostBounded_absorbAdversary_of_inv` without duplicating `dsWordSim` or any `PPTCertificate`;
* `Computational.Witness`, `Computational.EmulatesOn`, and uniform closed strict-PPT ideal and real
  untruncated execution theorems (`IsPPT`) for both arbitrary corruption threshold `t`
  (`C.card ≤ t ∨ C = Finset.univ`) and unconditional dishonest majority (`t = n - 1`, arbitrary
  `C : Finset (Fin n)`).

## Proof structure for `Computational.ProtocolCap`

`Computational.AdversaryCap` follows directly from `Machine.IsPPTFamily.replyCapOn_of_cost` applied
to `dsWordSim_isPPT` and `isPPT_compSim_dsWordSim`. For `Computational.ProtocolCap` of
`dsWordSim n sender t` against `fbc n sender (List Bool)`, the proof splits on whether
`sender ∈ C`:

* **Corrupted sender (`sender ∈ C`):** `dsWordSim` never enters its round-`0` `BroadcastBackQ.poll`
  branch, so its encoded state under `encDSWordState` grows by at most
  `dsGrowthConst n t * (|request| + 1)` bits per activation across every untruncated oracle reply
  (`length_stepHonestPartyWord_le`, `length_dsSyncSigStepRouted_le`). Combining this potential bound
  with `isCostBounded_dsWordSim` bounds the total `WordInterface.requestCost` of
  `absorbAdversary C (dsWordSim n sender t) Z`, and `fbc_isPPT` with
  `Machine.IsPPTFamily.replyCapOn_of_cost` yields `Computational.ProtocolCap`.
* **Honest sender (`sender ∉ C`):** against an arbitrary oracle, `dsWordSim`'s round-`0`
  `BroadcastBackQ.poll` could return an arbitrarily long payload that is later forwarded in
  `BroadcastBackQ.corruptBroadcast`, so `absorbAdversary C (dsWordSim n sender t) Z` is not
  unconditionally `OracleComp.IsCostBounded`. Against `fbc` itself, however,
  `BroadcastState.senderCorrupt` remains `false`, so `BroadcastBackQ.corruptBroadcast` is a no-op
  and corrupted-party calls cannot write `BroadcastState.submitted`
  (`BroadcastState.onInput_submitted_of_ne`). Only honest-party queries issued directly by `Z`
  (each of encoded length at most `B (κ, z)`) can set `BroadcastState.submitted`, capping every
  reachable routed reply of `fbc` at `4 * B (κ, z) + 3 * n + 6` bits.

For a composed simulator `compSim (dsWordSim n sender t) A`,
`SteadyAdversaryAdmissible.requestCostBounded` and `isCostBounded_absorbAdversary_of_inv` transport
`Z`'s polynomial-time `requestCost` bound through `absorbAdversary C A` before applying the
`dsWordSim` cap via `Machine.liftRight_comp` and `Machine.link_comp`.

## Scope and model boundary

Every statement lives in this library's fixed-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model over the ideal `fSyncSigWord` hybrid, with
zero computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Fixed `(n, t)` and ideal `fSyncSigWord` setup (`#1212`):** `n ≥ 1` and `t : ℕ` are fixed
  constants, not functions of `κ`, and `dsGrowthConst n t` is exponential in `n * (t + 2)` because
  `dsHybrid` omits the two-value relay cap and per-round deduplication of [DolevStrong1983] (§4,
  Theorem 3); the `O(n²)` communication bound is not claimed. Realizing `fSyncSigWord` from
  cryptographic signatures and a PKI remains outside this module.
* **Adversary restriction (`#5293`):** `dsWordExecCutSource` and `dsWordExecCutThresholdSource`
  restrict general adversaries to `SteadyAdversaryAdmissible` (excluding adversaries whose additive
  state growth depends on `PPTParam.replyBound` or whose per-activation outgoing request cost
  depends on stored state or untruncated replies). `dummyAdversary` is eligible directly via
  `dsWordSource_eligible_dummy`, and `dsWord_execCut_dummy_witness_of_card_le` and
  `dsWord_execCut_dummy_witness` pair `dummyAdversary` directly with `dsWordSim`.
* **Environment request-cost bound and remaining `#10521` gap:** admitted tests require a uniform
  polynomial-time computable bound on `Z`'s total `WordInterface.requestCost` over all (possibly
  untruncated) oracle replies, excluding strict-PPT environments whose outgoing request lengths
  depend on untruncated replies (such as iterative echo-doubling environments). Note also that `fbc`
  is write-once in `BroadcastState.submitted` and `BroadcastState.outcome` (unlike multi-round
  echoing functionalities), while environment–simulator echo-doubling on an unbounded control port
  still violates `Computational.AdversaryCap` under `dsWordTarget` (which also does not supply
  `Computational.Witness.isPPT_ideal_exec`). Full `Computational.BoundedEmulation` and unrestricted
  `Computational.Realizes` without `SteadyAdversaryAdmissible` or the environment request-cost
  bound remain open under `#5293` and `#10521`.
* **Closed execution laws and advice:** `isPPT_ideal_exec_dsWord_execCut_of_card_le`,
  `isPPT_real_exec_dsWord_execCut_of_card_le`, `isPPT_ideal_exec_dsWord_execCut`, and
  `isPPT_real_exec_dsWord_execCut` certify that the untruncated output law (`ProbComp.eval`) is
  realized by one uniform closed strict-PPT machine in `(1^κ, z)` for each fixed
  `(n, sender, t, control, A, C, Z)`; the real-world theorems transfer the ideal-world certificate
  along exact PMF equality `eval_exec_dsWordProtocol_eq_ideal_adv`. `Computational.Close` quantifies
  over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice. Honest
  completeness is `eval_exec_dsWordProtocol_honest_complete`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordExecCutSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordExecCutThresholdSource`: simulator-independent
  request-cost-bounded source profiles for dishonest-majority and threshold-`t` Dolev–Strong.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordExecCutTarget`:
  `Computational.Profile.execCut`-hardened ideal target profile over
  `(fbc n sender (List Bool)).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_dummy_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_admissible_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_emulatesOn_execCut_admissible_of_card_le`:
  arbitrary-threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) `Computational.Profile.execCut`-hardened
  witnesses and emulation carrying full ideal-side `Computational.ExecCap`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_dsWord_execCut_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_dsWord_execCut_of_card_le`: uniform closed
  strict-PPT output laws for untruncated threshold-`t` ideal and real executions.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_emulatesOn_execCut_admissible`: dishonest-majority
  (`t = n - 1`) `Computational.Profile.execCut`-hardened witnesses and emulation across all static
  corruption sets.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_dsWord_execCut`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_dsWord_execCut`: uniform closed strict-PPT
  output laws for untruncated dishonest-majority ideal and real executions.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source and ideal target profiles -/

/-- Library construction (no cited definition): execution-capped source profile for
`dsWordProtocol n sender (n - 1)` over control port `control` (`#1212`, `#5293`, `#10521`). Shares
the network port `dsRoutedNetPort n` and `SteadyAdversaryAdmissible` adversary condition of
`dsWordSource n control` (so `dsWordSource_eligible_dummy` applies definitionally), and requires a
simulator-independent uniform polynomial-time computable bound on the environment's total per-run
`WordInterface.requestCost` over all oracle replies. -/
@[expose] def dsWordExecCutSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R :=
  { dsWordSource n control with
    tester := fun _ _ Z =>
      ∃ B : ℕ × List Bool → ℕ,
        ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (broadcastPartyPort n .bits) control).requestCost
          (Z κ z) (B (κ, z)) }

/-- Library construction (no cited definition): threshold-`t` execution-capped source profile for
`dsWordProtocol n sender t` over control port `control` (`#1212`, `#5293`, `#10521`). Strengthens
`dsWordExecCutSource n control` by restricting static corruption sets to
`C.card ≤ t ∨ C = Finset.univ`. -/
@[expose] def dsWordExecCutThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R :=
  (dsWordExecCutSource n control).andTester fun _ C _ => C.card ≤ t ∨ C = Finset.univ

/-- Library construction (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `(fbc n sender (List Bool)).toProtocol` over control port `control` (`#1212`,
`#10521`). Enforces full ideal-side `Computational.ExecCap` (`Computational.AdversaryCap` and
`Computational.ProtocolCap`) on every admitted test, supplying the premise of
`Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def dsWordExecCutTarget (n : ℕ) [NeZero n] (sender : Fin n) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (BroadcastBackQ n (List Bool)) (BroadcastBackR n (List Bool)) Q R :=
  Computational.Profile.execCut (broadcastPartyPort n .bits) (broadcastBackPort n .bits) control
    (fbc n sender (List Bool)).toProtocol

/-! ### Request-cost transport and ideal-side `ProtocolCap` -/

private abbrev HasPolyRequestCost {n : ℕ} {In Out Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (control : WordPort Q R)
    (Z : Environment n In Out Q R) : Prop :=
  ∃ B : ℕ × List Bool → ℕ,
    ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
    ∀ κ z, OracleComp.IsCostBounded (WordInterface.exec party control).requestCost
      (Z κ z) (B (κ, z))

private theorem hasPolyRequestCost_absorbAdversary {n : ℕ} {In Out NQ NR Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (control : WordPort Q R) {A : Adversary n Q R NQ NR}
    (hA : AdversaryRequestCostBounded net control A) (C : Finset (Fin n))
    (Z : Environment n In Out Q R) (hCost : HasPolyRequestCost party control Z) :
    HasPolyRequestCost party net (absorbAdversary C A Z) := by
  obtain ⟨budget, hpoly, hsends⟩ := hA
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  obtain ⟨B, hB, hZ⟩ := hCost
  let K := 2 * Nat.card (Finset (Fin n)) + 6
  refine ⟨fun p => B p * max 1 (c * (4 * p.1 + K + B p) ^ d), by realize_ppt, fun κ z =>
    isCostBounded_absorbAdversary_of_inv party net control A C Z κ z (B (κ, z))
      (c * (4 * κ + K + B (κ, z)) ^ d) (fun _ => True) (fun _ _ => trivial)
      (fun q s _ hq => ⟨?_, fun _ _ => trivial⟩) (hZ κ z)⟩
  have hstep := hsends ⟨κ, 0, C⟩ (control.query q) s
  rw [control.queryDecoder.decode_enc] at hstep
  refine hstep.mono ((hcd (⟨κ, 0, C⟩, control.query q)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))
  have hcor := length_encFinite_lt C
  dsimp only [K]
  enc_len [encPPTParam_apply, encPPTParamFields]

private theorem liftAdversary_runFrom_sample {n : ℕ} {In Out NQ NR Q R α : Type}
    (M : Machine (netSpec NQ NR) (netSpec Q R)) (m' : ℕ)
    (cont : Fin (m' + 1) → ProbOracleComp (execSpec n In Out Q R) α) (s : M.State) :
    (liftAdversary (Out := Out) M).runFrom (OracleComp.query (Sum.inl m') >>= cont) s =
      ProbOracleComp.sample (.unifFin m') >>= fun u =>
        (liftAdversary (Out := Out) M).runFrom (cont u) s := by
  let LA := liftAdversary (n := n) (In := In) (Out := Out) M
  let sL : LA.State := s
  exact (Machine.runFrom_bind LA (ProbOracleComp.sample (.unifFin m')) cont sL).trans
    (by rw [Machine.runFrom_sample, bind_map_left])

private theorem liftAdversary_runFrom_inl {n : ℕ} {In Out NQ NR Q R α : Type}
    (M : Machine (netSpec NQ NR) (netSpec Q R)) (pq : Fin n × In)
    (cont : Option Out → ProbOracleComp (execSpec n In Out Q R) α) (s : M.State) :
    (liftAdversary (Out := Out) M).runFrom (OracleComp.query (Sum.inr (.inl pq)) >>= cont) s =
      ProbOracleComp.query (Sum.inl pq) >>= fun r =>
        (liftAdversary (Out := Out) M).runFrom (cont r) s := by
  let LA := liftAdversary (n := n) (In := In) (Out := Out) M
  let sL : LA.State := s
  have hL : (LA.handle (.inl pq)).run sL =
      (fun a => (a, sL)) <$> ProbOracleComp.query (Sum.inl pq) := liftAdversary_handle_inl M pq s
  exact (Machine.runFrom_bind LA (ProbOracleComp.query (.inl pq)) cont sL).trans
    (by rw [Machine.runFrom_query, hL, bind_map_left])

private theorem liftAdversary_runFrom_inr {n : ℕ} {In Out NQ NR Q R α : Type}
    (M : Machine (netSpec NQ NR) (netSpec Q R)) (qc : Q)
    (cont : R → ProbOracleComp (execSpec n In Out Q R) α) (s : M.State) :
    (liftAdversary (Out := Out) M).runFrom (OracleComp.query (Sum.inr (.inr qc)) >>= cont) s =
      Machine.liftRightProgram (partySpec n In Out) ((M.handle qc).run s) >>= fun y =>
        (liftAdversary (Out := Out) M).runFrom (cont y.1) y.2 := by
  let LA := liftAdversary (n := n) (In := In) (Out := Out) M
  let sL : LA.State := s
  exact (Machine.runFrom_bind LA (ProbOracleComp.query (.inr qc)) cont sL).trans
    (congrArg (· >>= _) (Machine.runFrom_query LA (.inr qc) sL))

/-- Transport an environment's `WordInterface.requestCost` bound `B` through `absorbAdversary` when
the adversary's state potential `size` grows by at most `(|query| + 1) * G` per activation and its
outgoing request cost is at most `MStep` whenever `size s ≤ Smax`. -/
private theorem isCostBounded_absorbAdversary_of_growth {n : ℕ} {In Out NQ NR Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (control : WordPort Q R) (A : Adversary n Q R NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out Q R) (κ : ℕ) (z : List Bool) (B G Smax MStep : ℕ)
    (size : (A κ C).State → ℕ)
    (hinit : ∀ s ∈ (A κ C).init.eval.support, size s + B * G ≤ Smax)
    (hstep : ∀ q s, size s ≤ Smax →
      OracleComp.IsCostBounded (WordInterface.net net).requestCost
        (((A κ C).handle q).run s) MStep ∧
      ∀ y ∈ OracleComp.support (((A κ C).handle q).run s),
        size y.2 ≤ size s + ((control.query q).length + 1) * G)
    (hZ : OracleComp.IsCostBounded (WordInterface.exec party control).requestCost (Z κ z) B) :
    OracleComp.IsCostBounded (WordInterface.exec party net).requestCost
      (absorbAdversary C A Z κ z) (B * max 1 MStep) := by
  let iI := WordInterface.exec party net
  let M := max 1 MStep
  have hrun : ∀ {α : Type} {prog : ProbOracleComp (execSpec n In Out Q R) α} {k : ℕ},
      OracleComp.IsCostBounded (WordInterface.exec party control).requestCost prog k →
      ∀ s : (A κ C).State, size s + k * G ≤ Smax →
        OracleComp.IsCostBounded iI.requestCost
          ((liftAdversary (Out := Out) (A κ C)).runFrom prog s) (k * M) := by
    intro α prog k hbk
    induction hbk with
    | pure _ _ => exact fun _ _ => .pure _ _
    | liftBind op cont k _ ih =>
      intro s hs
      rcases op with m' | (pq | qc)
      · exact (liftAdversary_runFrom_sample (Out := Out) (A κ C) m' cont s).symm ▸
          ((ProbOracleComp.isCostBounded_sample (spec := protocolSpec n In Out NQ NR)
            (fun q => (iI.request q).length + 1) _).bind fun u => ih u s hs).mono
            (Nat.zero_add _).le
      · have hs' : size s + (k + ((party.query pq).length + 1)) * G ≤ Smax := hs
        rw [Nat.add_mul] at hs'
        have hcM := Nat.le_mul_of_pos_right ((party.query pq).length + 1) (le_max_left 1 MStep)
        have hstepL : OracleComp.IsCostBounded iI.requestCost
            (ProbOracleComp.query (Sum.inl pq) >>= fun r =>
              (liftAdversary (Out := Out) (A κ C)).runFrom (cont r) s)
            (k * M + ((party.query pq).length + 1)) :=
          OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl pq))
            (fun r => (liftAdversary (Out := Out) (A κ C)).runFrom (cont r) s)
            (k * M) fun r => ih r s (by omega)
        exact (liftAdversary_runFrom_inl (Out := Out) (A κ C) pq cont s).symm ▸
          hstepL.mono ((Nat.add_le_add_left hcM _).trans_eq (Nat.add_mul k _ M).symm)
      · have hs' : size s + (k + ((control.query qc).length + 1)) * G ≤ Smax := hs
        rw [Nat.add_mul] at hs'
        obtain ⟨hb, hgr⟩ := hstep qc s (by omega)
        refine (liftAdversary_runFrom_inr (Out := Out) (A κ C) qc cont s).symm ▸
          (OracleComp.IsCostBounded.bind_on_support
            (isCostBounded_liftRightProgram (WordInterface.net party) (WordInterface.net net) hb)
            fun y hy => ih y.1 y.2 ?_).mono ?_
        · simp only [Machine.liftRightProgram, OracleComp.support,
            OracleComp.supportWith_interpret] at hy
          have hsy := hgr y (OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _) _ hy)
          omega
        · have hM := (le_max_right 1 MStep).trans
            (Nat.le_mul_of_pos_left M (Nat.succ_pos (control.query qc).length))
          exact (Nat.add_le_add_right hM _).trans_eq
            ((Nat.add_comm _ _).trans (Nat.add_mul k _ M).symm)
  exact (OracleComp.IsCostBounded.bind_on_support
    (ProbOracleComp.isCostBounded_sample (spec := protocolSpec n In Out NQ NR)
      (fun q => (iI.request q).length + 1) _) fun s hs =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (hrun hZ s (hinit s (ProbOracleComp.support_sample _ ▸ hs)))).mono (Nat.zero_add _).le

private theorem length_dsWordSim_step_of_mem {n : ℕ} [NeZero n] (sender : Fin n) (t κ : ℕ)
    {C : Finset (Fin n)} (hsender : sender ∈ C)
    (q : RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
    (s : DSWordSimState n)
    (y : RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)) × DSWordSimState n)
    (hy : y ∈ OracleComp.support (((dsWordSim n sender t κ C).handle q).run s)) :
    (encDSWordState n t sender (DSWordSimState.equivWordState n y.2)).length ≤
      (encDSWordState n t sender (DSWordSimState.equivWordState n s)).length +
        (((dsRoutedNetPort n).query q).length + 1) * dsGrowthConst n t := by
  rcases q with _ | ⟨⟨i⟩⟩ | subQ
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact Nat.le_add_right _ _
  · dsimp only [dsWordSim, StateT.run] at hy
    split_ifs at hy with hi hr0
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact Nat.le_add_right _ _
    · exact absurd (hr0.2.2 ▸ hsender) hi
    · supp_cases hy with ⟨_, -, _, -, rfl⟩
      exact (length_stepHonestPartyWord_le (t := t) sender i (s.hybrid, s.syncSig)).trans
        (Nat.le_add_right _ _)
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact (length_stepHonestPartyWord_le (t := t) sender i (s.hybrid, s.syncSig)).trans
        (Nat.le_add_right _ _)
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    have hq : ((syncSigIdealNetPort n).query subQ).length + 2 =
        ((dsRoutedNetPort n).query (.inr (.inr subQ))).length := rfl
    refine (length_dsSyncSigStepRouted_le (t := t) sender C subQ (s.hybrid, s.syncSig)).2.trans ?_
    rw [Nat.mul_comm (dsGrowthConst n t)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

private theorem protocolCap_fbc_dsWordSim_of_mem (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {C : Finset (Fin n)} (hsender : sender ∈ C)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (hCost : HasPolyRequestCost (broadcastPartyPort n .bits) (dsRoutedNetPort n) Z) :
    Computational.ProtocolCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits)
      (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) C Z := by
  obtain ⟨B, hB, hZ⟩ := hCost
  let s₀ : DSWordSimState n := { syncSig := { corrupt := C } }
  let S₀ : ℕ := (encDSWordState n t sender (DSWordSimState.equivWordState n s₀)).length
  let G : ℕ := dsGrowthConst n t
  have _ : ComputableInPolyTime (fun _ : ℕ × List Bool => S₀)
      (encProd encUnary encBits) encUnary := .const S₀
  refine ((fbc_isPPT sender .bits).toProtocol.corruptRouter
    (WordPort.computable_partyIndex (broadcastInputPort .bits))).replyCapOn_of_cost C
    (absorbAdversary C (dsWordSim n sender t) Z)
    ⟨fun p => B p * max 1 (S₀ + B p * G + n + 6), by realize_ppt, fun κ z =>
      isCostBounded_absorbAdversary_of_growth (broadcastPartyPort n .bits)
        (broadcastRoutedNetPort n) (dsRoutedNetPort n) (dsWordSim n sender t) C Z κ z
        (B (κ, z)) G (S₀ + B (κ, z) * G) (S₀ + B (κ, z) * G + n + 6)
        (fun s => (encDSWordState n t sender (DSWordSimState.equivWordState n s)).length)
        (fun s hs => by
          obtain rfl := (PMF.mem_support_pure_iff s₀ s).mp hs
          exact le_rfl)
        (fun q s hs => ⟨(isCostBounded_dsWordSim n sender t κ C q s).mono (by omega),
          length_dsWordSim_step_of_mem sender t κ hsender q s⟩)
        (hZ κ z)⟩

private theorem queriesSatisfy_absorbAdversary_party_le {n : ℕ} {In Out NQ NR Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (control : WordPort Q R)
    (A : Adversary n Q R NQ NR) (C : Finset (Fin n)) (Z : Environment n In Out Q R)
    (κ : ℕ) (z : List Bool) (B : ℕ)
    (hZ : OracleComp.IsCostBounded (WordInterface.exec party control).requestCost (Z κ z) B) :
    (absorbAdversary C A Z κ z).QueriesSatisfy
      (Sum.elim (fun pq => (party.query pq).length ≤ B) fun _ => True) := by
  have hqs : ∀ {α : Type} {prog : ProbOracleComp (execSpec n In Out Q R) α} {k : ℕ},
      OracleComp.IsCostBounded (WordInterface.exec party control).requestCost prog k →
      k ≤ B →
      prog.QueriesSatisfy (Sum.elim (fun pq => (party.query pq).length ≤ B) fun _ => True) := by
    intro α prog k hbk
    induction hbk with
    | pure _ _ => exact fun _ => .pure _
    | liftBind op _ k _ ih =>
      intro hk
      refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun a => ih a (by omega)⟩
      rcases op with _ | (pq | _)
      · trivial
      · have hk' : k + ((party.query pq).length + 1) ≤ B := hk
        exact show (party.query pq).length ≤ B by omega
      · trivial
  exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun s =>
    (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (queriesSatisfy_liftAdversary_runFrom (A κ C) (fun _ h => h) (fun _ => trivial)
        (Z κ z) (hqs hZ le_rfl) s)

private structure HonestFbcBounded {n : ℕ} (B : ℕ) (s : BroadcastState n (List Bool)) : Prop where
  honest : s.senderCorrupt = false
  submitted : (encSilentOption encBits s.submitted).length ≤ B
  outcome : (encSilentOption encBits (s.outcome.getD none)).length ≤ B

private theorem HonestFbcBounded.onInput {n : ℕ} [NeZero n] {B : ℕ}
    {s : BroadcastState n (List Bool)} (hs : HonestFbcBounded B s)
    (sender i : Fin n) (x : BroadcastInput (List Bool))
    (hq : i = sender → ((broadcastPartyPort n .bits).query (i, x)).length ≤ B) :
    ((broadcastPartyPort n .bits).reply (s.onInput sender i x).1).length ≤ B + 1 ∧
      HonestFbcBounded B (s.onInput sender i x).2 := by
  cases x with
  | broadcast m =>
    dsimp only [BroadcastState.onInput]
    split_ifs with h
    · refine ⟨Nat.zero_le _, hs.honest, ?_, hs.outcome⟩
      have hlen := hq h.1
      change (encProd (encFinEnum (Fin n)) (encSilentOption encBits) (i, some m)).length ≤ B at hlen
      enc_len at hlen ⊢
    · exact ⟨Nat.zero_le _, hs⟩
  | poll =>
    dsimp only [BroadcastState.onInput]
    split_ifs
    · refine ⟨?_, hs⟩
      cases ho : s.outcome with
      | none => exact Nat.zero_le _
      | some o =>
        have hout := hs.outcome
        rw [ho, Option.getD_some] at hout
        exact Nat.succ_le_succ hout
    · exact ⟨Nat.zero_le _, hs⟩

private theorem HonestFbcBounded.onBackdoor {n : ℕ} [NeZero n] {B : ℕ}
    {s : BroadcastState n (List Bool)} (hs : HonestFbcBounded B s)
    (bq : BroadcastBackQ n (List Bool)) :
    ((broadcastBackPort n .bits).reply (s.onBackdoor bq).1).length ≤ 4 * B + 3 * n + 5 ∧
      HonestFbcBounded B (s.onBackdoor bq).2 := by
  cases bq with
  | poll =>
    refine ⟨?_, hs⟩
    have hset := length_broadcastPartySetDecoder s.delivered
    have hsub := hs.submitted
    have hout := hs.outcome
    change (encSilentOption (encProd (encSilentOption encBits)
      (encProd (encSilentOption (encSilentOption encBits))
        ((broadcastPartySetEquiv n).toEmbedding.trans (encFinFn n encBool))))
      (some (s.submitted, s.outcome, s.delivered))).length ≤ _
    cases ho : s.outcome with
    | none =>
      rw [ho, Option.getD_none] at hout
      enc_len [hset]
    | some o =>
      rw [ho, Option.getD_some] at hout
      enc_len [hset]
  | finalize =>
    cases hsub : s.submitted with
    | none =>
      simp only [BroadcastState.onBackdoor, hsub]
      exact ⟨Nat.zero_le _, hs⟩
    | some m =>
      have hm : (encSilentOption encBits (some m)).length ≤ B := hsub ▸ hs.submitted
      simp only [BroadcastState.onBackdoor, hsub]
      split_ifs
      · exact ⟨Nat.zero_le _, hs.honest, hm, hm⟩
      · exact ⟨Nat.zero_le _, hs⟩
  | corruptBroadcast _ =>
    simp only [BroadcastState.onBackdoor, hs.honest, Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨Nat.zero_le _, hs⟩
  | deliver _ =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs
    · exact ⟨Nat.zero_le _, hs.honest, hs.submitted, hs.outcome⟩
    · exact ⟨Nat.zero_le _, hs⟩

private theorem repliesFitOn_routed_fbc_honest {n : ℕ} [NeZero n] (sender : Fin n)
    (κ b B : ℕ) {C : Finset (Fin n)} (hsender : sender ∉ C) {α σ : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : BroadcastProg n (List Bool) α)
    (hprog : prog.QueriesSatisfy
      (Sum.elim (fun pq => ((broadcastPartyPort n .bits).query pq).length ≤ B) fun _ => True))
    (s : BroadcastState n (List Bool)) (hs : HonestFbcBounded B s) (sO : σ) :
    RepliesFitOn (corruptRouter C ((fbc n sender (List Bool)).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec (broadcastPartyPort n .bits) (broadcastRoutedNetPort n)) b
      (4 * B + 3 * n + 6) oracle prog s sO := by
  let m := corruptRouter C ((fbc n sender (List Bool)).toProtocol κ C)
  have hl : ∀ i x (s : BroadcastState n (List Bool)),
      (m.handle (.inl (i, x))).run s = pure (if i ∈ C then (none, s) else s.onInput sender i x) :=
    (fbc n sender (List Bool)).corruptRouter_handle_inl_run_pure κ C fun _ _ _ => rfl
  have hr : ∀ q (s : BroadcastState n (List Bool)),
      (m.handle (.inr q)).run s =
        pure (routedPure C (BroadcastState.onInput sender) BroadcastState.onBackdoor q s) :=
    (fbc n sender (List Bool)).corruptRouter_handle_inr_run_pure κ C
      (fun _ _ _ => rfl) fun _ _ => rfl
  induction prog generalizing s sO with
  | pure a => exact .pure (m := m) a s sO
  | liftBind op cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rcases op with _ | (⟨i, x⟩ | (⟨i, x⟩ | bq))
    · exact .coin fun a => ih a (hcont a) s hs sO
    · by_cases hi : i ∈ C
      · exact .query_of_run_eq_pure (m := m) (.inl (i, x)) s s
          ((hl i x s).trans (congrArg pure (ite_eq_left hi))) (Nat.zero_le _)
          (ih none (hcont none) s hs sO)
      · obtain ⟨hlen, hs'⟩ := hs.onInput sender i x fun _ => hq
        exact .query_of_run_eq_pure (m := m) (.inl (i, x)) s (s.onInput sender i x).2
          ((hl i x s).trans (congrArg pure (ite_eq_right hi))) (hlen.trans (by omega))
          (ih _ (hcont _) _ hs' sO)
    · by_cases hi : i ∈ C
      · obtain ⟨hlen, hs'⟩ := hs.onInput sender i x fun heq => absurd (heq ▸ hi) hsender
        exact .query_of_run_eq_pure (m := m) (.inr (.inl (i, x))) s (s.onInput sender i x).2
          ((hr (.inl (i, x)) s).trans (congrArg pure (routedPure_inl_of_mem _ _ hi x s)))
          ((Nat.succ_le_succ hlen).trans (by omega)) (ih _ (hcont _) _ hs' sO)
      · exact .query_of_run_eq_pure (m := m) (.inr (.inl (i, x))) s s
          ((hr (.inl (i, x)) s).trans (congrArg pure (routedPure_inl_of_notMem _ _ hi x s)))
          (show 1 ≤ 4 * B + 3 * n + 6 by omega) (ih _ (hcont _) s hs sO)
    · obtain ⟨hlen, hs'⟩ := hs.onBackdoor bq
      exact .query_of_run_eq_pure (m := m) (.inr (.inr bq)) s (s.onBackdoor bq).2
        ((hr (.inr bq) s).trans (congrArg pure (routedPure_inr _ _ _ bq s)))
        (Nat.succ_le_succ hlen) (ih _ (hcont _) _ hs' sO)

private theorem protocolCap_fbc_of_sender_notMem (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    (S : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (BroadcastBackQ n (List Bool)) (BroadcastBackR n (List Bool)) Q R)
    {C : Finset (Fin n)} (hsender : sender ∉ C)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R)
    (hCost : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    Computational.ProtocolCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits)
      (fbc n sender (List Bool)).toProtocol S C Z := by
  obtain ⟨B, hB, hZ⟩ := hCost
  refine ⟨fun e => 4 * B (e.secParam, e.aux) + 3 * n + 6, by realize_ppt,
    fun e _ oracle sO s hs => ?_⟩
  have hs0 : s = ({ senderCorrupt := decide (sender ∈ C) } : BroadcastState n (List Bool)) :=
    (PMF.mem_support_pure_iff _ s).mp hs
  subst hs0
  exact repliesFitOn_routed_fbc_honest sender e.secParam e.replyBound (B (e.secParam, e.aux))
    hsender oracle _
    (queriesSatisfy_absorbAdversary_party_le (broadcastPartyPort n .bits) control S C Z
      e.secParam e.aux (B (e.secParam, e.aux)) (hZ e.secParam e.aux))
    _ ⟨decide_eq_false hsender, Nat.zero_le _, Nat.zero_le _⟩ sO

private theorem protocolCap_fbc_dsWordSim_of_cost (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (hCost : HasPolyRequestCost (broadcastPartyPort n .bits) (dsRoutedNetPort n) Z) :
    Computational.ProtocolCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits)
      (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) C Z := by
  by_cases hs : sender ∈ C
  · exact protocolCap_fbc_dsWordSim_of_mem n sender t hs Z hCost
  · exact protocolCap_fbc_of_sender_notMem n sender (dsRoutedNetPort n)
      (dsWordSim n sender t) hs Z hCost

private theorem protocolCap_fbc_compSim_dsWordSim_of_cost (n : ℕ) [NeZero n] (sender : Fin n)
    (t : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : AdversaryRequestCostBounded (dsRoutedNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R)
    (hCost : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    Computational.ProtocolCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits)
      (fbc n sender (List Bool)).toProtocol (compSim (dsWordSim n sender t) A) C Z := by
  have hAbsEq : absorbAdversary C (compSim (dsWordSim n sender t) A) Z =
      absorbAdversary C (dsWordSim n sender t) (absorbAdversary C A Z) :=
    funext fun κ => funext fun z => by
      dsimp only [absorbAdversary, compSim, liftAdversary]
      rw [Machine.liftRight_comp, Machine.link_comp]
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (dsWordSim n sender t) A) Z)
  rw [hAbsEq]
  exact protocolCap_fbc_dsWordSim_of_cost n sender t C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      control hA C Z hCost)

/-! ### Arbitrary-threshold `t` execution-capped emulation and closed execution PPT -/

/-- Intermediate step toward `#1212`, advancing `#10521` (fixed `(n, t)` over ideal `fSyncSigWord`;
`dummyAdversary` only; environment `WordInterface.requestCost` bound; static-corruption pull-based
word-port model, not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened witness pairing
`dummyAdversary` directly with `dsWordSim n sender t` for arbitrary threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`), carrying full ideal-side `Computational.ExecCap` into
`dsWordExecCutTarget`. -/
theorem dsWord_execCut_dummy_witness_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    Computational.Witness (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      (dsWordExecCutThresholdSource n t (dsRoutedNetPort n))
      (dsWordExecCutTarget n sender (dsRoutedNetPort n))
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol
      (dummyAdversary n _ _) (dsWordSim n sender t) :=
  (dsWordDummyWitness_of_card_le n sender t).mono id
    (fun _ _ hZ => ⟨hZ.1, hZ.2.2⟩)
    (fun C Z hZ _ =>
      ⟨hZ.1,
        ((dsWordSim_isPPT n sender t).liftAdversary
          (party := broadcastPartyPort n .bits)).replyCapOn_of_cost C Z hZ.2.1,
        protocolCap_fbc_dsWordSim_of_cost n sender t C Z hZ.2.1⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over ideal
`fSyncSigWord`; `SteadyAdversaryAdmissible`, `#5293`; environment `WordInterface.requestCost` bound;
not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened witness pairing any
`dsWordExecCutThresholdSource`-eligible adversary `A` with `compSim (dsWordSim n sender t) A` for
arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`), carrying full ideal-side
`Computational.ExecCap` into `dsWordExecCutTarget`. -/
theorem dsWord_execCut_admissible_witness_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (broadcastPartyPort n .bits) control
      (dsWordExecCutThresholdSource n t control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSim n sender t) A) :=
  (dsWordWitness_of_card_le n sender t control hA).mono id
    (fun _ _ hZ => ⟨hZ.1, hZ.2.2⟩)
    (fun C Z hZ _ =>
      ⟨hZ.1,
        ((isPPT_compSim_dsWordSim n sender t hA.2).liftAdversary
          (party := broadcastPartyPort n .bits)).replyCapOn_of_cost C Z hZ.2.1,
        protocolCap_fbc_compSim_dsWordSim_of_cost n sender t control
          hA.2.requestCostBounded C Z hZ.2.1⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over ideal
`fSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of [DolevStrong1983]
Theorem 3; `SteadyAdversaryAdmissible`, `#5293`; environment `WordInterface.requestCost` bound; not
ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened uniform strict-PPT
`Computational.EmulatesOn` of `(fbc n sender (List Bool)).toProtocol` by
`dsWordProtocol n sender t` for arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) over any
control port `control`. -/
theorem dsWord_emulatesOn_execCut_admissible_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (broadcastPartyPort n .bits) control
      (dsWordExecCutThresholdSource n t control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol :=
  fun _ hA => ⟨_, dsWord_execCut_admissible_witness_of_card_le n sender t control hA⟩

/-- Under `dsWordExecCutThresholdSource n t control`, the output law (`ProbComp.eval`) of the
untruncated ideal execution of `(fbc n sender (List Bool)).toProtocol` with
`compSim (dsWordSim n sender t) A` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)`, via `Computational.Witness.isPPT_ideal_exec` and `fbc_isPPT` (`#1212`, `#5293`,
`#10521`; fixed `(n, sender, t, control, A, C, Z)`, not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_dsWord_execCut_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutThresholdSource n t control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutThresholdSource n t control).Tests
      (broadcastPartyPort n .bits) control A C Z) :
    IsPPT encBool (fun κ z => exec (fbc n sender (List Bool)).toProtocol
      (compSim (dsWordSim n sender t) A) C Z κ z) :=
  (dsWord_execCut_admissible_witness_of_card_le n sender t control hA).isPPT_ideal_exec rfl
    (fun h => ((Computational.Profile.tests_execCut_iff (broadcastPartyPort n .bits)
      (broadcastBackPort n .bits) control (fbc n sender (List Bool)).toProtocol _ C Z).mp h).2)
    (WordPort.computable_partyIndex (broadcastInputPort .bits))
    (fbc_isPPT sender .bits).toProtocol hZ

/-- Under `dsWordExecCutThresholdSource n t control`, the output law (`ProbComp.eval`) of the
untruncated real execution of `dsWordProtocol n sender t` with `A` is realized by one uniform closed
strict-PPT machine in `(1^κ, z)`, transferred from `isPPT_ideal_exec_dsWord_execCut_of_card_le` via
`eval_exec_dsWordProtocol_eq_ideal_adv` (`#1212`, `#5293`, `#10521`; fixed
`(n, sender, t, control, A, C, Z)`, ideal `fSyncSigWord` setup, not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_dsWord_execCut_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutThresholdSource n t control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutThresholdSource n t control).Tests
      (broadcastPartyPort n .bits) control A C Z) :
    IsPPT encBool (fun κ z => exec (dsWordProtocol n sender t) A C Z κ z) :=
  (isPPT_ideal_exec_dsWord_execCut_of_card_le n sender t control hA C hZ).congr fun κ z =>
    (eval_exec_dsWordProtocol_eq_ideal_adv sender t A C hZ.2.2 Z κ z).symm

/-! ### Dishonest-majority (`t = n - 1`) execution-capped emulation and closed execution PPT -/

/-- Intermediate step toward `#1212`, advancing `#10521` (fixed `n ≥ 1` over ideal `fSyncSigWord`;
`dummyAdversary` only; environment `WordInterface.requestCost` bound; not ITM UC [Canetti2020]):
dishonest-majority (`t = n - 1`) `Computational.Profile.execCut`-hardened witness pairing
`dummyAdversary` directly with `dsWordSim n sender (n - 1)` across all static corruption sets
`C : Finset (Fin n)`, carrying full ideal-side `Computational.ExecCap`. -/
theorem dsWord_execCut_dummy_witness (n : ℕ) [NeZero n] (sender : Fin n) :
    Computational.Witness (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      (dsWordExecCutSource n (dsRoutedNetPort n))
      (dsWordExecCutTarget n sender (dsRoutedNetPort n))
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      (dummyAdversary n _ _) (dsWordSim n sender (n - 1)) :=
  (dsWord_execCut_dummy_witness_of_card_le n sender (n - 1)).mono id
    (fun C _ hZ => ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1` over ideal
`fSyncSigWord`; `SteadyAdversaryAdmissible`, `#5293`; environment `WordInterface.requestCost` bound;
not ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`)
`Computational.Profile.execCut`-hardened witness pairing any `dsWordExecCutSource`-eligible
adversary `A` with `compSim (dsWordSim n sender (n - 1)) A` across all static corruption sets
`C : Finset (Fin n)`, carrying full ideal-side `Computational.ExecCap`. -/
theorem dsWord_execCut_admissible_witness (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutSource n control).Eligible control A) :
    Computational.Witness (broadcastPartyPort n .bits) control
      (dsWordExecCutSource n control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSim n sender (n - 1)) A) :=
  (dsWord_execCut_admissible_witness_of_card_le n sender (n - 1) control hA).mono id
    (fun C _ hZ => ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1` over ideal
`fSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of [DolevStrong1983]
Theorem 3; `SteadyAdversaryAdmissible`, `#5293`; environment `WordInterface.requestCost` bound; not
ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) `Computational.Profile.execCut`-hardened
uniform strict-PPT `Computational.EmulatesOn` of `(fbc n sender (List Bool)).toProtocol` by
`dsWordProtocol n sender (n - 1)` across all static corruption sets `C : Finset (Fin n)` over any
control port `control`. -/
theorem dsWord_emulatesOn_execCut_admissible (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (broadcastPartyPort n .bits) control
      (dsWordExecCutSource n control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol :=
  fun _ hA => ⟨_, dsWord_execCut_admissible_witness n sender control hA⟩

/-- Under `dsWordExecCutSource n control`, the output law (`ProbComp.eval`) of the untruncated
dishonest-majority (`t = n - 1`) ideal execution of `(fbc n sender (List Bool)).toProtocol` with
`compSim (dsWordSim n sender (n - 1)) A` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)` for every static corruption set `C : Finset (Fin n)` (`#1212`, `#5293`, `#10521`; fixed
`(n, sender, control, A, C, Z)`, not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_dsWord_execCut (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutSource n control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutSource n control).Tests (broadcastPartyPort n .bits) control A C Z) :
    IsPPT encBool (fun κ z => exec (fbc n sender (List Bool)).toProtocol
      (compSim (dsWordSim n sender (n - 1)) A) C Z κ z) :=
  isPPT_ideal_exec_dsWord_execCut_of_card_le n sender (n - 1) control hA C
    ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩

/-- Under `dsWordExecCutSource n control`, the output law (`ProbComp.eval`) of the untruncated
dishonest-majority (`t = n - 1`) real execution of `dsWordProtocol n sender (n - 1)` with `A` is
realized by one uniform closed strict-PPT machine in `(1^κ, z)` for every static corruption set
`C : Finset (Fin n)` (`#1212`, `#5293`, `#10521`; fixed `(n, sender, control, A, C, Z)`, ideal
`fSyncSigWord` setup, not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_dsWord_execCut (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutSource n control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutSource n control).Tests (broadcastPartyPort n .bits) control A C Z) :
    IsPPT encBool (fun κ z => exec (dsWordProtocol n sender (n - 1)) A C Z κ z) :=
  isPPT_real_exec_dsWord_execCut_of_card_le n sender (n - 1) control hA C
    ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩

end Cslib.Crypto.Protocols.UC.DolevStrong

end
