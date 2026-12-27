/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped UC Emulation for `n`-Party Homomorphic Commitment

`AuthGMWMultiParty.MultiHComWordRealize` emulates `fMultiHComWord n cap` by
`multiHComWordProtocol n cap` over ideal pairwise `fHCom2Word` sessions, into the uncapped target
`multiHComTarget`, which imposes no `Computational.ExecCap` on the untruncated ideal execution
(#10521). This module restates the emulation into the `Computational.Profile.execCut` target
`multiHComExecCutTarget` and shows that both untruncated executions have uniform strict-PPT output
laws (#1212).

## Where the caps come from

* **Ideal `ProtocolCap`.** `fMultiHComWord n cap` echoes the queried slot index or index list in its
  `committed` and `openedLin` replies. Its replies are therefore not globally bounded: they encode
  in at most `2 * |q| + 4` bits (`length_reply_multiHComPartyPort_le`,
  `length_reply_multiHComBackPort_le`), which grows with the request `q`. So `ProtocolCap` is a real
  obligation, `tests_multiHComExecCutTarget_iff` keeps both halves of `Computational.ExecCap`, and
  `protocolCap_fMultiHComWord_of_cost` needs a bound on the requests that reach the functionality.
* **`AdversaryCap`.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment that feeds replies back as requests can double their length in
  each round. The source profile `multiHComExecCutSource` therefore asks for a polynomial-time bound
  on the total `WordInterface.requestCost` of the environment, a condition on the environment
  alone.
* **Transport to the functionality.** `execCap_fMultiHComWord_of_cost` holds for every strict-PPT
  simulator that is `AdversaryRequestCostBounded`, because absorbing it into the environment keeps
  the request cost polynomial. This covers `multiHComSimWord n cap`, and applying the transport
  twice covers `compSim (multiHComSimWord n cap) A`.
* **Real side.** `execCap_multiHComWordProtocol_of_cost` transports the same bound through any
  `AdversaryRequestCostBounded` adversary (in particular, any `SteadyAdversaryAdmissible` one).

The statistical error is that of `advantage_multiHComWord_compSim_le`, namely
`multiHComErr n cap C κ`: the simulators are unchanged, and only the admitted environments and the
obligations on the ideal side differ.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed. The remaining restrictions are:
* **Implicit broadcast and synchronous abort (#1212):** `multiHComHybridWord` keeps its control
  messages in the shared write-once transcript `MultiHComHybridWordState.pub`, which acts as a
  non-equivocating authenticated broadcast, and aborts all honest parties at once through
  `MultiHComHybridWordState.setAbortAll`, whatever the corruption set. Neither is realized from
  `fbc` or from point-to-point channels. The suffix `_of_implicitBroadcast` marks the witnesses and
  the emulation theorem that depend on these two stand-ins.
* **Hybrid model (#1212):** the pairwise `fHCom2Word (multiHComPairCap n cap)` sessions are ideal
  functionalities, not realizations of them.
* **Adversaries (#5293):** `SteadyAdversaryAdmissible`, as in `multiHComSource`.
* **Environments (#10521):** the request-cost bound above, on every sequence of replies and not only
  on reachable ones. It excludes some strict-PPT environments that `multiHComSource` admits.
* **Party count:** `n ≥ 1` is a constant, not a function of `κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComExecCutSource`: `multiHComSource` with a polynomial-time bound
  on the request cost of the environment.
* `Cslib.Crypto.Protocols.UC.multiHComExecCutTarget`: the `Computational.Profile.execCut` target for
  `fMultiHComWord n cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.tests_multiHComExecCutTarget_iff`,
  `Cslib.Crypto.Protocols.UC.protocolCap_fMultiHComWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fMultiHComWord_of_cost`: ideal-side execution caps.
* `Cslib.Crypto.Protocols.UC.execCap_multiHComWordProtocol_of_cost`: real-side execution caps.
* `Cslib.Crypto.Protocols.UC.multiHComWord_execCut_dummy_witness_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWord_execCut_admissible_witness_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWord_emulatesOn_execCut_admissible_of_implicitBroadcast`:
  witnesses and emulation into the execution-capped target.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_multiHComWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_multiHComWord_execCut`: strict-PPT output laws of the
  untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped profiles -/

/-- Library definition (no cited definition): `multiHComSource n control` restricted to environments
whose total `WordInterface.requestCost` is at most a polynomial-time computable function of
`(1^κ, z)`, whatever replies they receive (#10521). The condition mentions neither the simulator nor
the protocol. -/
@[expose] def multiHComExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R :=
  { multiHComSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): the `Computational.Profile.execCut` target for
`(fMultiHComWord n cap).toProtocol` at control port `control` (#10521). Unlike `multiHComTarget`, it
admits a test only when both links of the untruncated ideal execution carry reply caps. -/
@[expose] def multiHComExecCutTarget (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R :=
  Computational.Profile.execCut (multiHComPartyPort n) (multiHComBackPort n) control
    (fMultiHComWord n cap).toProtocol

/-- Test admission under `multiHComExecCutTarget` is strict PPT of the environment together with
`Computational.AdversaryCap` and `Computational.ProtocolCap`. The second cap is not automatic,
because `fMultiHComWord n cap` echoes the queried slot indices. -/
theorem tests_multiHComExecCutTarget_iff (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R)
    (S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R) :
    (multiHComExecCutTarget n cap control).Tests (multiHComPartyPort n) control S C Z ↔
      Z.IsPPT (multiHComPartyPort n) control ∧
        Computational.AdversaryCap (multiHComPartyPort n) (multiHComIdealNetPort n) control S C Z ∧
        Computational.ProtocolCap (multiHComPartyPort n) (multiHComBackPort n)
          (fMultiHComWord n cap).toProtocol S C Z :=
  Computational.Profile.tests_execCut_iff _ _ _ _ S C Z

/-! ### Execution caps -/

/-- Absorbing an adversary whose request cost per activation is polynomially bounded in its request
keeps the total request cost of an environment polynomial-time bounded. -/
private theorem exists_requestCost_absorbAdversary {n : ℕ} {In Out NetQ NetR Q R : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {control : WordPort Q R} {A : Adversary n Q R NetQ NetR}
    (hA : AdversaryRequestCostBounded net control A) (C : Finset (Fin n))
    {Z : Environment n In Out Q R}
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec party control).requestCost (Z κ z) (B (κ, z))) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec party net).requestCost (absorbAdversary C A Z κ z) (B (κ, z)) := by
  obtain ⟨budget, hbudget, hsends⟩ := hA
  obtain ⟨B, hB, hZ⟩ := hcost
  obtain ⟨c, d, hle⟩ := hbudget.exists_le
  let param (κ : ℕ) : PPTParam n := ⟨κ, 0, C⟩
  let step (p : ℕ × List Bool) : ℕ :=
    c * (2 * (encPPTParam n (param p.1)).length + B p + 2) ^ d
  have hparam : ComputableInPolyTime (fun p : ℕ × List Bool => param p.1)
      (encProd encUnary encBits) (encPPTParam n) := by
    dsimp only [param]
    fun_prop
  refine ⟨fun p => B p * max 1 (step p), by realize_ppt [step], fun κ z =>
    isCostBounded_absorbAdversary_of_inv party net control A C Z κ z (B (κ, z)) (step (κ, z))
      (fun _ => True) (fun _ _ => trivial) (fun q s _ hq => ⟨?_, fun _ _ => trivial⟩) (hZ κ z)⟩
  have h := hsends (param κ) (control.query q) s
  rw [control.queryDecoder.decode_enc] at h
  refine h.mono ((hle (param κ, control.query q)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))
  enc_len

/-- The ideal functionality `fMultiHComWord n cap` satisfies `Computational.ProtocolCap` against `S`
and `Z` when the requests that reach it, those of `absorbAdversary C S Z`, have polynomially bounded
total cost. `PolynomiallyBounded cap` is not required. -/
theorem protocolCap_fMultiHComWord_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type}
    {S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R}
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) (multiHComIdealNetPort n)).requestCost
        (absorbAdversary C S Z κ z) (B (κ, z))) :
    Computational.ProtocolCap (multiHComPartyPort n) (multiHComBackPort n)
      (fMultiHComWord n cap).toProtocol S C Z :=
  ((fMultiHComWord_isPPT n hcap).toProtocol.corruptRouter
    (WordPort.computable_partyIndex (multiHComIn n))).replyCapOn_of_cost C _ hcost

/-- For an environment of polynomially bounded request cost, every strict-PPT simulator `S` that is
`AdversaryRequestCostBounded` carries the full `Computational.ExecCap` against
`fMultiHComWord n cap` (#10521). -/
theorem execCap_fMultiHComWord_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R}
    (hS : S.IsPPT (multiHComIdealNetPort n) control)
    (hcostS : AdversaryRequestCostBounded (multiHComIdealNetPort n) control S)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBackPort n) control
      (fMultiHComWord n cap).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    protocolCap_fMultiHComWord_of_cost n hcap C Z
      (exists_requestCost_absorbAdversary hcostS C hcost)⟩

private theorem execCap_fMultiHComWord_compSim_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : SteadyAdversaryAdmissible (multiHComRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBackPort n) control
      (fMultiHComWord n cap).toProtocol (compSim (multiHComSimWord n cap) A) C Z := by
  refine ⟨((isPPT_compSim_multiHComSimWord n hcap hA).liftAdversary
    (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    protocolCap_fMultiHComWord_of_cost n hcap C Z ?_⟩
  have habs : absorbAdversary C (compSim (multiHComSimWord n cap) A) Z =
      absorbAdversary C (multiHComSimWord n cap) (absorbAdversary C A Z) := by
    funext κ z
    simp only [absorbAdversary, compSim, Machine.liftRight_comp, Machine.link_comp]
  rw [habs]
  exact exists_requestCost_absorbAdversary
    (steadyAdversaryAdmissible_multiHComSimWord n hcap).requestCostBounded C
    (exists_requestCost_absorbAdversary hA.requestCostBounded C hcost)

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of `multiHComWordProtocol n cap`, with the
implicit broadcast and synchronous abort of `multiHComHybridWord`, carries the full
`Computational.ExecCap`. `PolynomiallyBounded cap` is not required. -/
theorem execCap_multiHComWordProtocol_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : A.IsPPT (multiHComRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComRealNetPort n) control A) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComCompNetPort n) control
      (multiHComWordProtocol n cap) A C Z :=
  ⟨(hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((multiHComWordProtocol_isPPT n hcap).corruptRouter
      (WordPort.computable_partyIndex (multiHComIn n))).replyCapOn_of_cost C _
      (exists_requestCost_absorbAdversary hcostA C hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Implicit-broadcast hybrid-model step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub` and `MultiHComHybridWordState.setAbortAll` over ideal pairwise
`fHCom2Word`; not ITM UC [Canetti2020]): `multiHComSimWord n cap` simulates `dummyAdversary` for
every static corruption set and carries the full `Computational.ExecCap` against
`fMultiHComWord n cap` (#10521). -/
theorem multiHComWord_execCut_dummy_witness_of_implicitBroadcast (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComRealNetPort n)
      (multiHComExecCutSource n (multiHComRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComRealNetPort n))
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) (multiHComSimWord n cap) where
  eligible := ⟨multiHComSimWord_isPPT n hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_of_cost n hcap (multiHComSimWord_isPPT n hcap)
    (steadyAdversaryAdmissible_multiHComSimWord n hcap).requestCostBounded C Z hZ.2⟩
  close C Z hZ := (multiHComDummyWitness n hcap hpoly).close C Z ⟨hZ.1, trivial⟩

/-- Implicit-broadcast hybrid-model step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub` and `MultiHComHybridWordState.setAbortAll` over ideal pairwise
`fHCom2Word`, and `SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]):
`compSim (multiHComSimWord n cap) A` simulates every `multiHComExecCutSource`-eligible adversary `A`
for every static corruption set and carries the full `Computational.ExecCap` against
`fMultiHComWord n cap` (#10521). -/
theorem multiHComWord_execCut_admissible_witness_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : (multiHComExecCutSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComSimWord n cap) A) where
  eligible := ⟨isPPT_compSim_multiHComSimWord n hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_compSim_of_cost n hcap hA.2 C Z hZ.2⟩
  close C Z hZ := (multiHComWitness n hcap hpoly control hA).close C Z ⟨hZ.1, trivial⟩

/-- Implicit-broadcast hybrid-model step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub` and `MultiHComHybridWordState.setAbortAll` over ideal pairwise
`fHCom2Word`, and `SteadyAdversaryAdmissible` #5293; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): uniform strict-PPT emulation of `fMultiHComWord n cap` by
`multiHComWordProtocol n cap` into the execution-capped target, for every constant `n ≥ 1`, every
static corruption set, and every polynomially bounded, polynomial-time computable `cap`. In contrast
to `multiHCom_emulatesOn_fMultiHComWord_admissible`, the simulator must keep the untruncated ideal
execution within `Computational.ExecCap` (#10521). -/
theorem multiHComWord_emulatesOn_execCut_admissible_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWord_execCut_admissible_witness_of_implicitBroadcast n hcap hpoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- Under `multiHComExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fMultiHComWord n cap` with
`compSim (multiHComSimWord n cap) A` (#10521, #5293). `PolynomiallyBounded cap` is not required. -/
theorem isPPT_ideal_exec_multiHComWord_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : (multiHComExecCutSource n control).Eligible control A) (C : Finset (Fin n))
    {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : (multiHComExecCutSource n control).Tests (multiHComPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (fMultiHComWord n cap).toProtocol (compSim (multiHComSimWord n cap) A) C Z κ z) :=
  have hcaps := execCap_fMultiHComWord_compSim_of_cost n hcap hA.2 C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n hcap).toProtocol (isPPT_compSim_multiHComSimWord n hcap hA.2) hZ.1 C
    hcaps.1 hcaps.2

/-- Under `multiHComExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `multiHComWordProtocol n cap` with `A` (#10521,
#5293), where the protocol has the implicit broadcast and synchronous abort of
`multiHComHybridWord`. `PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_multiHComWord_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : (multiHComExecCutSource n control).Eligible control A) (C : Finset (Fin n))
    {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : (multiHComExecCutSource n control).Tests (multiHComPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (multiHComWordProtocol n cap) A C Z κ z) :=
  have hcaps := execCap_multiHComWordProtocol_of_cost n hcap hA.1 hA.2.requestCostBounded C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocol_isPPT n hcap) hA.1 hZ.1 C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
