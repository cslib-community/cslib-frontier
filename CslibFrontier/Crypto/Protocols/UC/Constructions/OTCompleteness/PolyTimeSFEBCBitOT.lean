/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations

/-!
# Polynomial-Time Secure Evaluation over Explicit Broadcast and Bit OT

Original intermediate step toward `#1212`, `#5285`, and `#10521`, not a point-to-point-channel or
OT-only realization and not unrestricted `Computational.Realizes` or
`Computational.BoundedEmulation`. For fixed `n`, this module lifts the threshold-free uniform
circuit-family protocol `maliciousGMWCircuitFamilyProtocolOfBCBitOT` directly to arbitrary
deterministic polynomial-time multiparty functions `fsfePolyTime n wIn wOut F`.

The function `F : ℕ × List Bool → List Bool` (with unary-computable input and output widths
`wIn`, `wOut`, both allowed to grow with `κ`) is compiled once via
`exists_circuitFamily_eval_exec_eq_fsfePolyTime` before selecting the control port, adversary,
corruption set, environment, or auxiliary-input sampler. No `fAuthGMWWord`, no shared broadcast
transcript (`AuthGMWWordState.HybridState.pub` or `MultiHComHybridWordState.pub`), and no
`fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains. The only
remaining ideal subroutines are two separate local instances of explicit broadcast `fMultiBCWord`
and local bidirectional 1-out-of-2 bit OT `fot Bool`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_eq_of_le_one`: exact `ProbComp.eval`
  equality against `fsfePolyTime n wIn wOut F` for every `n ≤ 1` (including `n = 0` and `n = 1`,
  where `pairCount n = 0`), arbitrary circuit family `C` computing the padded output bits of `F`,
  arbitrary (possibly unbounded) adversary `A` and environment `Z`, corruption set `Cset`, `κ`, and
  auxiliary input `z`.
* `advantage_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_compSim_le_of_exact`: call-independent
  bound `authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ` for every `n : ℕ` when `Cset`
  is downward closed.
* `advantage_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_compSim_le_of_empty_or_univ`:
  call-independent committed-AND soundness bound
  `pairCount n * (mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n wIn wOut C)) κ * 2⁻¹ ^ κ)` for
  every `n : ℕ` when `Cset = ∅ ∨ Cset = Finset.univ`.
* `exists_maliciousGMWOfBCBitOT_emulatesOn_fsfePolyTime_of_syncBarrier`: for fixed `n ≥ 1`
  (`[NeZero n]`), compiles any deterministic polynomial-time `F` with unary-computable `wIn`,
  `wOut` to a uniform circuit family `C` computing the padded output bits of `F` such that
  `maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C` and
  `maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C` are uniform strict PPT, the error
  `authGMWOfBCBitOTErr` at `gmwCircuitFamilyCap` and `maliciousGMWCircuitFamilyComposeCalls` is
  negligible at every polynomially bounded call schedule, `dummyAdversary` admits a direct
  `Computational.Witness` into `Computational.Profile.execCut` of `fsfePolyTime n wIn wOut F`
  (reusing `witness_fsfeCircuitFamily_fsfePolyTime`), the protocol emulates
  `fsfePolyTime n wIn wOut F` over every control port in both the uncapped
  `maliciousGMWCircuitFamilyOfBCBitOTSource` and the execution-capped
  `maliciousGMWCircuitFamilyOfBCBitOTExecCutSource`, every eligible adversary satisfies the
  external-call-indexed `Computational.ConcreteWitness` bound into both the uncapped
  `maliciousGMWCircuitFamilyCallTarget` and the `Computational.Profile.execCut` call-indexed target
  of `fsfePolyTime n wIn wOut F`, and both untruncated executions have uniform strict-PPT output
  laws for every strict-PPT `AdversaryRequestCostBounded` adversary, every static corruption set,
  and every strict-PPT `HasPolyRequestCost` environment (dropping `SteadyAdversaryAdmissible` and
  any call bound).

## Inline boundary witnesses

Private examples at the end of the module verify:

* `n = 0` exactness via `eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_eq_of_le_one`;
* `n = 1` exactness and vanishing of the empty-or-univ bound (`pairCount 1 = 0`);
* closed non-vacuity of `exists_maliciousGMWOfBCBitOT_emulatesOn_fsfePolyTime_of_syncBarrier` at
  `n = 2` on the identity function, exercising both the non-downward-closed corruption set `{1}`
  and the empty-or-univ bound at `∅`; and
* an echo-doubling separation on `dynEchoBitsPort` separating
  `maliciousGMWCircuitFamilyOfBCBitOTSource` (which admits `(dynDoublingAdv, dynFeedbackEnv)` at
  `Cset = ∅`) from `maliciousGMWCircuitFamilyOfBCBitOTExecCutSource` and
  `Computational.Profile.execCut` of `fsfePolyTime` (which reject both the real adversary and
  `compSim D dynDoublingAdv`).

## Model boundary

Every conclusion holds in this library's constant-party, single-session, static-corruption,
pull-based, monolithic-state, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor a
point-to-point-channel or OT-only realization, nor equivalence with interactive Turing machine UC
[Canetti2020] is claimed. The `_of_syncBarrier` suffix marks the retained synchronous barriers;
synchronous barriers, local broadcast, and unrestricted emulation are not resolved here.

* **Deterministic functions and fixed `n` (`#1212`, `#5285`).** `F` is deterministic, and `n` is a
  fixed constant rather than a function of `κ`. Uniform strict-PPT certificates, profiles, and
  emulation require `[NeZero n]` (at `n = 0`, no total `WordPort` exists on the empty party port).
  The pointwise bounds and `n ≤ 1` exactness hold for every `n : ℕ` (including `n = 0`).
* **Synchronous barriers (`#1212`).** Neither shared broadcast transcript remains, and no
  commitment or multiplication-OT hybrid remains, but monolithic synchronous
  `AuthGMWNetQ.finalizeWire` (direct `i ∈ Cset` branching and implicit input-owner relay),
  `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort`, and slot-`1` `Finset.Nonempty`-gated
  synchronous `MultiHComNetQ.abort` remain. None of these barriers is derived from `fMultiBCWord`.
* **Local ideal hybrids and inline channels (`#1212`).** Two separate local (non-global,
  simulator-emulated, not joint-state-merged) instances of `fMultiBCWord` remain (outer slot `0` and
  slot `1`'s inner slot `0`, each with 1-bit payload cap `multiBCBitMsgCap` and
  `multiHComBCMsgCap`), together with local bidirectional `fot Bool` in nested dynamic-SID sessions
  beneath each unordered pair `(pair0 e, pair1 e)` (both directions, with no OT reversal).
  Authenticated point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` are modeled inline, and challenge deliveries of `comAndHybridWord` and
  `hComMulHybridWord` accept adversary-supplied bit lists. Broadcast is not realized here from
  point-to-point channels.
* **Threshold-free corruptions, adversaries, and environments (`#5293`, `#10521`).** No corruption
  threshold is imposed on `Cset`. All four source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible`; `dummyAdversary` is eligible and receives a direct witness without
  that premise. When `Cset` is not downward closed, the uncapped asymptotic source profile requires
  a `z`-uniform polynomial external-call bound (`ProbOracleComp.IsQueryBounded`, private coins
  uncharged) on `absorbAdversary Cset A Z`, and both call-indexed source profiles bound those calls
  by `q` over the sampler's support. The execution-capped asymptotic source profile instead requires
  `HasPolyRequestCost` (bounding total request cost over all reply sequences) with no separate
  call-bound clause; at non-downward-closed corruption sets, the uncapped and execution-capped
  source profiles are incomparable (as illustrated by the inline echo-doubling witness). The closed
  untruncated real and ideal strict-PPT output laws drop `SteadyAdversaryAdmissible` and any call
  bound, requiring only `Adversary.IsPPT`, `AdversaryRequestCostBounded`, `Environment.IsPPT`, and
  `HasPolyRequestCost`. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice.

## Why execution equality suffices

`fsfeCircuitFamily` and `fsfePolyTime` may differ on unreachable states that record wrong-length
inputs. For pointwise bounds and exactness, we rewrite via
`eval_exec_fsfeCircuitFamily_eq_fsfePolyTime`. For uncapped asymptotic emulation, we use
`Computational.emulatesOn_congr_exec`; for uncapped concrete witnesses,
`Computational.ConcreteWitness.of_eval_eq`; and for execution-capped targets (both asymptotic and
call-indexed), we compose with `witness_fsfeCircuitFamily_fsfePolyTime` from `PolyTimeSFE`, which
transfers reachable reply caps without equating states, changing the simulator, or imposing a
global length bound on the output width.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: context for the UC
  execution model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5: background on secure evaluation of polynomial-time functions by circuits.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  the ideal functionality with abort adapted by `fsfePolyTime`.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-! ### Pointwise bounds and `n ≤ 1` exactness -/

/-- Intermediate synchronous-barrier step toward `#1212` (two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool`; static corruption, pull-based word-port model, not ITM
UC [Canetti2020]): for `n ≤ 1` (`n = 0` or `n = 1`, where `pairCount n = 0`) and any circuit family
`C` computing the padded output bits of `F`, simulation of any (possibly unbounded) adversary `A` by
`compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A` against
`fsfePolyTime n wIn wOut F` is exact (`ProbComp.eval` equality) with no computability premise. -/
theorem eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_eq_of_le_one {n : ℕ}
    (hn : n ≤ 1) (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) Cset Z κ z).eval :=
  (eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one hn wIn wOut C A Cset Z κ z).trans
    (eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) _ Cset Z z)

/-- Intermediate synchronous-barrier step toward `#1212` (same model boundary as
`eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_eq_of_le_one`; not ITM UC
[Canetti2020]): for every `n : ℕ` (including `n = 0`), any circuit family `C` computing the padded
output bits of `F`, any downward-closed static corruption set `Cset`, and any (possibly unbounded)
adversary `A` and environment `Z`, the advantage against `fsfePolyTime n wIn wOut F` is at most
`authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ`, with no call bound. -/
theorem advantage_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_compSim_le_of_exact {n : ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (fsfePolyTime n wIn wOut F).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ := by
  rw [advantage, ← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) _ Cset Z z, ← advantage]
  exact advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le_of_exact
    n wIn wOut C A hdown Z κ z

/-- Intermediate synchronous-barrier step toward `#1212` (same model boundary as
`eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_eq_of_le_one`; not ITM UC
[Canetti2020]): for every `n : ℕ` (including `n = 0`), any circuit family `C` computing the padded
output bits of `F`, any static corruption set satisfying `Cset = ∅ ∨ Cset = Finset.univ`, and any
(possibly unbounded) adversary `A` and environment `Z`, only the `pairCount n` committed-AND
soundness terms remain, with no call bound. Exact simulation is not claimed for `n ≥ 2`. -/
theorem advantage_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_compSim_le_of_empty_or_univ
    {n : ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hcor : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (fsfePolyTime n wIn wOut F).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) Cset Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n wIn wOut C)) κ : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ κ) := by
  rw [advantage, ← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) _ Cset Z z, ← advantage]
  exact advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le_of_empty_or_univ
    n wIn wOut C A hcor Z κ z

/-! ### Uniform emulation for deterministic polynomial-time functions -/

/-- **Explicit broadcast and bit-OT `n`-party step toward `#1212`, `#5285`, and `#10521`** under the
module's model boundary (synchronous `AuthGMWNetQ.finalizeWire`, `Finset.Nonempty`-gated
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` barriers retained; two separate local ideal
`fMultiBCWord` instances and local bidirectional `fot Bool` with inline authenticated channels, and
no `fAuthGMWWord`, shared broadcast transcript, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`,
`fHCom2Word`, or `fMulOTWord`; fixed `n ≥ 1`, threshold-free static corruption,
`SteadyAdversaryAdmissible` adversaries `#5293` for the emulation and concrete-witness profiles,
external-call bounds when `Cset` is not downward closed in the uncapped and call-indexed profiles,
and `HasPolyRequestCost` `#10521` with no separate call-bound clause for
`Computational.Profile.execCut`; neither `Computational.Realizes`, `Computational.BoundedEmulation`,
a point-to-point-channel or OT-only realization, nor ITM UC [Canetti2020]; synchronous barriers,
local broadcast, and unrestricted emulation are not resolved here).

For every fixed `n ≥ 1` and deterministic polynomial-time `F` with unary-computable widths `wIn`,
`wOut`, there is a uniform polynomial-time Boolean circuit family `C` such that
`maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C` and
`maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C`:

1. compute the padded output bits of `F` with uniform polynomial-time circuit codes;
2. are uniform strict PPT;
3. have negligible error `authGMWOfBCBitOTErr` at `gmwCircuitFamilyCap` and
   `maliciousGMWCircuitFamilyComposeCalls` for every polynomially bounded call schedule;
4. admit a direct `dummyAdversary` `Computational.Witness` into `Computational.Profile.execCut` of
   `fsfePolyTime n wIn wOut F`;
5. emulate `fsfePolyTime n wIn wOut F` over every control port in both
   `maliciousGMWCircuitFamilyOfBCBitOTSource` and `maliciousGMWCircuitFamilyOfBCBitOTExecCutSource`;
6. meet, for every eligible adversary `A`, the external-call-indexed
   `Computational.ConcreteWitness` bound of item 3 with simulator `compSim D A` into both the
   uncapped `maliciousGMWCircuitFamilyCallTarget` and the `Computational.Profile.execCut`
   call-indexed target of `fsfePolyTime n wIn wOut F`; and
7. have uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary, every static corruption set, and every strict-PPT
   `HasPolyRequestCost` environment (neither `SteadyAdversaryAdmissible` nor a call bound is
   required). -/
theorem exists_maliciousGMWOfBCBitOT_emulatesOn_fsfePolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n
      let err := fun κ q => authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q)
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfBCBitOTRealNetPort n)) ∧
      D.IsPPT (sfeFamilyIdealNetPort n) net ∧
      (∀ q, PolynomiallyBounded q → Negligible fun κ => err κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        let src₀ := maliciousGMWCircuitFamilyOfBCBitOTSource n ctl
        let src := maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          src₀ (maliciousGMWCircuitFamilyTarget n Q R) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src₀.Eligible ctl A →
          Computational.ConcreteWitness
            (maliciousGMWCircuitFamilyOfBCBitOTCallSource n ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl) π ideal A (compSim D A)
            (fun _ q => q) err) ∧
        (∀ A, src.Eligible ctl A →
          Computational.ConcreteWitness
            (maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource n ctl)
            { adversary := tgt.Eligible ctl
              tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort n) ctl S Cset Z }
            π ideal A (compSim D A) (fun _ q => q) err) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hd := maliciousGMWCircuitFamilyOfBCBitOT_execCut_dummy_witness_of_syncBarrier n C hwIn hcode
  have hcap := polynomiallyBounded_gmwCircuitFamilyCap n hwIn hcode
  refine ⟨C, hcode, hC, maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT n C hwIn hcode,
    maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hcode,
    fun _ hq => negligible_authGMWOfBCBitOTErr n hcap
      (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls n C hcap hq),
    hd.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hd.eligible.1), fun ctl => ?_⟩
  have huncap :=
    maliciousGMWCircuitFamilyOfBCBitOT_emulatesOn_admissible_of_syncBarrier n C hwIn hcode ctl
  have hcut :=
    maliciousGMWCircuitFamilyOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier
      n C hwIn hcode ctl
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp huncap,
    hcut.trans (fun _ hS => ⟨_, witness_fsfeCircuitFamily_fsfePolyTime hC hS.1⟩),
    fun _ hA => ?_, fun _ hA => ?_, fun _ hA hAcost Cset Z hZ hZcost =>
      ⟨isPPT_real_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost n C hwIn hcode
          hA hAcost Cset hZ hZcost,
        (isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost n C hwIn hcode
          hA hAcost Cset hZ hZcost).congr (hexec _ Cset Z)⟩⟩
  · have w := maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier
      n C hwIn hcode ctl hA
    simpa only [add_zero] using w.trans
      (Computational.ConcreteWitness.of_eval_eq (Φ := fun _ q => q) w.eligible
        (fun _ _ _ _ _ h => h) (hexec _))
  · have w := maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteWitness_of_syncBarrier
      n C hwIn hcode ctl hA
    have wt := witness_fsfeCircuitFamily_fsfePolyTime hC w.eligible.1
    simpa only [add_zero] using w.trans
      (Computational.ConcreteWitness.of_eval_eq (Φ := fun _ q => q) wt.eligible
        (fun _ _ Cset Z _ h => wt.carry Cset Z h) (hexec _))

/-! ### Inline boundary and echo-doubling separation witnesses -/

-- Exactness at `n = 0` (no `[NeZero 0]` required).
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ 0) (Unit ⊕ AuthGMWOfBCBitOTRealR 0) AdvQ AdvR)
    (Cset : Finset (Fin 0))
    (Z : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (0 * 1) (0 * 1),
      (exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT 0 (fun _ => 1) (fun _ => 1) C)
          A Cset Z κ z).eval =
        (exec (fsfePolyTime 0 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
          (compSim (maliciousGMWCircuitFamilySimOfBCBitOT 0 (fun _ => 1) (fun _ => 1) C) A)
          Cset Z κ z).eval := by
  obtain ⟨C, -, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 0
    (wIn := fun _ => 1) (wOut := fun _ => 1) (F := Prod.snd)
    (.const 1) (.const 1) (ComputableInPolyTime.snd encUnary encBits)
  exact ⟨C, eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_eq_of_le_one
    (Nat.zero_le 1) C hC A Cset Z κ z⟩

-- Exactness and vanishing `empty_or_univ` bound at `n = 1` (`pairCount 1 = 0`).
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ 1) (Unit ⊕ AuthGMWOfBCBitOTRealR 1) AdvQ AdvR)
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (1 * 1) (1 * 1),
      (exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT 1 (fun _ => 1) (fun _ => 1) C)
          A Finset.univ Z κ z).eval =
        (exec (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
          (compSim (maliciousGMWCircuitFamilySimOfBCBitOT 1 (fun _ => 1) (fun _ => 1) C) A)
          Finset.univ Z κ z).eval ∧
      advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT 1 (fun _ => 1) (fun _ => 1) C)
          (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol A
          (compSim (maliciousGMWCircuitFamilySimOfBCBitOT 1 (fun _ => 1) (fun _ => 1) C) A)
          Finset.univ Z κ z ≤ 0 := by
  obtain ⟨C, -, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 1
    (wIn := fun _ => 1) (wOut := fun _ => 1) (F := Prod.snd)
    (.const 1) (.const 1) (ComputableInPolyTime.snd encUnary encBits)
  have hle := advantage_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_compSim_le_of_empty_or_univ
    C hC A (.inr rfl) Z κ z
  have hpc : pairCount 1 = 0 := by decide
  rw [hpc, Nat.cast_zero, zero_mul] at hle
  exact ⟨C, eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_eq_of_le_one
    le_rfl C hC A Finset.univ Z κ z, hle⟩

-- Non-vacuity at `n = 2`: non-downward-closed `{1}` and `empty_or_univ` bound at `∅`.
private example :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * 1) (2 * 1),
      let π := maliciousGMWCircuitFamilyProtocolOfBCBitOT 2 (fun _ => 1) (fun _ => 1) C
      let D := maliciousGMWCircuitFamilySimOfBCBitOT 2 (fun _ => 1) (fun _ => 1) C
      let ideal := (fsfePolyTime 2 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
      let net := maliciousGMWCircuitFamilyOfBCBitOTRealNetPort 2
      (¬ ∀ i j : Fin 2, i < j → j ∈ ({1} : Finset (Fin 2)) → i ∈ ({1} : Finset (Fin 2))) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) net
        (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource 2 net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal ∧
      ∀ Z κ z, advantage π ideal (dummyAdversary 2 _ _) D ∅ Z κ z ≤
        (pairCount 2 : ℝ≥0) *
          ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap 2 (fun _ => 1) (fun _ => 1) C)) κ : ℝ≥0)
            * (2 : ℝ≥0)⁻¹ ^ κ) := by
  obtain ⟨C, -, hC, -, -, -, -, hctl⟩ :=
    exists_maliciousGMWOfBCBitOT_emulatesOn_fsfePolyTime_of_syncBarrier 2
      (wIn := fun _ => 1) (wOut := fun _ => 1) (F := Prod.snd)
      (.const 1) (.const 1) (ComputableInPolyTime.snd encUnary encBits)
  refine ⟨C, by decide, (hctl _).2.1, fun Z κ z => ?_⟩
  have hle := advantage_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_compSim_le_of_empty_or_univ
    C hC (dummyAdversary 2 _ _) (.inl rfl) Z κ z
  rwa [advantage, exec_compSim, absorbAdversary_dummy, ← advantage] at hle

-- Echo-doubling separation at `n = 2`, `Cset = ∅`: the uncapped source admits `(A, Z)`, while
-- both `maliciousGMWCircuitFamilyOfBCBitOTExecCutSource` and `Profile.execCut` of `fsfePolyTime`
-- reject them (including against `compSim D A`).
private example :
    let ideal := (fsfePolyTime 2 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
    let A := dynDoublingAdv 2
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR 2))
    let Z := dynFeedbackEnv 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * 1) (2 * 1),
      let D := maliciousGMWCircuitFamilySimOfBCBitOT 2 (fun _ => 1) (fun _ => 1) C
      (maliciousGMWCircuitFamilyOfBCBitOTSource 2 dynEchoBitsPort).Eligible dynEchoBitsPort A ∧
      (maliciousGMWCircuitFamilyOfBCBitOTSource 2 dynEchoBitsPort).Tests
        (sfeFamilyPartyPort 2) dynEchoBitsPort A ∅ Z ∧
      (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource 2 dynEchoBitsPort).Eligible
        dynEchoBitsPort A ∧
      ¬ (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource 2 dynEchoBitsPort).Tests
        (sfeFamilyPartyPort 2) dynEchoBitsPort A ∅ Z ∧
      ¬ (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) dynEchoBitsPort
        ideal).Tests (sfeFamilyPartyPort 2) dynEchoBitsPort (compSim D A) ∅ Z := by
  obtain ⟨C, -, -, -, -, -, -, -⟩ :=
    exists_maliciousGMWOfBCBitOT_emulatesOn_fsfePolyTime_of_syncBarrier 2
      (wIn := fun _ => 1) (wOut := fun _ => 1) (F := Prod.snd)
      (.const 1) (.const 1) (ComputableInPolyTime.snd encUnary encBits)
  have hA := dynDoublingAdv_isPPT 2 (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort 2)
  have hst := dynDoublingAdv_steady 2 (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort 2)
  have hZ := dynFeedbackEnv_isPPT (sfeFamilyPartyPort 2)
  exact ⟨C, ⟨hA, hst⟩, ⟨hZ, .inl fun _ _ _ h => nomatch h⟩, ⟨hA, hst⟩,
    fun ⟨_, B, _, hB⟩ => by
      have h1 := hB 1 []
      rw [dynFeedbackEnv, OracleComp.iterate_succ_bind, bind_assoc] at h1
      have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2
        (List.replicate (B (1, []) + 1) false)
      rw [show ((pure (List.replicate (B (1, []) + 1) false) :
            ProbOracleComp (execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
              (List Bool) (List Bool)) _).bind fun x =>
            OracleComp.iterate 1 (fun w => ProbOracleComp.query (Sum.inr w)) x >>= fun _ =>
              pure true) =
          OracleComp.iterate 1 (fun w => ProbOracleComp.query (Sum.inr w))
            (List.replicate (B (1, []) + 1) false) >>= fun _ => pure true from rfl,
        OracleComp.iterate_succ_bind, bind_assoc] at h2
      have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h2).1
      simp only [WordInterface.requestCost, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.elim_inr, dynEchoBitsPort, WordPort.ofDecoder,
        encBits_apply, List.length_replicate] at hle
      omega,
    fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv (sfeFamilyPartyPort 2) _
      (T := compSim (maliciousGMWCircuitFamilySimOfBCBitOT 2 (fun _ => 1) (fun _ => 1) C)
        (dynDoublingAdv 2 _ _)) ∅ (fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩) hc⟩

end Cslib.Crypto.Protocols.UC

end
