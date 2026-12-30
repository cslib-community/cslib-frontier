/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.OTPChannel
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.TypedPush
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Push-semantics (`UC.TypedPush`) realization of the composed DHKE + OTP secure channel

Proves concrete and asymptotic DDH security, fuel and reachable-run sampling budgets, honest-run
completeness, and an equal-fuel timeout separation for `dhOtpProtocol` vs. `fsmt` in
`TypedPush.ucTypedPushSystem`. Original formalization for fixed two-party static corruption and
embedded pull wrappers (`ucAdvComp`, `ucEnvComp`), not arbitrary native push components; no
equivalence with Canetti's ITM UC model [Canetti2020] is claimed.

* **Schedule and error:** Deterministic `desc : ℕ → F.Desc` (`gen := fun κ => pure (desc κ)`;
  constant `desc` fails DDH; polytime for PPT). All-honest error is `Adv^DDH + 5 / 2 ^ κ`
  (`4 / 2 ^ κ` DHKE + `1 / 2 ^ κ` `sampleGroupKey`); corrupted (`C.Nonempty`) error is `0`.
* **Fuel and sampling:** `dhOtpSim F desc` makes `≤ 12` external queries per activation (`≤ 4`
  from `padSimCleanWith` times `≤ 3` from `hetMultiHybridSim`, no `orderBits`), giving ideal fuel
  `ucPullBridgeFuel bZ (12 * tA)`. Only the ideal sampling budget needs uniform `orderBits`.
* **Asymptotic scope:** Uniform strict-PPT auxiliary samplers (not non-uniform advice);
  unconditional for `dummyAdversary`, and `SteadyAdversaryAdmissible` + `AdversaryCap` at `C = ∅`
  for general adversaries.
* **Completeness and sharpness:** `dhOtpHonestDeliverEnv` delivers any valid encoded group element
  at `fuel ≥ ucPullBridgeFuel 7 1 = 29`; `advantage_dhOtp_typedPush_outerFuel_eq_one` gives
  advantage `1` at `3 ≤ fuel ≤ 4` on `repeatAdvEnv (.inr (.outer ())) 1`.

## Main definitions and results

* `keGroupAdapter_step`, `closeTo_eval_exec_padSimCleanWith`, `dhOtpHonestDeliverEnv`,
  `dhOtpProtocol_honestDeliver_runFrom`; `isExtQueryBounded_dhOtpSim`,
  `isQueryBounded_run_dhOtpProtocol_typedPush`, `isQueryBounded_run_fsmt_dhOtpSim_typedPush`.
* `dhOtp_typedPush_none_eq_zero`, `closeTo_run_dhOtp_typedPush`,
  `eval_run_dhOtp_typedPush_eq_of_nonempty`.
* `dhOtp_typedPush_dummy_close_of_ddh`, `dhOtp_typedPush_close_of_ddh`,
  `eval_run_dhOtp_typedPush_honestDeliver_eq_pure_some_true`,
  `advantage_dhOtp_typedPush_outerFuel_eq_one`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023], §10.5.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §§3.1.2, 4 (context only).
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002 (context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open TypedPush (ucTypedPushSystem ucPullBridgeFuel)
open scoped ENNReal NNReal

/-! ### 1. Pull-model security reduction -/

section PullSecurity

/-- Exact single-step simulation between `compose (keGroupAdapter F) (fkeGroup ...)` and
`execMachine (fke P.keyGen P.keyDom) (keGroupAdapterSim F desc)` preserving `ke.secParam = κ`. -/
theorem keGroupAdapter_step (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (C : Finset (Fin 2)) (κ : ℕ) q (ke : KeState) (hκ : ke.secParam = κ) :
    ∃ r ke',
      ((corruptRouter C (compose (keGroupAdapter F)
        (fkeGroup F (fun n => pure (desc n))).toProtocol κ C)).handle q).run
          ((), ⟨desc κ, ke⟩) = pure (r, ((), ⟨desc κ, ke'⟩)) ∧
      ((execMachine (fke (PadScheme.group F desc).keyGen (PadScheme.group F desc).keyDom).toProtocol
        (keGroupAdapterSim F desc) κ C).handle q).run ((), ke) = pure (r, ((), ke')) ∧
      ke'.secParam = κ := by
  let P := PadScheme.group F desc
  have hin i : (KeState.input i ke).2.secParam = κ := by
    simp only [KeState.input, KeState.setReq, apply_ite KeState.secParam, ite_self, hκ]
  let rG rq := routedPure C KeGroupState.input (KeGroupState.backdoor F) rq ⟨desc κ, ke⟩
  let rK rq := routedPure C (fun i (_ : Unit) => KeState.input i) (KeState.backdoor P.keyDom) rq ke
  have hM1 rq r' ke' (hy : rG rq = (r', ⟨desc κ, ke'⟩)) :
      ((corruptRouter C (compose (keGroupAdapter F)
        (fkeGroup F (fun n => pure (desc n))).toProtocol κ C)).handle (.inr (.inr (.inr rq)))).run
          ((), ⟨desc κ, ke⟩) = pure (.inr (.inr r'), ((), ⟨desc κ, ke'⟩)) := by
    refine (congrArg (StateT.run · _) (corruptRouter_handle_inr_inr C _ _)).trans
      ((StateT.run_map _ _ _).trans ?_)
    dsimp only [compose, Machine.comp, hybridWrap, StateT.run, StateT.lift, queryAdv]
    uc_norm [((fkeGroup F fun n => pure (desc n)).corruptRouter_handle_inr_run_pure κ C
      (fun _ _ _ => rfl) (fun _ _ => rfl) rq ⟨desc κ, ke⟩).trans (congrArg pure hy)]
  have hM2 {q'} rq (g : _ → RoutedNetR (List Bool) (Unit ⊕ KeGroupNetR F)) (hsim :
      ((keGroupAdapterSim F desc κ C).handle q').run () = (fun r => (g r, ())) <$> queryNet rq) :
      ((execMachine (fke P.keyGen P.keyDom).toProtocol (keGroupAdapterSim F desc) κ C).handle
        (.inr q')).run ((), ke) = pure (g (rK rq).1, ((), (rK rq).2)) :=
    (execMachine_handle_inr (fke P.keyGen P.keyDom).toProtocol
      (keGroupAdapterSim F desc) κ C q' ((), ke)).trans (by
      rw [hsim]
      uc_norm [queryNet, (fke P.keyGen P.keyDom).corruptRouter_handle_inr_run_pure κ C
        (fun _ _ _ => rfl) (fun _ _ => rfl) rq ke])
  rcases q with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩ | ⟨i, _ | _⟩ | b
  · by_cases hi : i ∈ C
    · exact ⟨none, ke, congrArg (StateT.run · _) (corruptRouter_handle_inl_of_mem C _ hi ()),
        congrArg (StateT.run · _) (execMachine_handle_inl_of_mem _ _ κ C hi ()), hκ⟩
    · refine ⟨_, _, (congrArg (StateT.run · _) (corruptRouter_handle_inl_of_notMem C _ hi ())).trans
        ?_, execMachine_handle_inl_of_notMem _ _ κ C hi () _, hin i⟩
      uc_norm [compose, Machine.comp, hybridWrap, keGroupAdapter, StateT.run, hi, ↓reduceIte,
        corruptRouter_handle_inl_of_notMem C _ hi, IdealFunctionality.toProtocol, fkeGroup,
        KeGroupState.input]
      cases (KeState.input i ke).1 <;> rfl
  · by_cases hi : i ∈ C
    · exact ⟨.inl none, ke, (congrArg (StateT.run · _) (corruptRouter_handle_inr_inl_of_mem C _ hi
        ())).trans ((StateT.run_map _ _ _).trans (by uc_norm [compose, Machine.comp, hybridWrap,
          keGroupAdapter, StateT.run, hi])), rfl, hκ⟩
    · exact ⟨.inl none, ke, congrArg (StateT.run · _)
        (corruptRouter_handle_inr_inl_of_notMem C _ hi ()), rfl, hκ⟩
  · exact ⟨.inr (.inl ()), ke, rfl, rfl, hκ⟩
  · exact ⟨.inr (.inr (.inl (if i ∈ C then some (.inl (desc κ)) else none))), ke,
      hM1 _ _ _ (by by_cases h : i ∈ C <;> simp [rG, routedPure_inl, h, KeGroupState.input]),
      rfl, hκ⟩
  · exact ⟨.inr (.inr (.inl (if i ∈ C then Sum.inr <$> (KeState.input i ke).1 else none))),
      if i ∈ C then (KeState.input i ke).2 else ke,
      hM1 _ _ _ (by by_cases h : i ∈ C <;> simp [rG, routedPure_inl, h, KeGroupState.input]),
      (hM2 (.inl (i, ())) _ rfl).trans (by
        by_cases hi : i ∈ C <;> simp only [rK, routedPure_inl, hi, ↓reduceIte] <;> rfl),
      by split_ifs <;> first | exact hin i | exact hκ⟩
  · have hb : KeState.backdoor (fun _ k => F.isElem (desc κ, k)) b ke =
        KeState.backdoor P.keyDom b ke ∧ (KeState.backdoor P.keyDom b ke).2.secParam = κ := by
      cases b <;> dsimp only [KeState.backdoor, KeState.setOut, P, PadScheme.group] <;>
        (try split_ifs) <;> simp_all
    rcases hr : KeState.backdoor P.keyDom b ke with ⟨⟨r0, r1⟩, ke'⟩
    exact ⟨.inr (.inr (.inr ⟨desc κ, r0, r1⟩)), ke',
      hM1 (.inr b) _ _ (by simp [rG, routedPure_inr, KeGroupState.backdoor, hb.1, hr]),
      (hM2 (.inr b) _ rfl).trans (by
        dsimp only [rK]
        rw [routedPure_inr, hr]),
      by simpa only [hr] using hb.2⟩

private theorem dhOtp_sub0_ideal_eq (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (C : Finset (Fin 2)) (Z₀ : Environment 2 Unit (List Bool) (RoutedNetQ 2 Unit (Unit ⊕ DhRealQ))
      (RoutedNetR (List Bool) (Unit ⊕ DhRealR F))) (κ : ℕ) (z : List Bool) :
    (exec (padSubProtocols (PadScheme.group F desc) 0) (dhOtpSubSim F desc 0) C Z₀ κ z).eval =
      (exec (fkeGroup F (fun n => pure (desc n))).toProtocol (dhSim F) C
        (absorbHybrid C (keGroupAdapter F) Z₀) κ z).eval := by
  let P := PadScheme.group F desc
  let Z₁ := absorbAdversary C (hybridSim (dhSim F)) Z₀
  have had : (exec (compose (keGroupAdapter F) (fkeGroup F (fun n => pure (desc n))).toProtocol)
      (dummyAdversary 2 _ _) C Z₁ κ z).eval =
      (exec (fke P.keyGen P.keyDom).toProtocol (keGroupAdapterSim F desc) C Z₁ κ z).eval := by
    rw [exec_dummyAdversary]
    refine Machine.eval_run_eq_of_kernel _ _ (fun x : Unit × KeState => x.2.secParam = κ)
      (fun x => PMF.pure ((), { desc := desc κ, ke := x.2 })) ?_ ?_ ?_ ?_ (Z₁ κ z)
    · rintro q ⟨⟨⟩, ke⟩ hκ
      obtain ⟨_, _, h1, h2, -⟩ := keGroupAdapter_step F desc C κ q ke hκ
      have h1' := (congrArg Machine.closeEval h1).trans (Machine.closeEval_pure _)
      have h2' := (congrArg Machine.closeEval h2).trans (Machine.closeEval_pure _)
      exact (PMF.pure_bind _ _).trans (h1'.trans (Eq.symm ((congrArg (·.bind
        fun ⟨r, _, ke''⟩ => PMF.map (fun s₁ => (r, s₁))
          (PMF.pure ((), ({ desc := desc κ, ke := ke'' } : KeGroupState F)))) h2').trans (by
            refine (PMF.pure_bind _ _).trans ?_
            exact PMF.pure_map _ _))))
    · rintro q ⟨⟨⟩, ke⟩ hκ y hy
      obtain ⟨_, _, -, h2, hκ'⟩ := keGroupAdapter_step F desc C κ q ke hκ
      have h2' := (congrArg Machine.closeEval h2).trans (Machine.closeEval_pure _)
      exact (PMF.mem_support_pure_iff _ _).mp (h2' ▸ hy) ▸ hκ'
    · by_cases hC : C = ∅ <;> uc_norm [P, PadScheme.group, compose, execMachine, Machine.comp,
        corruptRouter, liftAdversary, Machine.liftRight, hybridWrap, keGroupAdapter,
        keGroupAdapterSim, IdealFunctionality.toProtocol, fkeGroup, fke, hC, ite_true, ite_false]
    · rintro ⟨⟨⟩, ke⟩ hx
      have hke : ke ∈ (if C = ∅ then (fun k => ({ secParam := κ, external := false, key := some k }
          : KeState)) <$> P.keyGen κ else pure { secParam := κ, external := true, key := none }
          ).eval.support := (mem_support_execMachine_init hx).2
      split_ifs at hke
      · obtain ⟨_, -, hs⟩ := (PMF.mem_support_map_iff _ _ _).mp (ProbComp.eval_map _ _ ▸ hke)
        exact (congrArg KeState.secParam hs).symm
      · exact congrArg KeState.secParam ((PMF.mem_support_pure_iff _ _).mp hke)
  change (exec (fke P.keyGen P.keyDom).toProtocol
    (compSim (keGroupAdapterSim F desc) (hybridSim (dhSim F))) C Z₀ κ z).eval = _
  rw [exec_compSim, ← had, ← exec_eq_exec_dummy, eval_exec_compose_hybridSim]

private theorem padIdealNet_msg_some (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (s : PadSimState) (f : SmtState)
    (c : List Bool) (h : s.auth.slot.msg.isSome ∨ (padDraws C (s, f) = true ∧ P.ctDom κ c = true)) :
    (match padIdealNet P κ C c j a (s, f) with | (_, (s', _)) => s'.auth.slot.msg ≠ none) := by
  set st := (SmtState.backdoor .status f).1
  set s₁ := s.observe C st
  set s₂ := s₁.materialise P κ C (s₁.needsCt C st)
    (padFetchP P.msgDom C (s₁.needsCt C st && decide ((1 : Fin 2) ∈ C)) f).1 c
  obtain ⟨w, hw⟩ : ∃ w, s₂.auth.slot.msg = some w := by
    rcases h with hsome | ⟨hd, hc⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨w, by simp [s₂, s₁, PadSimState.materialise, PadSimState.needsCt,
        PadSimState.observe_auth, hw]⟩
    · simp only [padDraws, PadSimState.needsCt, PadSimState.observe_auth, Bool.and_eq_true,
        decide_eq_true_eq, Option.isNone_iff_eq_none] at hd
      exact ⟨c, by simp [s₂, s₁, st, PadSimState.materialise, PadSimState.needsCt,
        PadSimState.observe_auth, PadSimState.putCt, AuthSlot.submit, hd, hc]⟩
  have hkeep : (s₂.stepSubP P C j a).2.auth.slot.msg = some w := by
    fin_cases j
    · exact hw
    · rcases a with ⟨i, x⟩ | b
      · by_cases hi : i ∈ C <;> simp only [PadSimState.stepSubP, authRouted, routedPure_inl, hi,
          ↓reduceIte, hw]
        obtain ⟨-, hmsg, -⟩ := AuthState.input_facts P.ctDom i x s₂.auth
        exact hmsg w hw
      · cases b <;> simp [PadSimState.stepSubP, authRouted, routedPure_inr, AuthState.backdoor,
          AuthSlot.release_msg, hw]
  exact show (s₂.stepSubP P C j a).2.auth.slot.msg ≠ none from hkeep ▸ Option.some_ne_none w

/-- Replacing `P.ctGen κ` by any `ε`-close sampler `gen κ` inside `padSimCleanWith` shifts the
ideal-world execution distribution by at most `ε` when `C = ∅`, and by `0` when `C.Nonempty`. -/
theorem closeTo_eval_exec_padSimCleanWith (P : PadScheme) (gen : ℕ → ProbComp (List Bool))
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR)
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0} (hclose : CloseTo (P.ctGen κ).eval (gen κ).eval ε) :
    CloseTo (exec (fsmt P.msgDom).toProtocol (padSimClean P) C Z κ z).eval
      (exec (fsmt P.msgDom).toProtocol (padSimCleanWith P gen) C Z κ z).eval
      (if C = ∅ then ε else 0) := by
  rw [padSimClean, eval_exec_padSimCleanWith_eq, eval_exec_padSimCleanWith_eq]
  let err (x : PadSimState × SmtState) : ℝ≥0∞ := if C = ∅ ∧ x.1.auth.slot.msg.isNone then ε else 0
  refine CloseTo.symm (Machine.closeTo_eval_run (padIdealMachine P gen κ C)
    (padIdealMachine P P.ctGen κ C) Eq err (if C = ∅ then ε else 0) (Z κ z)
    (fun k₁ k₂ hk => ?_) ?_)
  · have hinit g : (padIdealMachine P g κ C).init.eval = PMF.pure (PadSimState.initial κ C,
        { secParam := κ }) := by uc_norm [padIdealMachine, execMachine, Machine.comp,
      liftAdversary, Machine.liftRight, IdealFunctionality.toProtocol, corruptRouter, fsmt,
      padSimWith]
    exact (congrArg (·.bind k₁) (hinit gen)).trans (PMF.pure_bind _ _) ▸
      (congrArg (·.bind k₂) (hinit P.ctGen)).trans (PMF.pure_bind _ _) ▸
      (hk (PadSimState.initial κ C, { secParam := κ }) _ rfl).mono (by
        dsimp only [err]
        split_ifs <;> simp_all)
  · rintro q ⟨s, f⟩ _ k₁ k₂ rfl hk
    have hpure {r} {f' : SmtState} (h : ∀ g, ((padIdealMachine P g κ C).handle q).run (s, f) =
        pure (r, (s, f'))) : CloseTo (Machine.closeEval (((padIdealMachine P gen κ C).handle q).run
          (s, f)) |>.bind k₁) (Machine.closeEval (((padIdealMachine P P.ctGen κ C).handle q).run
          (s, f)) |>.bind k₂) (err (s, f)) :=
      have hb g k := (congrArg (·.bind k) ((congrArg Machine.closeEval (h g)).trans
        (Machine.closeEval_pure _))).trans (PMF.pure_bind _ _)
      Eq.mpr (congrArg₂ (CloseTo · · (err (s, f'))) (hb gen k₁) (hb P.ctGen k₂)) (hk _ _ _ rfl)
    rcases q with ⟨i, x⟩ | qL | ⟨⟩ | ⟨j, a⟩
    · by_cases hi : i ∈ C
      · exact hpure fun g => padIdealMachine_handle_inl_of_mem P g κ C hi x s f
      · exact hpure fun g => padIdealMachine_handle_inl_of_notMem P g κ C hi x s f
    · exact hpure fun g => padIdealMachine_handle_inr_inl P g κ C qL s f
    · exact hpure fun g => padIdealMachine_handle_outer P g κ C s f
    · let step c := ((Sum.inr (Sum.inr ⟨j, (padIdealNet P κ C c j a (s, f)).1⟩) : PadRealR),
        (padIdealNet P κ C c j a (s, f)).2)
      have hn g (k : PadRealR × (PadSimState × SmtState) → PMF Bool) :=
        (congrArg (·.bind k) (padIdealMachine_handle_net P g κ C j a s f)).trans
          (PMF.bind_map _ _ _)
      refine Eq.mpr (congrArg₂ (CloseTo · · _) (hn gen k₁) (hn P.ctGen k₂)) ?_
      have hite c (hc : s.auth.slot.msg.isSome ∨ (padDraws C (s, f) = true ∧ P.ctDom κ c = true)) :
          err (step c).2 = 0 := ite_eq_right fun h => padIdealNet_msg_some P κ C j a s f c hc
        (Option.isNone_iff_eq_none.mp h.2)
      cases hd : padDraws C (s, f)
      · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        refine (hk (step []).1 (step []).2 _ rfl).mono ?_
        cases hm : s.auth.slot.msg with
        | none =>
          by_cases hC : C = ∅ <;> simp [err, hm, hC]
          split_ifs <;> simp
        | some _ => exact (hite [] (.inl (by simp [hm]))).trans_le zero_le
      · obtain ⟨⟨⟨h0, -⟩, hnone⟩, h1⟩ := by
          simpa only [padDraws, PadSimState.needsCt, PadSimState.observe_auth, Bool.and_eq_true,
            decide_eq_true_eq, Option.isNone_iff_eq_none] using hd
        have hC : C = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun i => by fin_cases i <;> assumption
        simp only [↓reduceIte]
        exact (hclose.symm.bind (δ := 0) fun c hc => (hk (step c).1 (step c).2 _ rfl).mono
          (hite c (.inr ⟨hd, P.ctGen_dom κ c hc⟩)).le).mono (by
            have hnone' := (congrArg (fun a => a.slot.msg) (PadSimState.observe_auth C
              (SmtState.backdoor SmtBackdoor.status f).1 s)).symm.trans hnone
            simp [err, hC, hnone'])

private theorem closeTo_padHybrid_dhOtpSim (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (C : Finset (Fin 2))
    (Z' : Environment 2 SmtInput (List Bool) DhOtpRealQ (DhOtpRealR F)) (κ : ℕ) (z : List Bool) :
    CloseTo (exec (padHybridProtocol (PadScheme.group F desc))
        (hetMultiHybridSim (dhOtpSubSim F desc)) C Z' κ z).eval
      (exec (fsmt (PadScheme.group F desc).msgDom).toProtocol (dhOtpSim F desc) C Z' κ z).eval
      (if C = ∅ then ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) else 0) := by
  have hkey : CloseTo (uniformKey F (desc κ)).eval (sampleGroupKey F desc κ).eval
      ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    simpa only [uniformKey, sampleGroupKey, bind_pure_comp, ProbComp.eval_map,
      ProbComp.eval_uniform, PMF.map_comp, Function.comp_def,
      funext (shareWord_eq_encode F (desc κ))] using (F.toPrimeOrderGroupFamily
        |>.closeTo_uniform_sampleExp κ (desc κ)).map
          fun c => F.encode (desc κ) (c • F.generator (desc κ))
  rw [eval_exec_padProtocol_eq_padSimClean, exec_compSim, dhOtpSim, exec_compSim]
  exact closeTo_eval_exec_padSimCleanWith _ (sampleGroupKey F desc) C _ κ z hkey

private theorem advantage_dhOtp_hop (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    advantage (dhOtpProtocol F desc) (fsmt (PadScheme.group F desc).msgDom).toProtocol
        A (compSim (dhOtpSim F desc) A) C Z κ aux ≤
      advantage (dhReal F (fun n => pure (desc n))) (fkeGroup F (fun n => pure (desc n))).toProtocol
        (dummyAdversary 2 DhRealQ (DhRealR F))
        (compSim (dhSim F) (dummyAdversary 2 DhRealQ (DhRealR F))) C
        (absorbHybrid C (keGroupAdapter F) (hetSessionHopEnv C
          (padProtocol (PadScheme.group F desc)) (dhOtpSubProtocols F desc)
          (padSubProtocols (PadScheme.group F desc)) (dhOtpSubSim F desc)
          (absorbAdversary C A Z) 0)) κ aux +
        (if C = ∅ then (1 / 2 ^ κ : ℝ≥0) else 0) := by
  rw [dhOtpProtocol, advantage_compSim]
  refine (advantage_triangle _ (composeHetFamily (padProtocol (PadScheme.group F desc))
      (padSubProtocols (PadScheme.group F desc))) _ _
    (hetMultiHybridSim (dhOtpSubSim F desc)) _ C (absorbAdversary C A Z) κ aux).trans
    (add_le_add ?_ ?_)
  · refine (advantage_composeHetFamily_le_sum (padProtocol (PadScheme.group F desc))
      (dhOtpSubProtocols F desc) (padSubProtocols (PadScheme.group F desc))
      (dhOtpSubSim F desc) C (absorbAdversary C A Z) κ aux).trans_eq ?_
    rw [Fin.sum_univ_two]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
    · dsimp only [advantage]
      rw [dhOtp_sub0_ideal_eq, exec_compSim, absorbAdversary_dummy]
      exact congrArg (Game.advantage · _) (congrArg ProbComp.eval
        (exec_compose_dummy (keGroupAdapter F) (dhReal F (fun n => pure (desc n))) C _ κ aux))
    · dsimp only [advantage, dhOtpSubProtocols, padSubProtocols, padSubFuncs, dhOtpSubSim]
      exact Game.advantage_self _
  · dsimp only [advantage]
    refine Game.closeTo_iff_advantage_le.mp ?_
    by_cases hC : C = ∅ <;> simpa only [hC, ↓reduceIte, ENNReal.coe_zero] using
        closeTo_padHybrid_dhOtpSim F desc C (absorbAdversary C A Z) κ aux

private theorem eval_exec_dhOtp_eq_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR) (κ : ℕ) (aux : List Bool) :
    (exec (dhOtpProtocol F desc) A C Z κ aux).eval =
      (exec (fsmt (PadScheme.group F desc).msgDom).toProtocol
        (compSim (dhOtpSim F desc) A) C Z κ aux).eval := by
  rw [← Game.advantage_eq_zero_iff]
  have hhop := advantage_dhOtp_hop F desc A C Z κ aux
  dsimp only [advantage] at hhop
  refine le_antisymm (hhop.trans_eq ?_) zero_le
  rw [eval_exec_dh_eq_of_nonempty F (fun n => pure (desc n)) _ hC, Game.advantage_self,
    ite_eq_right hC.ne_empty, add_zero]

private theorem dhOtp_close_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {desc : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => PMF.pure (desc κ)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) AdvQ AdvR}
    {Z : Environment 2 SmtInput (List Bool) AdvQ AdvR}
    (hA : A.IsPPT (dhOtpRealPort F descDecoder) control) (hZ : Z.IsPPT smtParty control)
    (C : Finset (Fin 2))
    (hcap : C = ∅ → Computational.AdversaryCap smtParty (dhOtpRealPort F descDecoder)
      control A ∅ Z) :
    Computational.Close (exec (dhOtpProtocol F desc) A C Z)
      (exec (fsmt (PadScheme.group F desc).msgDom).toProtocol
        (compSim (dhOtpSim F desc) A) C Z) := by
  by_cases hC : C = ∅
  · subst hC
    let P := PadScheme.group F desc
    let Z' := absorbAdversary ∅ A Z
    have hddh' : F.toPrimeOrderGroupFamily.DDH (fun n => (pure (desc n) : ProbComp F.Desc).eval) :=
      by simpa only [ProbComp.eval_pure] using hddh
    have hpar : Computational.Close
        (fun κ z => (SSP.parFinDep fun j => corruptRouter ∅ (dhOtpSubProtocols F desc j κ ∅)).run
          (absorbHetMultiHybrid ∅ (padProtocol P) Z' κ z))
        (fun κ z => (SSP.parFinDep fun j =>
          execMachine (padSubProtocols P j) (dhOtpSubSim F desc j) κ ∅).run
          (absorbHetMultiHybrid ∅ (padProtocol P) Z' κ z)) :=
      Computational.Close.parFinDep fun j => by
        fin_cases j
        · have hdh := (dhDummyWitness_of_ddh F descDecoder (fun n => pure (desc n)) hddh').close ∅
            (dhOtpHopEnv F desc A Z) (dhSource_tests_dummy F descDecoder ∅
              (isPPT_dhOtpHopEnv F descDecoder hdesc control hA hZ (hcap rfl)))
          refine (Computational.Close.of_eval_eq fun κ z => ?_).trans
            (hdh.trans (Computational.Close.of_eval_eq fun κ z => ?_))
          · rw [← hetSessionHopEnv_apply, ← exec_dummyAdversary]
            exact congrArg ProbComp.eval (exec_compose_dummy _ _ ∅ _ κ z)
          · rw [← hetSessionHopEnv_apply]
            exact (dhOtp_sub0_ideal_eq F desc ∅ _ κ z).symm
        · exact Computational.Close.of_eval_eq fun κ z => by
            simp only [dhOtpSubProtocols, padSubProtocols, padSubFuncs, dhOtpSubSim, P,
              execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp, Machine.link_id]
    have hpad : Computational.Close
        (exec (padHybridProtocol P) (hetMultiHybridSim (dhOtpSubSim F desc)) ∅ Z')
        (exec (fsmt P.msgDom).toProtocol (dhOtpSim F desc) ∅ Z') := fun draw _ => by
      negligible using fun κ =>
        Game.closeTo_iff_advantage_le.mp (CloseTo.bind_right (draw κ).eval fun z _ => by
          simpa only [↓reduceIte] using closeTo_padHybrid_dhOtpSim F desc ∅ Z' κ z)
    refine (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_eq_exec_dummy, dhOtpProtocol, exec_composeHetFamily_dummy]
        rfl).trans
      (hpar.trans ((Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_composeHetFamily_hetMultiHybridSim _ _ _ ∅ Z' κ z).symm).trans
        (hpad.trans (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim]))))
  · exact Computational.Close.of_eval_eq
      (eval_exec_dhOtp_eq_of_nonempty F desc A (Finset.ne_empty_iff_nonempty.mp hC) Z)

end PullSecurity

/-! ### 2. External-query and reachable-run sampling budgets -/

section Budgets

private theorem ext_of_total {ι α : Type} {spec : ι → Type} {p : ProbOracleComp spec α} {t : ℕ}
    (h : OracleComp.IsQueryBounded p t) : ProbOracleComp.IsQueryBounded p t :=
  h.of_le fun q => by cases q <;> simp

private theorem keGroupAdapterSim_isBounded (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) : (keGroupAdapterSim F desc κ C).IsBounded 1 :=
  ⟨.pure () 1, fun q ⟨⟩ => match q with
    | .inl _ | .inr (.inl ()) | .inr (.inr (.inl (_, .params))) => .pure _ 1
    | .inr (.inr (.inl (_, .key))) | .inr (.inr (.inr _)) =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩

private theorem isExtQueryBounded_padSimCleanWith (P : PadScheme) (gen : ℕ → ProbComp (List Bool))
    (κ : ℕ) (C : Finset (Fin 2)) : (padSimCleanWith P gen κ C).IsExtQueryBounded 4 := fun q s => by
  rcases q with _ | ⟨⟩ | ⟨j, a⟩
  · exact .pure _ 4
  · exact .pure _ 4
  · dsimp only [padSimCleanWith, padSimWith, StateT.run]
    let fB := if (1 : Fin 2) ∈ C then 2 else 0
    let lB := if (1 : Fin 2) ∈ C then 1 else 3
    refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).bind fun st => ?_).mono
      (show 1 + (fB + (0 + (0 + (lB + 0)))) ≤ 4 by
        dsimp only [fB, lB]
        split_ifs <;> omega)
    have hfetch : ProbOracleComp.IsQueryBounded
        (padFetch (((s.clean P κ C).observe C st).needsCt C st && decide ((1 : Fin 2) ∈ C))) fB :=
      by
      dsimp only [padFetch, fB]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, decide_true, Bool.and_true, ↓reduceIte]
        split_ifs
        · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
        · exact .pure _ 2
      · simp only [h1, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact .pure _ 0
    refine hfetch.bind fun _ => (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.sample _).bind fun y =>
        ((ext_of_total (isQueryBounded_queryNetAll _)).mono ?_).bind fun _ => .pure _ 0
    dsimp only [PadSimState.flush, lB]
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
      cases y.2.ke.out0 <;> cases y.2.due <;> cases y.2.ke.key <;> cases y.2.auth.slot.msg <;>
      simp [h0, h1]

/-- Every activation of `dhOtpSim F desc κ C` makes at most `12` external queries (`≤ 3` from
`hetMultiHybridSim` times `≤ 4` from `padSimCleanWith`), with no `orderBits` assumption. -/
theorem isExtQueryBounded_dhOtpSim (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) : (dhOtpSim F desc κ C).IsExtQueryBounded 12 := by
  have hlift : ∀ {ι : Type} {E : ι → Type} {σ γ : Type} (q₀ : ι) (f : E q₀ → γ) (s₀ : σ),
      ProbOracleComp.IsQueryBounded ((StateT.lift (f <$> ProbOracleComp.query q₀)).run s₀) 3 :=
    fun q₀ f s₀ => (ext_of_total (ProbOracleComp.isQueryBounded_run_lift_map_query q₀ f s₀)).mono
      (by omega)
  have hsub : ∀ j, (dhOtpSubSim F desc j κ C).IsExtQueryBounded 3 := fun j => by
    fin_cases j
    · refine Machine.IsExtQueryBounded.comp (qA := 3) (qP := 1) (fun q'' s'' => ?_)
        (keGroupAdapterSim_isBounded F desc κ C).isExtQueryBounded
      rcases q'' with p | u | d
      · exact hlift _ _ _
      · exact hlift _ _ _
      · refine OracleComp.IsCostBounded.interpret (cost := Sum.elim (fun _ => 0) (fun _ => 1))
          (fun | Sum.inl k => .query (Sum.inl k)
               | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
                   (ProbOracleComp.IsQueryBounded.query _)) ?_
        let sD : (dhSim F κ C).State := s''
        change OracleComp.IsCostBounded _
          (((fun r => Sum.inr (Sum.inr r)) <$> (dhSim F κ C).handle d).run sD) 3
        rw [StateT.run_map]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isExtQueryBounded_dhSim F κ C d sD)
    · exact (Machine.isExtQueryBounded_id _).mono (by omega)
  have hM : (hetMultiHybridSim (In := SmtInput) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
      (dhOtpSubSim F desc) κ C).IsExtQueryBounded 3 := by
    rw [hetMultiHybridSim_eq_pkg]
    rintro (p | u | ⟨j, q''⟩) s'
    · exact hlift _ _ _
    · exact hlift _ _ _
    · exact OracleComp.IsCostBounded.interpret (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (fun | Sum.inl k => .query (Sum.inl k)
             | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
                 (ProbOracleComp.IsQueryBounded.query _))
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hsub j q'' (s' j)))
  exact hM.comp (isExtQueryBounded_padSimCleanWith (PadScheme.group F desc)
    (sampleGroupKey F desc) κ C)

variable (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) {AdvQ AdvR : Type}
  {A : ExecAdversary 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) AdvQ AdvR}
  {C : Finset (Fin 2)} {Z : Environment 2 SmtInput (List Bool) AdvQ AdvR}
  {κ tA tZ : ℕ} {z : List Bool}

/-- Reachable-run sampling budget for the embedded real-world `dhOtpProtocol` push system at any
`fuel : ℕ` (no uniform `orderBits` premise; uses `F.order (desc κ)` directly). -/
theorem isQueryBounded_run_dhOtpProtocol_typedPush
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let qDh := 2 * (κ + (Encoding.encNat (F.order (desc κ))).length)
    let qP := ucCompSimBound (2 * ucCompSimBound qDh 2) 3
    (TypedPush.run (ucTypedPushSystem (dhOtpProtocol F desc) A C Z κ) z fuel).IsQueryBounded
      (tA + qP + fuel * max tZ (max tA qP)) := by
  intro qDh qP
  have hdh : (dhReal F (fun n => pure (desc n)) κ C).IsBounded qDh := by
    simpa only [Nat.zero_add] using dhReal_isBounded F (gen := fun n => pure (desc n))
      (.pure (desc κ) 0) (fun _ hd => by
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
        exact hd ▸ le_rfl) C
  have had : (keGroupAdapter F κ C).IsBounded 1 := ⟨.pure () 1, fun q ⟨⟩ => by
    rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
    · dsimp only [keGroupAdapter, StateT.run]
      split_ifs <;> first | exact .pure _ 1 |
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
    · exact .pure _ 1⟩
  have hsub : ∀ j, (corruptRouter C (dhOtpSubProtocols F desc j κ C)).IsBounded
      (ucCompSimBound qDh 2) := fun j => by
    refine isBounded_routeCorrupt C ?_
    fin_cases j
    · exact (isBounded_hybridWrap had).comp (isBounded_routeCorrupt C hdh)
    · exact ⟨.pure _ _, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  have hpad : (padProtocol (PadScheme.group F desc) κ C).IsBounded 2 := by
    simpa only [Polynomial.eval_ofNat] using padProtocol_polyBounded (PadScheme.group F desc) κ C
  have hwrap : (pkgMultiHybridWrap (NQ := fun j => RoutedNetQ 2 (padSubIn j) (dhOtpSubNetQ j))
      (NR := fun j => RoutedNetR (padSubOut j) (dhOtpSubNetR F j))
      (hetReplyPkg 2 padSubOut (dhOtpSubNetR F)).inj
      (padProtocol (PadScheme.group F desc) κ C)).IsBounded 3 := by
    refine ⟨.pure _ 3, fun q s => ?_⟩
    rcases q with p | ⟨⟩ | ⟨j, q'⟩
    · exact ((hpad.2 (.inl p) s).interpret fun | .inl _ => .query _ | .inr _ => .query _).mono
        (by omega)
    · exact .pure _ 3
    · refine OracleComp.IsCostBounded.mono ?_ (show 1 ≤ 3 by omega)
      exact ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s
  exact TypedPush.isQueryBounded_run_ucTypedPushSystem
    (hwrap.comp (SSP.isBounded_parFinDep hsub)) hA hZ fuel

/-- Reachable-run sampling budget for the embedded ideal `fsmt` push system with
`compSim (dhOtpSim F desc) A` at any `fuel : ℕ`, under uniform `orderBits` across `F.Desc`. -/
theorem isQueryBounded_run_fsmt_dhOtpSim_typedPush {orderBits : ℕ}
    (hord : ∀ d : F.Desc, (Encoding.encNat (F.order d)).length ≤ orderBits)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let qD := ucCompSimBound 1 (2 * (κ + orderBits) + 4)
    let tS := ucCompSimBound (ucCompSimBound (κ + orderBits + 6) (ucMultiSimBound 2 qD)) tA
    (TypedPush.run (ucTypedPushSystem (fsmt (PadScheme.group F desc).msgDom).toProtocol
      (compSim (dhOtpSim F desc) A) C Z κ) z fuel).IsQueryBounded
      (tS + 0 + fuel * max tZ (max tS 0)) := by
  intro qD tS
  have hsub : ∀ j, (dhOtpSubSim F desc j κ C).IsBounded qD := fun j => by
    fin_cases j
    · exact (hybridSim_isBounded_at (dhSim_isBounded F hord κ C)).comp
        (keGroupAdapterSim_isBounded F desc κ C)
    · exact (Machine.isBounded_id _).mono (by
        dsimp only [qD, ucCompSimBound]
        omega)
  have hM : ((hetMultiHybridSim (In := SmtInput) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
      (dhOtpSubSim F desc)) κ C).IsBounded (ucMultiSimBound 2 qD) := by
    rw [hetMultiHybridSim_eq_pkg]
    exact pkgMultiHybridSim_isBounded_at _ _ hsub
  have hct : (sampleGroupKey F desc κ).IsQueryBounded (κ + orderBits) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((F.sampleExp_isQueryBounded κ (desc κ)).mono (Nat.add_le_add_left (hord (desc κ)) κ))
  have hpad : (padSimCleanWith (PadScheme.group F desc) (sampleGroupKey F desc) κ C).IsBounded
      (κ + orderBits + 6) :=
    ⟨.pure _ _, fun q s => (padSimWith_isBounded _ _ hct C).2 q (s.clean _ κ C)⟩
  have hfsmt : ((fsmt (PadScheme.group F desc).msgDom).toProtocol κ C).IsBounded 0 :=
    ⟨.pure _ 0, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩
  exact TypedPush.isQueryBounded_run_ucTypedPushSystem hfsmt (hA.comp (hM.comp hpad)) hZ fuel

end Budgets

/-! ### 3. Concrete and asymptotic push-semantics security -/

section PushSecurity

variable (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) {AdvQ AdvR : Type}
  (A : ExecAdversary 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) AdvQ AdvR)
  (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR)
  (κ : ℕ) (aux : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}

/-- Zero-timeout completion for real (`dhOtpProtocol`, `A`) and ideal (`fsmt`,
`compSim (dhOtpSim F desc) A`) push runs at `ucPullBridgeFuel bZ tA` and
`ucPullBridgeFuel bZ (12 * tA)`. -/
theorem dhOtp_typedPush_none_eq_zero (C : Finset (Fin 2))
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (12 * tA) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dhOtpProtocol F desc) A C Z κ) aux fuel₁).eval none = 0 ∧
      (TypedPush.run (ucTypedPushSystem (fsmt (PadScheme.group F desc).msgDom).toProtocol
        (compSim (dhOtpSim F desc) A) C Z κ) aux fuel₂).eval none = 0 :=
  ⟨TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ (compSim (dhOtpSim F desc) A) C Z κ aux hZ
      ((hA.comp (isExtQueryBounded_dhOtpSim F desc κ C)).mono (Nat.mul_comm _ _).le) hfuel₂⟩

/-- **Concrete all-honest `CloseTo` DDH bound for `dhOtpProtocol` in `ucTypedPushSystem`.** At
`C = ∅` and sufficient fuels, the `Option Bool` output laws are within
`Adv^DDH(dhDistinguisher F dummy (dhOtpHopEnv F desc A Z) aux) + 5 / 2 ^ κ` (no `orderBits`). -/
theorem closeTo_run_dhOtp_typedPush
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ ∅).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (12 * tA) ≤ fuel₂) :
    let D := dhDistinguisher F (dummyAdversary 2 DhRealQ (DhRealR F)) (dhOtpHopEnv F desc A Z) aux
    CloseTo (TypedPush.run (ucTypedPushSystem (dhOtpProtocol F desc) A ∅ Z κ) aux fuel₁).eval
      (TypedPush.run (ucTypedPushSystem (fsmt (PadScheme.group F desc).msgDom).toProtocol
        (compSim (dhOtpSim F desc) A) ∅ Z κ) aux fuel₂).eval
      (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (desc n)) D κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (desc n)) D κ) +
        5 / 2 ^ κ : ℝ≥0) := by
  rw [TypedPush.eval_run_ucTypedPushSystem (dhOtpProtocol F desc) A ∅ Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem _ (compSim (dhOtpSim F desc) A) ∅ Z κ aux hZ
      ((hA.comp (isExtQueryBounded_dhOtpSim F desc κ ∅)).mono (Nat.mul_comm _ _).le) hfuel₂]
  refine (Game.closeTo_iff_advantage_le.mpr ?_).map some
  have hdh := advantage_dh_le F (fun n => pure (desc n))
    (dummyAdversary 2 DhRealQ (DhRealR F)) (dhOtpHopEnv F desc A Z) κ aux
  rw [show (fun n => (pure (desc n) : ProbComp F.Desc).eval) = fun n => PMF.pure (desc n) from
    funext fun n => ProbComp.eval_pure (desc n)] at hdh
  have hhop := advantage_dhOtp_hop F desc A ∅ Z κ aux
  dsimp only [advantage] at hhop
  refine hhop.trans ?_
  simp only [↓reduceIte]
  refine (add_le_add hdh le_rfl).trans_eq ?_
  rw [add_assoc, ← add_div]
  norm_num

/-- **Exact push-semantics simulation of `dhOtpProtocol` under static corruption.** For every
nonempty `C` and sufficient fuels, real and ideal `TypedPush.run` output laws coincide. -/
theorem eval_run_dhOtp_typedPush_eq_of_nonempty {C : Finset (Fin 2)} (hC : C.Nonempty)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (12 * tA) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dhOtpProtocol F desc) A C Z κ) aux fuel₁).eval =
      (TypedPush.run (ucTypedPushSystem (fsmt (PadScheme.group F desc).msgDom).toProtocol
        (compSim (dhOtpSim F desc) A) C Z κ) aux fuel₂).eval := by
  rw [TypedPush.eval_run_ucTypedPushSystem (dhOtpProtocol F desc) A C Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem _ (compSim (dhOtpSim F desc) A) C Z κ aux hZ
      ((hA.comp (isExtQueryBounded_dhOtpSim F desc κ C)).mono (Nat.mul_comm _ _).le) hfuel₂,
    eval_exec_dhOtp_eq_of_nonempty F desc A hC Z κ aux]

end PushSecurity

section Asymptotic

variable (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) {desc : ℕ → F.Desc}

/-- **Asymptotic embedded `TypedPush` DH-OTP realization against `dummyAdversary`.** Under polytime
`desc` and `DDH (fun κ => PMF.pure (desc κ))`, `dhOtpSim F desc` is strict PPT and gives
`Computational.Close` for all `C`, strict-PPT `Z`, and `fuel ≥ ucPullBridgeFuel (bZ κ z) 12`
(embedded pull wrappers and uniform strict-PPT samplers only, not ITM UC [Canetti2020]). -/
theorem dhOtp_typedPush_dummy_close_of_ddh (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => PMF.pure (desc κ))) :
    (dhOtpSim F desc).IsPPT smtNet (dhOtpRealPort F descDecoder) ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) DhOtpRealQ (DhOtpRealR F)),
        Z.IsPPT smtParty (dhOtpRealPort F descDecoder) →
        ∀ {bZ fuel : ℕ → List Bool → ℕ}, (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) 12 ≤ fuel κ z) →
          Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem (dhOtpProtocol F desc)
              (dummyAdversary 2 DhOtpRealQ (DhOtpRealR F)) C Z κ) z (fuel κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (fsmt (PadScheme.group F desc).msgDom).toProtocol (dhOtpSim F desc) C Z κ)
              z (fuel κ z)) := by
  refine ⟨isPPT_dhOtpSim F descDecoder hdesc, fun C Z hZ _ _ hZb hfuel => ?_⟩
  have hcl := (dhOtp_close_of_ddh F descDecoder hdesc hddh (dhOtpRealPort F descDecoder)
    (Adversary.isPPT_dummyAdversary 2 _) hZ C
    (fun _ => Computational.adversaryCap_dummy smtParty _ ∅ Z)).trans
    (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])
  exact TypedPush.typedPush_of_close hcl hZb (fun _ => Machine.isExtQueryBounded_id _)
    (fun κ => isExtQueryBounded_dhOtpSim F desc κ C)
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    hfuel

/-- **Asymptotic embedded `TypedPush` DH-OTP realization for `SteadyAdversaryAdmissible`
adversaries.** Under polytime `desc` and `DDH (fun κ => PMF.pure (desc κ))`, `compSim` is strict PPT
and gives `Computational.Close` under `AdversaryCap` at `C = ∅` and fuel meeting
`ucPullBridgeFuel (bZ κ z) (12 * tA κ)` (embedded pull wrappers and uniform strict-PPT samplers
only, not ITM UC [Canetti2020]). -/
theorem dhOtp_typedPush_close_of_ddh (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => PMF.pure (desc κ)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) AdvQ AdvR)
    (hA : SteadyAdversaryAdmissible (dhOtpRealPort F descDecoder) control A) :
    (compSim (dhOtpSim F desc) A).IsPPT smtNet control ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR),
        Z.IsPPT smtParty control →
        (C = ∅ → Computational.AdversaryCap smtParty (dhOtpRealPort F descDecoder)
          control A ∅ Z) →
        ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (12 * tA κ) ≤ fuel κ z) →
          Computational.Close (fun κ z => TypedPush.exec
              (ucTypedPushSystem (dhOtpProtocol F desc) A C Z κ) z (fuel κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (fsmt (PadScheme.group F desc).msgDom).toProtocol
              (compSim (dhOtpSim F desc) A) C Z κ) z (fuel κ z)) := by
  refine ⟨hA.isPPT_compSim (isPPT_dhOtpSim F descDecoder hdesc),
    fun C Z hZ hcap _ _ _ hZb hAb hfuel => ?_⟩
  obtain ⟨certA, -⟩ := hA.steady
  exact TypedPush.typedPush_of_close
    (dhOtp_close_of_ddh F descDecoder hdesc hddh control ⟨certA⟩ hZ C hcap) hZb hAb
    (fun κ => ((hAb κ).comp (isExtQueryBounded_dhOtpSim F desc κ C)).mono (Nat.mul_comm _ _).le)
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    hfuel

end Asymptotic

/-! ### 4. Honest-run completeness and fuel-sharpness separation -/

section CompletenessAndSharpness

/-- `7`-query honest-delivery environment for `dhOtpProtocol`: submits `m` at sender `0`, polls
receiver `1`, releases DH share `1`, re-polls sender `0` (sending masked `m` on `fauth`), releases
DH share `0` and `fauth`, and checks receiver `1` outputs `some m`. -/
@[expose] def dhOtpHonestDeliverEnv (F : DecodablePrimeOrderGroupFamily) (m : List Bool) :
    Environment 2 SmtInput (List Bool) DhOtpRealQ (DhOtpRealR F) := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) (.send m)
  let _ ← queryParty (1 : Fin 2) .recv
  let _ ← queryAdv (.inr (.sub 0 (.inr (.inr (.inr (.inr (.inr (.release 1))))))))
  let _ ← queryParty (0 : Fin 2) .recv
  let _ ← queryAdv (.inr (.sub 0 (.inr (.inr (.inr (.inr (.inr (.release 0))))))))
  let _ ← queryAdv (.inr (.sub 1 (.inr .release)))
  let out ← queryParty (1 : Fin 2) .recv
  pure (decide (out = some m))

private noncomputable abbrev dhOtpR (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (κ : ℕ) := hetSessionRouter ∅ fun j => dhOtpSubProtocols F desc j κ ∅

private def dhOtpSubPack (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) (κ : ℕ)
    (sd : DhState F) (du : DuplexState) (au : AuthState) :
    (dhOtpR F desc κ).State | 0 => ((), (sd, du)) | 1 => au

private def dhOtpPack (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) (κ : ℕ)
    (p : PadState) (t : (dhOtpR F desc κ).State) :
    (corruptRouter ∅ (dhOtpProtocol F desc κ ∅)).State := (p, t)

private theorem dhOtp_sub_step (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) (κ : ℕ)
    (j : Fin 2) q sd du au {r} (s' : _) {t' : (dhOtpR F desc κ).State}
    (h : ((corruptRouter ∅ (dhOtpSubProtocols F desc j κ ∅)).handle q).run
      (dhOtpSubPack F desc κ sd du au j) = pure (r, s'))
    (ht : Function.update (dhOtpSubPack F desc κ sd du au) j s' = t' := by
      exact funext fun | 0 => rfl | 1 => rfl) :
    ((dhOtpR F desc κ).handle ⟨j, q⟩).run (dhOtpSubPack F desc κ sd du au) = pure (r, t') :=
  (SSP.parFinDep_handle (fun j => corruptRouter ∅ (dhOtpSubProtocols F desc j κ ∅)) j q _).trans
    (by
      rw [h, map_pure, ht]
      rfl)

private theorem dhOtp_run_query {α} (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) (κ : ℕ)
    c (k : hetMultiPartySpec 2 2 padSubIn padSubOut c → ProbOracleComp _ α) t :
    (dhOtpR F desc κ).runFrom (liftHetMultiParty (ProbOracleComp.query c >>= k)) t =
      ((dhOtpR F desc κ).handle ⟨c.session, .inl (c.party, c.input)⟩).run t >>= fun y =>
        (dhOtpR F desc κ).runFrom (liftHetMultiParty (k y.1)) y.2 := by
  rw [liftHetMultiParty_bind, Machine.runFrom_bind]
  exact congrArg (fun m : ProbOracleComp _ (hetMultiPartySpec 2 2 padSubIn padSubOut c × _) =>
    m >>= fun y => (dhOtpR F desc κ).runFrom (liftHetMultiParty (k y.1)) y.2)
    ((congrArg ((dhOtpR F desc κ).runFrom · t) (liftHetMultiParty_query_inr c)).trans
      (Machine.runFrom_query _ _ t))

private theorem dhOtp_ke (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) (κ : ℕ)
    (i : Fin 2) sd du au : ((dhOtpR F desc κ).handle ⟨0, .inl (i, ())⟩).run
      (dhOtpSubPack F desc κ sd du au) = pure ((dhRealKeyStep F i sd du).1.bind Sum.getRight?,
    match (dhRealKeyStep F i sd du).2 with | (sd', du') => dhOtpSubPack F desc κ sd' du' au) := by
  refine dhOtp_sub_step F desc κ 0 _ sd du au ((), (dhRealKeyStep F i sd du).2) ?_
  refine (congrArg (StateT.run · _)
    (corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i) ())).trans ?_
  uc_norm [dhOtpSubProtocols, compose, Machine.comp, hybridWrap, keGroupAdapter, StateT.run,
    Finset.notMem_empty, ↓reduceIte]
  exact (congrArg (fun m => (fun a : Option (F.Desc ⊕ List Bool) × (DhState F × DuplexState) =>
    (a.1.bind Sum.getRight?, ((), a.2))) <$> m) (dhRealMachine_handle_key F
      (fun n => pure (desc n)) κ ∅ (Finset.notMem_empty i) sd du)).trans (map_pure _ _)

private theorem dhOtp_net (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) (κ : ℕ) j q
    (p : PadState) (t : (dhOtpR F desc κ).State) :
    ((corruptRouter ∅ (dhOtpProtocol F desc κ ∅)).handle (.inr (.inr (.sub j q)))).run
      (dhOtpPack F desc κ p t) = (fun y => ((.inr (.inr ⟨j, y.1⟩) : DhOtpRealR F),
        dhOtpPack F desc κ p y.2)) <$> ((dhOtpR F desc κ).handle ⟨j, .inr q⟩).run t := by
  refine (congrArg (StateT.run · _) (corruptRouter_handle_inr_inr ∅ _ _)).trans
    ((StateT.run_map _ _ _).trans ?_)
  uc_norm [dhOtpProtocol, composeHetFamily, pkgComposeHetFamily, pkgMultiHybridWrap,
    Machine.comp, StateT.run, StateT.lift, hetReplyPkg, dhOtpR]
  exact bind_pure_comp _ _

/-- **Pull-model honest-delivery completeness for `dhOtpProtocol`:** from initial exponents `e`
and valid encoded group element `m`, running `dhOtpHonestDeliverEnv F m` at `C = ∅` outputs `true`
with probability `1`. -/
theorem dhOtpProtocol_honestDeliver_runFrom (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (κ : ℕ) (m z : List Bool) (hm : F.isElem (desc κ, m) = true) (e : DhExps) :
    Prod.fst <$> (corruptRouter ∅ (dhOtpProtocol F desc κ ∅)).runFrom
      (dhOtpHonestDeliverEnv F m κ z) (({}, fun
        | 0 => ((), ({ desc := desc κ, exps := e }, { secParam := κ }))
        | 1 => ({ secParam := κ } : AuthState)) :
        (corruptRouter ∅ (dhOtpProtocol F desc κ ∅)).State) = pure true := by
  let P := PadScheme.group F desc
  have hauth i x sd du au := dhOtp_sub_step F desc κ 1 (.inl (i, x)) sd du au
    (AuthState.input P.ctDom i x au).2 (t' := dhOtpSubPack F desc κ sd du
      (AuthState.input P.ctDom i x au).2) (congrArg (StateT.run · au)
      (corruptRouter_handle_inl_of_notMem ∅ (dhOtpSubProtocols F desc 1 κ ∅)
        (Finset.notMem_empty i) x))
  have hrel (j : Fin 2) sd du au : ((dhOtpR F desc κ).handle ⟨0, .inr (.inr (.inr (.inr (.inr
      (.inr (.release j))))))⟩).run (dhOtpSubPack F desc κ sd du au) = pure (.inr (.inr (.inr (.inr
      (.inr none)))), dhOtpSubPack F desc κ sd (DuplexState.backdoor (.release j) du).2 au) :=
    dhOtp_sub_step F desc κ 0 _ sd du au ((), (sd, (DuplexState.backdoor (.release j) du).2))
      (by cases j using Fin.cases <;> rfl)
  have hin i x (p : PadState) (t : (dhOtpR F desc κ).State) : ((corruptRouter ∅ (dhOtpProtocol F
      desc κ ∅)).handle (.inl (i, x))).run (dhOtpPack F desc κ p t) = (fun ⟨⟨o, p'⟩, t'⟩ =>
      (o, dhOtpPack F desc κ p' t')) <$> (dhOtpR F desc κ).runFrom
      (liftHetMultiParty ((padProtocol P κ ∅).handle (.inl (i, x)) p)) t :=
    congrArg (StateT.run · _) (corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i) x)
  let k := F.encode (desc κ) (((e.exp0 : ZMod (F.order (desc κ))) * e.exp1) • F.generator (desc κ))
  have hlp {α} (x : α) t : (dhOtpR F desc κ).runFrom (liftHetMultiParty (pure x)) t = pure (x, t) :=
    (congrArg ((dhOtpR F desc κ).runFrom · t) (OracleComp.interpret_pure _ x)).trans
      (Machine.runFrom_pure _ x t)
  change Prod.fst <$> (corruptRouter ∅ (dhOtpProtocol F desc κ ∅)).runFrom
    (dhOtpHonestDeliverEnv F m κ z) (dhOtpPack F desc κ {} (dhOtpSubPack F desc κ
      { desc := desc κ, exps := e } { secParam := κ } { secParam := κ })) = pure true
  have hcomm := (deriveKey_shareWord F (desc κ) e.exp1 e.exp0).trans (by rw [mul_comm])
  have hmap o : (Sum.inr <$> o : Option (F.Desc ⊕ List Bool)) = o.map Sum.inr := rfl
  dsimp only [dhOtpHonestDeliverEnv, queryParty, queryAdv]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, hin 0, padProtocol,
    Finset.notMem_empty, ↓reduceIte, PadState.clean, PadState.record, P, PadScheme.group, hm,
    Option.filter_none, Option.isNone_none, Bool.and_self, Option.isSome_some, Bool.not_false]
  rw [dhOtp_run_query, dhOtp_ke, pure_bind]
  simp only [dhRealKeyStep, dhke_simps, DhState.setStarted, DuplexState.get, AuthSlot.submit,
    AuthSlot.read, Option.isNone_none, Bool.and_self, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, hmap, Option.map_none, Option.bind_none, hlp, map_pure, pure_bind, hin 1,
    padProtocol, Finset.notMem_empty, one_ne_zero, dhOtp_run_query]
  rw [dhOtp_ke, pure_bind]
  simp only [dhRealKeyStep, dhke_simps, DhState.setStarted, DuplexState.get, AuthSlot.submit,
    AuthSlot.read, Option.isNone_none, Bool.and_self, Bool.not_false, Bool.false_eq_true,
    one_ne_zero, ↓reduceIte, hmap, Option.map_none, hauth, map_pure, pure_bind]
  rw [dhOtp_net, hrel, map_pure, pure_bind]
  simp only [hin 0, padProtocol, Finset.notMem_empty, ↓reduceIte, PadState.clean, PadState.record,
    P, PadScheme.group, hm, Option.filter_some, Option.isSome_some, Bool.not_false, Bool.and_self]
  rw [dhOtp_run_query, dhOtp_ke, pure_bind]
  simp only [dhRealKeyStep, dhke_simps, DuplexState.backdoor, DuplexState.get, AuthSlot.release,
    AuthSlot.read, hmap, Option.map_some, Option.bind_some, deriveKey_shareWord, Fin.isValue,
    one_ne_zero, Bool.not_true, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Sum.getRight?,
    dhOtp_run_query, pure_bind, hauth, hlp, map_pure]
  rw [dhOtp_net, hrel, map_pure, pure_bind, dhOtp_net, dhOtp_sub_step F desc κ 1 _ _ _ _
    (AuthState.backdoor .release _).2 rfl (t' := dhOtpSubPack F desc κ _ _
      (AuthState.backdoor .release _).2), map_pure, pure_bind, hin 1]
  simp only [padProtocol, Finset.notMem_empty, one_ne_zero, ↓reduceIte, dhOtp_run_query]
  rw [dhOtp_ke, pure_bind]
  simp [dhRealKeyStep, dhke_simps, DuplexState.backdoor, DuplexState.get, AuthState.input,
    AuthState.backdoor, AuthSlot.submit, AuthSlot.release, AuthSlot.read, dhOtpSubPack, hauth, hlp,
    hcomm, k, show P.ctDom κ (F.add (desc κ, k, m)) = true from P.mask_dom κ k m
      (F.isElem_encode (desc κ) _) hm, show P.unmask κ k (F.add (desc κ, k, m)) = m from
      P.unmask_mask κ k m (F.isElem_encode (desc κ) _) hm]

/-- **Honest-run completeness in `ucTypedPushSystem`:** for every valid encoded group element `m`
and `fuel ≥ ucPullBridgeFuel 7 1` (`= 29`), `dhOtpProtocol` against `dummyAdversary` at `C = ∅`
delivers `m` to party `1` and decides `some true` with probability `1`. -/
theorem eval_run_dhOtp_typedPush_honestDeliver_eq_pure_some_true
    (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) (κ : ℕ) (m z : List Bool)
    (hm : F.isElem (desc κ, m) = true) {fuel : ℕ} (hfuel : ucPullBridgeFuel 7 1 ≤ fuel) :
    (TypedPush.run (ucTypedPushSystem (dhOtpProtocol F desc)
      (dummyAdversary 2 DhOtpRealQ (DhOtpRealR F)) ∅ (dhOtpHonestDeliverEnv F m) κ)
      z fuel).eval = PMF.pure (some true) := by
  have hZb : ProbOracleComp.IsQueryBounded (dhOtpHonestDeliverEnv F m κ z) 7 :=
    ext_of_total (OracleComp.IsCostBounded.mono (n := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by
      dsimp only [dhOtpHonestDeliverEnv, queryParty, queryAdv, ProbOracleComp.query]
      repeat refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => ?_
      exact .pure _ 0) (by decide))
  rw [TypedPush.eval_run_ucTypedPushSystem _ (dummyAdversary 2 DhOtpRealQ (DhOtpRealR F)) ∅ _ κ z
    hZb (Machine.isExtQueryBounded_id _) hfuel, exec_dummyAdversary,
    Machine.eval_run_eq_bind_closeEval, PMF.map_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pd, sub⟩ hst => ?_
  supp_cases hst [corruptRouter, dhOtpProtocol, composeHetFamily, pkgComposeHetFamily, Machine.comp,
    pkgMultiHybridWrap, padProtocol, hetSessionRouter, SSP.parFinDep] with ⟨sub', hsub', heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have h0 := (ProbComp.mem_support_pi_iff _ sub).mp hsub' 0
  simp only [corruptRouter, dhOtpSubProtocols, compose, Machine.comp, hybridWrap, keGroupAdapter,
    dhReal, dhProtocol, IdealFunctionality.toProtocol, fauthDuplex, pure_bind, bind_assoc,
    ProbComp.eval_bind, ProbComp.eval_pure] at h0
  obtain ⟨x0, -, h0'⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0
  obtain ⟨x1, -, h0eq⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0'
  have hsubEq : sub = (fun
        | 0 => ((), ({ desc := desc κ, exps := ⟨x0 % F.order (desc κ), x1 % F.order (desc κ)⟩ },
            { secParam := κ }))
        | 1 => ({ secParam := κ } : AuthState)) := funext fun
        | 0 => (PMF.mem_support_pure_iff _ _).mp h0eq
        | 1 => (PMF.mem_support_pure_iff _ _).mp ((ProbComp.mem_support_pi_iff _ sub).mp hsub' 1)
  rw [hsubEq, ← Machine.closeEval_map]
  exact (congrArg (PMF.map some ∘ Machine.closeEval)
    (dhOtpProtocol_honestDeliver_runFrom F desc κ m z hm _)).trans
    ((congrArg (PMF.map some) (Machine.closeEval_pure _)).trans (PMF.pure_map _ _))

/-- **Equal-fuel timeout separation for `dhOtpProtocol` (`3 ≤ fuel ≤ 4`):** on
`repeatAdvEnv (.inr (.outer ())) 1`, `dhOtpSim` answers locally in `3` steps (deciding `true`),
while `dhOtpProtocol` with `dummyAdversary` needs `5 = ucPullBridgeFuel 1 1` steps and times out at
`fuel ≤ 4` (returning `false`), giving exact advantage `1` for every `C`. -/
theorem advantage_dhOtp_typedPush_outerFuel_eq_one (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hlo : 3 ≤ fuel) (hhi : fuel ≤ 4) :
    Game.advantage (TypedPush.exec (ucTypedPushSystem (dhOtpProtocol F desc)
        (dummyAdversary 2 DhOtpRealQ (DhOtpRealR F)) C
        (repeatAdvEnv (.inr (.outer ())) 1) κ) z fuel).eval
      (TypedPush.exec (ucTypedPushSystem (fsmt (PadScheme.group F desc).msgDom).toProtocol
        (dhOtpSim F desc) C (repeatAdvEnv (.inr (.outer ())) 1) κ) z fuel).eval = 1 := by
  have hreal : (TypedPush.exec (ucTypedPushSystem (dhOtpProtocol F desc)
      (dummyAdversary 2 DhOtpRealQ (DhOtpRealR F)) C
      (repeatAdvEnv (.inr (.outer ())) 1) κ) z fuel).eval = PMF.pure false := by
    rw [TypedPush.eval_exec, eval_run_dummy_repeatAdvEnv_timeout _ C _ 1 κ z hhi, PMF.pure_map]
    rfl
  rw [dhOtpSim, hetMultiHybridSim_eq_pkg]
  let Si := ucTypedPushSystem (fsmt (PadScheme.group F desc).msgDom).toProtocol
    (compSim (padSimCleanWith (PadScheme.group F desc) (sampleGroupKey F desc))
      (pkgMultiHybridSim (hetReplyPkg 2 padSubOut (dhOtpSubNetR F))
        (hetReplyPkg 2 padSubOut padSubBackR) (dhOtpSubSim F desc)))
    C (repeatAdvEnv (.inr (.outer ())) 1) κ
  have h3 : (TypedPush.run Si z 3).eval = PMF.pure (some true) := by
    rw [TypedPush.eval_run, TypedPush.eval_init_ucTypedPushSystem, PMF.bind_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨sM, sP⟩ _ => ?_
    rw [PMF.bind_map]
    refine PMF.bind_eq_pure_of_forall_mem_support fun f _ => ?_
    dsimp only [Function.comp_apply]
    rw [TypedPush.runFrom_succ_env_of_pure Si 2 rfl rfl rfl,
      TypedPush.runFrom_succ_node_of_pure Si 1 rfl rfl (Finset.notMem_empty _) rfl,
      TypedPush.runFrom_succ_env_of_pure Si 0 rfl rfl rfl,
      TypedPush.runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hi1 : (TypedPush.exec Si z fuel).eval true = 1 :=
    le_antisymm (PMF.coe_le_one _ _)
      ((by simp [h3] : (1 : ℝ≥0∞) = (TypedPush.run Si z 3).eval (some true)).le.trans
        ((TypedPush.eval_run_some_mono Si z hlo true).trans_eq
          (TypedPush.eval_typedPushGame_true Si z fuel).symm))
  have hideal : (TypedPush.exec Si z fuel).eval = PMF.pure true := PMF.ext_bool (by simpa using hi1)
  rw [hreal, hideal, ← NNReal.coe_inj, Game.coe_advantage]
  simp [Game.succProbability]

end CompletenessAndSharpness

/-! ### 5. Closed non-vacuity and sharpness witnesses -/

section Witnesses

/-- Schnorr group of order `11` in `(ZMod 23)ˣ` (sanity witness; constant `desc` fails DDH). -/
private noncomputable def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

/-- `Unit`-indexed restriction of `schnorrDecodableGroups` to `d23` (`orderBits = 4`; no DDH). -/
private noncomputable def d23Fam : DecodablePrimeOrderGroupFamily :=
  let S := schnorrDecodableGroups
  have c {α} {e : α ↪ List Bool} : ComputableInPolyTime (fun _ => d23) e S.encDesc := .const d23
  { Desc := Unit, encDesc := encUnit, order := fun _ => 11, prime_order := fun _ => by decide
    Carrier := fun _ => S.Carrier d23, addCommGroup := fun _ => S.addCommGroup d23
    module := fun _ => S.module d23, generator := fun _ => S.generator d23
    card_carrier := fun _ => S.card_carrier d23, generator_ne_zero := fun _ => S.generator_ne_zero _
    encode := fun _ => S.encode d23, encode_injective := fun _ => S.encode_injective d23
    add := fun p => S.add (d23, p.2), add_encode := fun _ => S.add_encode d23
    smul := fun p => S.smul (d23, p.2), smul_encode := fun _ => S.smul_encode d23
    computableInPolyTime_order := .const 11, computableInPolyTime_generator := .const _
    computableInPolyTime_add := S.computableInPolyTime_add.comp (c.prod (by fun_prop))
    computableInPolyTime_smul := S.computableInPolyTime_smul.comp (c.prod (by fun_prop))
    decode := fun _ => S.decode d23, decode_encode := fun _ => S.decode_encode d23
    encode_eq_of_decode_eq_some := S.encode_eq_of_decode_eq_some
    computableInPolyTime_isElem := S.computableInPolyTime_isElem.comp (c.prod (by fun_prop)) }

/-- Closed witness on `schnorrDecodableGroups` at `d23`: honest delivery at `fuel = 29`, zero-fuel
timeout, outer-query separation at `fuel = 4`, and real completion at `fuel = 5`. -/
private example :
    let F := schnorrDecodableGroups
    let desc : ℕ → F.Desc := fun _ => d23
    let m := F.encode d23 (F.generator d23)
    let A := dummyAdversary 2 DhOtpRealQ (DhOtpRealR F)
    (TypedPush.run (ucTypedPushSystem (dhOtpProtocol F desc) A ∅
      (dhOtpHonestDeliverEnv F m) 0) [] 29).eval = PMF.pure (some true) ∧
    (TypedPush.run (ucTypedPushSystem (dhOtpProtocol F desc) A ∅
      (dhOtpHonestDeliverEnv F m) 0) [] 0).eval = PMF.pure none ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem (dhOtpProtocol F desc) A ∅
        (repeatAdvEnv (.inr (.outer ())) 1) 0) [] 4).eval
      (TypedPush.exec (ucTypedPushSystem (fsmt (PadScheme.group F desc).msgDom).toProtocol
        (dhOtpSim F desc) ∅ (repeatAdvEnv (.inr (.outer ())) 1) 0) [] 4).eval = 1 ∧
    (TypedPush.run (ucTypedPushSystem (dhOtpProtocol F desc) A ∅
      (repeatAdvEnv (.inr (.outer ())) 1) 0) [] 5).eval = PMF.pure (some true) :=
  ⟨eval_run_dhOtp_typedPush_honestDeliver_eq_pure_some_true _ _ 0 _ []
      (schnorrDecodableGroups.isElem_encode d23 _) (by decide),
    TypedPush.eval_run_zero _ [],
    advantage_dhOtp_typedPush_outerFuel_eq_one _ _ ∅ 0 [] (by decide) (by decide),
    eval_run_dummy_repeatAdvEnv_decide _ ∅ _ 1 0 [] (by decide)⟩

/-- Closed witness on `d23Fam` (`orderBits = 4`, `Decoder.unit`): strict-PPT `dhOtpSim`, steady
dummy adversary, sampling budgets, zero-timeout completion, and corrupted equality at `C = {0}`. -/
private example :
    let desc : ℕ → d23Fam.Desc := fun _ => ()
    let A := dummyAdversary 2 DhOtpRealQ (DhOtpRealR d23Fam)
    let Z : Environment 2 SmtInput (List Bool) DhOtpRealQ (DhOtpRealR d23Fam) :=
      repeatAdvEnv (.inr (.outer ())) 1
    let rR := TypedPush.run (ucTypedPushSystem (dhOtpProtocol d23Fam desc) A {0} Z 0) [] 5
    let rI := TypedPush.run (ucTypedPushSystem
      (fsmt (PadScheme.group d23Fam desc).msgDom).toProtocol
      (compSim (dhOtpSim d23Fam desc) A) {0} Z 0) [] 27
    (dhOtpSim d23Fam desc).IsPPT smtNet (dhOtpRealPort d23Fam Decoder.unit) ∧
      SteadyAdversaryAdmissible (dhOtpRealPort d23Fam Decoder.unit)
        (dhOtpRealPort d23Fam Decoder.unit) A ∧
      (∃ qR qI, rR.IsQueryBounded qR ∧ rI.IsQueryBounded qI) ∧
      (rR.eval none = 0 ∧ rI.eval none = 0) ∧ rR.eval = rI.eval := by
  intro desc A Z
  dsimp only
  have hord : ∀ d : d23Fam.Desc, (Encoding.encNat (d23Fam.order d)).length ≤ 4 :=
    fun _ => show (Encoding.encNat 11).length ≤ 4 by decide
  have hA : (A 0 {0}).IsBounded 1 := Machine.isBounded_id _
  have hZ : OracleComp.IsQueryBounded (Z 0 []) 1 := isQueryBounded_repeatAdvEnv _ 1 0 []
  have hAe : (A 0 {0}).IsExtQueryBounded 1 := hA.isExtQueryBounded
  exact ⟨isPPT_dhOtpSim d23Fam Decoder.unit (.const ()),
    steadyAdversaryAdmissible_dummy 2 (dhOtpRealPort d23Fam Decoder.unit),
    ⟨_, _, isQueryBounded_run_dhOtpProtocol_typedPush d23Fam desc hA hZ 5,
      isQueryBounded_run_fsmt_dhOtpSim_typedPush d23Fam desc hord hA hZ 27⟩,
    dhOtp_typedPush_none_eq_zero d23Fam desc A Z 0 [] {0} (ext_of_total hZ) hAe
      (by decide) (by decide),
    eval_run_dhOtp_typedPush_eq_of_nonempty d23Fam desc A Z 0 [] (Finset.singleton_nonempty 0)
      (ext_of_total hZ) hAe (by decide) (by decide)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC
