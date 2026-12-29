/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReplyCaps
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.HetMultiSession.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Languages.Probabilistic.ZeroCoin
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped homogeneous multi-session UC composition (`Profile.execCut`)

Lifts fixed-arity homogeneous-interface `m`-session UC composition (`composeFamily`,
`composeMulti`, `multiHybridSim`, and `absorbMultiHybrid` over `WordPort.multiNet`) to
`Computational.Profile.execCut` for every fixed `m : ℕ`, including `m = 0` (#6043, #10521).

All declarations are original library infrastructure in the fixed-`n`-party, fixed-`Fin m`-session
(depth-1), static-corruption, pull-based, uniform strict-PPT word-port UC model, with uniform
strict-PPT auxiliary-input samplers in `Computational.Close`. No equivalence to Canetti's ITM UC
theorem ([Canetti2020], Theorem 22) is claimed. `multiComposeExecCutSource` retains
`AdversaryRequestCostBounded` (#5293, without steadiness or `PolyBounded` clauses) and the
composition theorems assume global `Machine.IsReplyBounded` on components (non-reply-bounded
`SteadyAdversaryAdmissible` composition is left to a follow-up leaf).
`multiComposeExecCutRuntimeSource` fixes explicit adversary call and reply-cap schedules (#5285).

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiOuterNetPort`,
  `Cslib.Crypto.Protocols.UC.multiSessionHopEnv`: routed network port and single-hop environment.
* `Cslib.Crypto.Protocols.UC.multiComposeExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.multiComposeExecCutSource`,
  `Cslib.Crypto.Protocols.UC.multiComposeExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.multiComposeExecCutRuntimeTarget`: asymptotic and `RuntimeBudget`
  `Profile.execCut` profiles for `composeFamily` (and `composeMulti`).

## Main results

* Admission: `Cslib.Crypto.Protocols.UC.multiComposeExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.multiComposeExecCutRuntimeSource_adversary_dummy`.
* Reply-bound, PPT, and cap transfer:
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.multiHybridWrap`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.sessionRouter`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.composeFamily`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.multiHybridSim`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_multiHybridSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.protocolCap_composeFamily_of_replyBounded`,
  `Cslib.Crypto.Protocols.UC.adversaryCap_compSim_multiHybridSim_of_replyBounded`,
  `Cslib.Crypto.Protocols.UC.execCap_composeFamily_compSim_of_replyBounded`.
* Hop reductions and composition: `Cslib.Crypto.Protocols.UC.absorbMultiHybrid_isPPT_of_reachable`,
  `Cslib.Crypto.Protocols.UC.multiSessionHopEnv_isPPT_of_replyBounded`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_witness_of_dummy`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_emulatesOn_of_calls`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.composeFamily_zero_boundedEmulation`.
* Closed output laws: `Cslib.Crypto.Protocols.UC.isPPT_exec_composeFamily_of_cuts`,
  `Cslib.Crypto.Protocols.UC.isPPT_exec_composeFamily_of_replyBounded`.
* Sharp separations: `Cslib.Crypto.Protocols.UC.multiCompose_adversaryCap_echoDoubling_separation`,
  `Cslib.Crypto.Protocols.UC.multiCompose_protocolCap_echoDoubling_separation`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 6.1–6.3.
* [C. Brzuska et al., *State Separation for Code-Based Game-Playing Proofs*][BrzuskaDFKK2018].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §§3.1, 3.11.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

/-! ### Ports, hop environment, `Profile.execCut` profiles, and dummy admission -/

section Profiles

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
  (control : WordPort Q R) (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
  (σ : Fin m → Protocol n SubIn SubOut NQ NR)

/-- Full routed network port for `composeFamily` over `WordPort.multiNet` (all `m : ℕ`). -/
abbrev multiOuterNetPort (m : ℕ) :
    WordPort (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)) :=
  WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet))

/-- Single-hop reduction environment for session `j₀ : Fin m` of untagged `composeFamily`. -/
@[expose] def multiSessionHopEnv (C : Finset (Fin n))
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁) (φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂)
    (S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (Z : Environment n In Out (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) (j₀ : Fin m) :
    Environment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) :=
  fun κ z => SSP.hybridDistinguisherDep (fun j => corruptRouter C (π j κ C))
    (fun j => execMachine (φ j) (S j) κ C) (absorbMultiHybrid C ρ Z κ z) j₀

/-- Canonical `Profile.execCut` profile for `composeFamily ρ σ` over `WordPort.multiNet`. -/
@[expose] def multiComposeExecCutTarget :
    Profile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R :=
  Profile.execCut party (WordPort.multiNet m raw (WordPort.sum sub subNet)) control
    (composeFamily ρ σ)

/-- Execution-capped source profile restricting adversaries to `AdversaryRequestCostBounded`. -/
@[expose] def multiComposeExecCutSource :
    Profile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R :=
  { multiComposeExecCutTarget party raw sub subNet control ρ σ with
    adversary := AdversaryRequestCostBounded (multiOuterNetPort party raw sub subNet m) control }

/-- `RuntimeBudget` `Profile.execCut` source profile with schedules `qA`, `netCap`, `minCap`. -/
@[expose] def multiComposeExecCutRuntimeSource (qA netCap minCap : ℕ → ℕ) :
    ConcreteProfile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R RuntimeBudget :=
  let net := multiOuterNetPort party raw sub subNet m
  ConcreteProfile.ofRuntime party control
    { multiComposeExecCutTarget party raw sub subNet control ρ σ with
      adversary := fun A => AdversaryRequestCostBounded net control A ∧
        (∀ κ C, (A κ C).IsBounded (qA κ)) ∧
        Machine.RepliesWithin A (WordInterface.net net) (WordInterface.net control) netCap minCap }
    minCap

/-- `RuntimeBudget`-indexed `Profile.execCut` target profile with simulator call schedule `qS`. -/
@[expose] def multiComposeExecCutRuntimeTarget (qS minCap : ℕ → ℕ) :
    ConcreteProfile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R RuntimeBudget :=
  ConcreteProfile.ofRuntime party control
    { multiComposeExecCutTarget party raw sub subNet control ρ σ with
      adversary := fun S => ∀ κ C, (S κ C).IsBounded (qS κ) } minCap

/-- `dummyAdversary` is unconditionally eligible in `multiComposeExecCutSource`. -/
theorem multiComposeExecCutSource_eligible_dummy :
    (multiComposeExecCutSource party raw sub subNet (multiOuterNetPort party raw sub subNet m)
      ρ σ).Eligible (multiOuterNetPort party raw sub subNet m) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _⟩

/-- `dummyAdversary` is admitted when `1 ≤ qA κ` and `netCap κ ≤ minCap κ`. -/
theorem multiComposeExecCutRuntimeSource_adversary_dummy {qA netCap minCap : ℕ → ℕ}
    (hq : ∀ κ, 1 ≤ qA κ) (hcap : ∀ κ, netCap κ ≤ minCap κ) :
    (multiComposeExecCutRuntimeSource party raw sub subNet
      (multiOuterNetPort party raw sub subNet m) ρ σ qA netCap minCap).adversary
      (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _,
    fun κ C => (by simpa only [Polynomial.eval_one] using
      dummyAdversary_polyBounded n _ _ κ C : (dummyAdversary n _ _ κ C).IsBounded 1).mono (hq κ),
    (Machine.repliesWithin_id _ netCap).mono hcap⟩

end Profiles

/-! ### Reply-bound, strict-PPT, cap, and request-cost closure -/

section Core

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
  {sub : WordPort (Fin n × SubIn) (Option SubOut)}
  {subNet : WordPort NQ NR} {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
  {control : WordPort Q R} {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
  {σ : Fin m → Protocol n SubIn SubOut NQ NR}
  {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁} {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
  {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
    (NetR ⊕ RoutedNetR SubOut NR) Q R}
  {A₁ : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁))
    (NetR ⊕ RoutedNetR SubOut NR₁) Q R}
  {Z₀ : Environment n In Out (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
    (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
  {Z₁ : Environment n In Out (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
    (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
  {pf : Fin m → Profile n SubIn SubOut NQ₂ NR₂
    (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {C : Finset (Fin n)} {Z : Environment n In Out Q R}
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hρ : ρ.IsPPT party raw (fun _ => sub))
  (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface fun _ : Fin m => sub)
    (WordInterface.protocol party raw))
  (hσ : ∀ j, (σ j).IsPPT sub subNet)
  (hσR : ∀ j, Machine.IsReplyBounded (σ j) WordInterface.empty
    (WordInterface.protocol sub subNet))
  (hπ : ∀ j : Fin m, 0 < j.val → (π j).IsPPT sub subNet₁)
  (hπR : ∀ j, Machine.IsReplyBounded (π j) WordInterface.empty
    (WordInterface.protocol sub subNet₁))
  (hφ : ∀ j : Fin m, j.val + 1 < m → (φ j).IsPPT sub subNet₂)
  (hφR : ∀ j, Machine.IsReplyBounded (φ j) WordInterface.empty
    (WordInterface.protocol sub subNet₂))
  (hS : ∀ j, (S j).IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁))
  (hSR : ∀ j, Machine.IsReplyBounded (S j) (WordInterface.net (WordPort.sum sub subNet₂))
    (WordInterface.net (WordPort.sum sub subNet₁)))

private theorem support_lowerWith_liftMultiParty {α : Type} (b : ℕ)
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    OracleComp.support (ProbOracleComp.lowerWith
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub subNet) b
      (liftMultiParty (NQ := NQ) (NR := NR) prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith
        (hetMultiPartyInterface fun _ : Fin m => sub) b prog) := by
  induction prog using ProbOracleComp.induction with
  | pure _ => simp [liftMultiParty_pure]
  | sample_bind _ _ ih =>
    rw [liftMultiParty, liftHetMultiParty_bind, liftHetMultiParty_sample,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_sample]
    intro x hx
    obtain ⟨u, hu, hxu⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨u, hu, ih u hxu⟩
  | query_bind c _ ih =>
    have hq : liftHetMultiParty (NQ := fun _ : Fin m => NQ) (NR := fun _ : Fin m => NR)
        (ProbOracleComp.query c) = ProbOracleComp.query
          (spec := hetSessionSpec n (fun _ => SubIn) (fun _ => SubOut)
            (fun _ => NQ) (fun _ => NR)) ⟨c.session, .inl (c.party, c.input)⟩ :=
      liftHetMultiParty_query_inr c
    rw [liftMultiParty, liftHetMultiParty_bind, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_bind]
    intro x hx
    obtain ⟨r, hr, hxr⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    have hr' := Eq.mp (congrArg (fun t => r ∈ OracleComp.support
      (ProbOracleComp.lowerWith (SSP.depSessionInterface fun _ : Fin m =>
        WordInterface.exec sub subNet) b t)) hq) hr
    obtain ⟨u, hu, rfl⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query _ b _ hr'
    refine OracleComp.mem_supportWith_bind_iff.mpr ⟨_, ?_, ih _ hxr⟩
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      Functor.map_map]
    refine OracleComp.mem_supportWith_map_iff.mpr
      ⟨u, by simp [ProbOracleComp.supportWith_query], ?_⟩
    rw [List.take_of_length_le hu]
    rfl

private theorem support_lowerWith_liftPkgMultiSubNet {α : Type} (j : Fin m) (b : ℕ)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (multiOuterNetPort party raw sub subNet m)) b
      (liftPkgMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (multiReplyPkg m SubOut NR) j prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (WordPort.sum sub subNet))
        (b + ((WordPort.sum sub subNet).reply (.inl none)).length) prog) := by
  let sp := netSpec (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
    (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))
  let h : RoutedNetQ n SubIn NQ → ProbOracleComp sp (RoutedNetR SubOut NR) :=
    fun q => pkgSubReply (multiReplyPkg m SubOut NR) j <$>
      ProbOracleComp.query (spec := sp) (.inr (.sub j q))
  have hsim : liftPkgMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (multiReplyPkg m SubOut NR) j prog = ProbOracleComp.simulate h prog :=
    (OracleComp.substitute_eq_interpret _ prog).symm
  rw [hsim, ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.substitute_eq_interpret, OracleComp.support, OracleComp.support,
    OracleComp.supportWith_interpret, OracleComp.supportWith_interpret]
  refine OracleComp.supportWith_mono (fun | .inl _ => subset_rfl | .inr q => ?_) prog
  intro v hv
  simp only [h, OracleComp.sumHandler, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, Functor.map_map, OracleComp.mem_supportWith_map_iff,
    ProbOracleComp.supportWith_query, Set.mem_univ, true_and] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨(subNetPortMap party raw sub subNet).replyMap () (List.take b w), ?_⟩
  rw [List.take_of_length_le (subNetPortMap_reply_fit party raw sub subNet b () w)]
  refine ((subNetPortMap party raw sub subNet).decodeReply_replyMap q (List.take b w)).trans ?_
  rcases List.take b w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl

include hρR in
/-- `multiHybridWrap` preserves `Machine.IsReplyBounded` over `WordPort.multiNet` (all `m`). -/
theorem Machine.IsReplyBounded.multiHybridWrap (subNet : WordPort NQ NR) :
    Machine.IsReplyBounded (fun κ C => UC.multiHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub subNet)
      (WordInterface.protocol party (WordPort.multiNet m raw subNet)) := by
  let iIn := SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub subNet
  obtain ⟨bρ, hbρ, hleρ⟩ := hρR
  obtain ⟨bIn, hbIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bρ p + bIn p + 1, by growth_poly [hbρ, hbIn],
    fun p q (s : (ρ p.secParam p.corrupted).State) x hx => ?_⟩
  have hlm : ∀ {α β : Type} (f : α → β)
      (t : ProbOracleComp (SSP.depSessionSpec fun _ : Fin m => execSpec n SubIn SubOut NQ NR) α)
      (z : β), z ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound (f <$> t)) →
      ∃ y ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound t), f y = z := by
    intro _ _ _ _ _ hz
    rw [ProbOracleComp.lowerWith_map] at hz
    exact OracleComp.mem_supportWith_map_iff.mp hz
  rcases q with pq | (oq | ⟨j, sq⟩)
  · exact (hleρ p (.inl pq) s x (support_lowerWith_liftMultiParty _ _ hx)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · obtain ⟨y, hy, rfl⟩ := hlm _ _ x (Eq.mp (congrArg (fun t => x ∈ OracleComp.support
        (ProbOracleComp.lowerWith iIn p.replyBound t))
        (multiHybridWrap_handle_inr_outer (NQ := NQ) (NR := NR) (ρ p.secParam p.corrupted) oq s))
      hx)
    exact Nat.succ_le_succ ((hleρ p (.inr oq) s y
      (support_lowerWith_liftMultiParty _ _ hy)).trans (Nat.le_add_right _ _))
  · obtain ⟨r, hr, rfl⟩ := hlm _ _ x (Eq.mp (congrArg (fun t => x ∈ OracleComp.support
        (ProbOracleComp.lowerWith iIn p.replyBound t))
        (multiHybridWrap_handle_inr_sub (NR := NR) (ρ p.secParam p.corrupted) j sq s)) hx)
    obtain ⟨u, hu, rfl⟩ := iIn.exists_word_of_mem_support_lowerWith_query p.replyBound _ hr
    have h1 := hleIn p ⟨j, .inr sq⟩ u
    rw [List.take_of_length_le hu] at h1
    exact Nat.succ_le_succ (h1.trans (Nat.le_add_left _ _))

include hσR in
/-- `sessionRouter` preserves `Machine.IsReplyBounded` across any `Fin m` family (incl. `m = 0`). -/
theorem Machine.IsReplyBounded.sessionRouter :
    Machine.IsReplyBounded (fun κ C => UC.sessionRouter C fun j => σ j κ C) WordInterface.empty
      (SSP.depSessionInterface fun _ : Fin m =>
        WordInterface.exec sub (WordPort.sum sub subNet)) := by
  choose b hb hle using fun j => (hσR j).routeCorrupt
  refine ⟨fun p => ∑ j : Fin m, b j p, PolyBounded.sum Finset.univ fun j _ => hb j,
    fun p ⟨j, q⟩ s x hx => ?_⟩
  dsimp only [UC.sessionRouter, hetSessionRouter, SSP.parFinDep, StateT.run] at hx
  rw [ProbOracleComp.lowerWith_map] at hx
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  exact (hle j p q (s j) y hy).trans
    (Finset.single_le_sum (f := fun k : Fin m => b k p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))

include hρR hσR in
/-- `composeFamily` preserves `Machine.IsReplyBounded` over `WordPort.multiNet` (all `m`). -/
theorem Machine.IsReplyBounded.composeFamily :
    Machine.IsReplyBounded (UC.composeFamily ρ σ) WordInterface.empty
      (WordInterface.protocol party (WordPort.multiNet m raw (WordPort.sum sub subNet))) :=
  (hρR.multiHybridWrap (WordPort.sum sub subNet)).comp (Machine.IsReplyBounded.sessionRouter hσR)

include hSR in
/-- `multiHybridSim` preserves `Machine.IsReplyBounded` over `WordPort.multiNet` (all `m`). -/
theorem Machine.IsReplyBounded.multiHybridSim
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR) :
    Machine.IsReplyBounded
      (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (multiOuterNetPort party raw sub subNet₂ m))
      (WordInterface.net (multiOuterNetPort party raw sub subNet₁ m)) := by
  let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
  let net₂ := multiOuterNetPort party raw sub subNet₂ m
  choose bS hbS hleS using hSR
  obtain ⟨bOut, hbOut, hleOut⟩ := (WordInterface.net net₂).exists_polyBounded_reply_take (n := n)
  have hshift : ComputableInPolyTime (fun p : PPTParam n => p.withCap (p.replyBound + c₀))
      (encPPTParam n) (encPPTParam n) := by realize_ppt [PPTParam.withCap]
  have hsum := PolyBounded.sum (Finset.univ : Finset (Fin m)) fun j _ =>
    (hbS j).comp hshift.polyBounded_length
  refine ⟨fun p => (∑ j : Fin m, bS j (p.withCap (p.replyBound + c₀))) + 2 +
      (bOut p + ((party.reply none).length + 1)), by growth_poly [hsum, hbOut],
    fun p q (s : ∀ j, (S j p.secParam p.corrupted).State) y hy => ?_⟩
  have hpass : ∀ q₂, y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₂)
      p.replyBound ((StateT.lift (outerReply <$> ProbOracleComp.query q₂)).run s)) →
      ((multiOuterNetPort party raw sub subNet₁ m).reply y.1).length ≤
        bOut p + ((party.reply none).length + 1) := fun q₂ hq => by
    rw [StateT.run_lift_map, ProbOracleComp.lowerWith_map] at hq
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
    obtain ⟨u, hu, rfl⟩ := (WordInterface.net net₂).exists_word_of_mem_support_lowerWith_query
      p.replyBound q₂ hr
    have h1 := hleOut p q₂ u
    rw [List.take_of_length_le hu] at h1
    have hout : ∀ r : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂),
        ((multiOuterNetPort party raw sub subNet₁ m).reply
          (outerReply (OuterR₁ := RoutedNetR SubOut NR₁) r)).length ≤
          (net₂.reply r).length + ((party.reply none).length + 1) := fun
      | .inl _ | .inr (.inl _) => Nat.le_add_right _ _
      | .inr (.inr _) => Nat.le_add_left _ _
    exact (hout _).trans (Nat.add_le_add_right h1 _)
  rcases q with pq | (oq | ⟨j, sq⟩)
  · exact (hpass (.inl pq) hy).trans (Nat.le_add_left _ _)
  · exact (hpass (.inr (.outer oq)) hy).trans (Nat.le_add_left _ _)
  · dsimp only [UC.multiHybridSim, pkgMultiHybridSim, pkgMultiHybridSimMachine, StateT.run] at hy
    have hz := support_lowerWith_liftPkgMultiSubNet (party := party) (raw := raw) (sub := sub)
      (subNet := subNet₂) j p.replyBound _ hy
    rw [ProbOracleComp.lowerWith_map] at hz
    obtain ⟨z, hz', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    have h1 := (hleS j (p.withCap (p.replyBound + c₀)) sq (s j) z hz').trans
      (Finset.single_le_sum (f := fun k : Fin m => bS k (p.withCap (p.replyBound + c₀)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact (Nat.add_le_add_right h1 2).trans (Nat.le_add_right _ _)

include hρ in
private theorem isPPT_multiHybridWrap (subNet : WordPort NQ NR) :
    Machine.IsPPTFamily (fun κ C => multiHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub subNet)
      (WordInterface.protocol party (WordPort.multiNet m raw subNet)) :=
  let ⟨cert⟩ := hρ
  ⟨multiHybridWrapCert subNet (WordPort.multiNet m raw subNet) cert (fun _ => rfl) (fun _ => rfl)
    (WordPort.multiNet_decode m raw subNet)⟩

include hS hSR in
/-- Strict-PPT closure of `compSim (multiHybridSim S) A₁` for reply-bounded `S j`. -/
theorem isPPT_compSim_multiHybridSim_of_cost
    (hA : A₁.IsPPT (multiOuterNetPort party raw sub subNet₁ m) control)
    (hAcost : AdversaryRequestCostBounded (multiOuterNetPort party raw sub subNet₁ m) control A₁) :
    (compSim (multiHybridSim S) A₁).IsPPT (multiOuterNetPort party raw sub subNet₂ m) control :=
  let ⟨b, hb, hs⟩ := hAcost
  hA.comp_of_replyBounded_cost (Adversary.IsPPT.multiHybridSim party raw hS)
    (Machine.IsReplyBounded.multiHybridSim hSR party raw) b hb fun p req s => hs p req.2 s

include hρR hσR in
/-- Global reply bounds on `ρ` and `σ j` yield `ProtocolCap` for `composeFamily ρ σ`. -/
theorem protocolCap_composeFamily_of_replyBounded
    (A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R) (C : Finset (Fin n)) (Z : Environment n In Out Q R) :
    ProtocolCap party (WordPort.multiNet m raw (WordPort.sum sub subNet))
      (composeFamily ρ σ) A C Z :=
  ReplyCap.of_global _ C (hρR.composeFamily hσR).routeCorrupt

include hSR in
/-- Globally reply-bounded `S j` preserve `AdversaryCap` across `compSim (multiHybridSim S) A₁`. -/
theorem adversaryCap_compSim_multiHybridSim_of_replyBounded
    (hcapA : AdversaryCap party (multiOuterNetPort party raw sub subNet₁ m) control A₁ C Z) :
    AdversaryCap party (multiOuterNetPort party raw sub subNet₂ m) control
      (compSim (multiHybridSim S) A₁) C Z :=
  adversaryCap_compSim (Machine.IsReplyBounded.multiHybridSim hSR party raw) hcapA

include hρR hφR hSR in
/-- Transfer `AdversaryCap` on `A₁` into ideal-side `ExecCap` under global reply bounds. -/
theorem execCap_composeFamily_compSim_of_replyBounded
    (hcapA : AdversaryCap party (multiOuterNetPort party raw sub subNet₁ m) control A₁ C Z) :
    ExecCap party (WordPort.multiNet m raw (WordPort.sum sub subNet₂)) control
      (composeFamily ρ φ) (compSim (multiHybridSim S) A₁) C Z :=
  ⟨adversaryCap_compSim_multiHybridSim_of_replyBounded hSR hcapA,
    protocolCap_composeFamily_of_replyBounded hρR hφR _ C Z⟩

/-! ### Strict-PPT hop reductions and hybrid closeness -/

include hsub in
private theorem execMachine_isPPT_of_replyBounded_cost
    {ctrl : WordPort NQ₁ NR₁} {φ₀ : Protocol n SubIn SubOut NQ₂ NR₂}
    {D : ExecAdversary n SubIn SubOut NQ₂ NR₂ NQ₁ NR₁} (hφ₀ : φ₀.IsPPT sub subNet₂)
    (hφ₀R : Machine.IsReplyBounded φ₀ WordInterface.empty (WordInterface.protocol sub subNet₂))
    (hD : D.IsPPT (WordPort.sum sub subNet₂) ctrl)
    (hDc : AdversaryRequestCostBounded (WordPort.sum sub subNet₂) ctrl D) :
    Machine.IsPPTFamily (fun κ C => execMachine φ₀ D κ C) WordInterface.empty
      (WordInterface.exec sub ctrl) := by
  obtain ⟨b, hb, hs⟩ := hDc
  have hp : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      (sub.query (sub.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam n) encBits) encUnary := by
    have := sub.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  refine (hD.liftAdversary (party := sub)).comp_of_replyBounded_cost (hφ₀.corruptRouter hsub)
    hφ₀R.routeCorrupt (fun p w => b p w + ((sub.query (sub.queryDecoder.decode w)).length + 1))
    (hb.add hp.polyBounded) fun p req s => ?_
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.protocol sub (WordPort.sum sub subNet₂)).requestCost)
      (Sum.inr (.inl (sub.queryDecoder.decode w)))).bind fun _ => .pure _ 0).mono
      (Nat.le_add_left _ _)
  · exact (isCostBounded_liftRightProgram (WordInterface.net sub)
      (WordInterface.net (WordPort.sum sub subNet₂)) (hs p w s)).mono (Nat.le_add_right _ _)

include hparty hρ in
/-- Absorbing a strict-PPT `ρ` preserves strict PPT under a reachable `ReplyCap`. -/
theorem absorbMultiHybrid_isPPT_of_reachable (C : Finset (Fin n))
    (hZ : Z₀.IsPPT party (multiOuterNetPort party raw sub subNet m))
    (hcap : ReplyCap (fun κ set => routeCorrupt set (multiHybridWrap (ρ κ set)))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub (WordPort.sum sub subNet))
      party (multiOuterNetPort party raw sub subNet m) C Z₀) :
    SSP.Distinguisher.IsPPT (absorbMultiHybrid C ρ Z₀)
      (SSP.depSessionInterface fun _ : Fin m =>
        WordInterface.exec sub (WordPort.sum sub subNet)) :=
  let ⟨cap, hcapP, hfit⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ
    ((isPPT_multiHybridWrap hρ (WordPort.sum sub subNet)).routeCorrupt hparty) C cap hcapP hfit

include hparty hsub hρ hρR in
/-- Strict-PPT witness for `multiSessionHopEnv` under global reply bounds (only `j ≠ j₀`). -/
theorem multiSessionHopEnv_isPPT_of_replyBounded (C : Finset (Fin n)) (j₀ : Fin m)
    (hZ : Z₁.IsPPT party (multiOuterNetPort party raw sub subNet₁ m))
    (hπ' : ∀ j, j₀ < j → (π j).IsPPT sub subNet₁)
    (hπR' : ∀ j, j₀ < j → Machine.IsReplyBounded (π j) WordInterface.empty
      (WordInterface.protocol sub subNet₁))
    (hφS : ∀ j, j < j₀ → SSP.Package.IsPPT (fun κ => execMachine (φ j) (S j) κ C)
      WordInterface.empty (WordInterface.exec sub (WordPort.sum sub subNet₁)))
    (hφSR : ∀ j, j < j₀ → SSP.Package.IsReplyBounded (fun κ => execMachine (φ j) (S j) κ C)
      WordInterface.empty (WordInterface.exec sub (WordPort.sum sub subNet₁))) :
    (multiSessionHopEnv C ρ π φ S Z₁ j₀).IsPPT sub (WordPort.sum sub subNet₁) :=
  SSP.isPPT_hybridDistinguisherDep
    (iE := fun _ : Fin m => WordInterface.exec sub (WordPort.sum sub subNet₁)) j₀
    (fun j hj => ((hπ' j hj).corruptRouter hsub).toPackage C)
    (fun j hj => (hπR' j hj).routeCorrupt.toPackage C) hφS hφSR
    (absorbMultiHybrid_isPPT_of_reachable hparty hρ C hZ
      (ReplyCap.of_global Z₁ C (hρR.multiHybridWrap (WordPort.sum sub subNet₁)).routeCorrupt))

private theorem close_composeFamily_dummy_of_hops
    (h : ∀ j : Fin m, Close
      (exec (π j) (dummyAdversary n _ _) C (multiSessionHopEnv C ρ π φ S Z₁ j))
      (exec (φ j) (S j) C (multiSessionHopEnv C ρ π φ S Z₁ j))) :
    Close (exec (composeFamily ρ π) (dummyAdversary n _ _) C Z₁)
      (exec (composeFamily ρ φ) (multiHybridSim S) C Z₁) :=
  (Close.of_eval_eq fun _ _ => by
      rw [exec_composeFamily_dummy]
      rfl).trans
    ((Close.parFinDep (real := fun j κ => corruptRouter C (π j κ C))
      (ideal := fun j κ => execMachine (φ j) (S j) κ C)
      (A := absorbMultiHybrid C ρ Z₁) fun j =>
        (Close.of_eval_eq fun _ _ => by
          rw [exec_dummyAdversary]
          rfl).trans (h j)).trans
      (Close.of_eval_eq fun _ _ => by rw [eval_exec_composeFamily_multiHybridSim]))

/-! ### Concrete and asymptotic `Profile.execCut` composition -/

include hSR in
private theorem lift_dummy_execCut
    {p : Profile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) Q R}
    (w : Witness party (multiOuterNetPort party raw sub subNet₁ m)
      (multiComposeExecCutTarget party raw sub subNet₁
        (multiOuterNetPort party raw sub subNet₁ m) ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂
        (multiOuterNetPort party raw sub subNet₁ m) ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) (dummyAdversary n _ _) (multiHybridSim S))
    (hA : A₁.IsPPT (multiOuterNetPort party raw sub subNet₁ m) control)
    (hsim : (compSim (multiHybridSim S) A₁).IsPPT
      (multiOuterNetPort party raw sub subNet₂ m) control)
    (hp : ∀ C Z, p.tester A₁ C Z → ExecCap party
      (WordPort.multiNet m raw (WordPort.sum sub subNet₁)) control (composeFamily ρ π) A₁ C Z) :
    Witness party control p (multiComposeExecCutTarget party raw sub subNet₂ control ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) A₁ (compSim (multiHybridSim S) A₁) :=
  w.of_dummy ⟨hsim, trivial⟩
    (fun C Z hz => ⟨hz.1.absorbAdversary_of_reachable hA C (hp C Z hz.2).1,
      adversaryCap_dummy party _ C _,
      by simpa only [ProtocolCap, absorbAdversary_dummy] using (hp C Z hz.2).2⟩)
    (fun C Z hz ⟨_, _, hP⟩ => ⟨hz.1,
      adversaryCap_compSim_multiHybridSim_of_replyBounded hSR (hp C Z hz.2).1,
      by simpa only [ProtocolCap, ← absorbAdversary_compSim] using hP⟩)

include hSR in
/-- Lift a `Profile.execCut` dummy witness to any `multiComposeExecCutSource`-eligible `A₁`. -/
theorem composeFamily_execCut_witness_of_dummy
    (w : Witness party (multiOuterNetPort party raw sub subNet₁ m)
      (multiComposeExecCutTarget party raw sub subNet₁
        (multiOuterNetPort party raw sub subNet₁ m) ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂
        (multiOuterNetPort party raw sub subNet₁ m) ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) (dummyAdversary n _ _) (multiHybridSim S))
    (hA : (multiComposeExecCutSource party raw sub subNet₁ control ρ π).Eligible control A₁) :
    Witness party control (multiComposeExecCutSource party raw sub subNet₁ control ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ control ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) A₁ (compSim (multiHybridSim S) A₁) :=
  let ⟨b, hb, hs⟩ := hA.2
  lift_dummy_execCut hSR w hA.1 (hA.1.comp_of_replyBounded_cost w.eligible.1
    (Machine.IsReplyBounded.multiHybridSim hSR party raw) b hb fun p req s => hs p req.2 s)
    fun _ _ h => h

section Runtime

variable {qρ qπ qφ qD : ℕ → ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
  (hρB : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπB : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
  (hφB : ∀ j κ C, (φ j κ C).IsBounded (qφ κ)) (hSB : ∀ j κ C, (S j κ C).IsBounded (qD κ))
  (hInd : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
    ucWithinCalls (ε j))

include hρR hπR hφR hS hSR hρB hπB hφB hSB hInd in
/-- Concrete `RuntimeBudget` `Profile.execCut` witness lifting
`composeFamily_indistinguishableWithin`, with one `PolynomiallyBounded` `netCap` fixed upfront. -/
theorem composeFamily_execCut_concreteWitness_runtime :
    ∃ netCap : ℕ → ℕ, PolynomiallyBounded netCap ∧
      ∀ {Q R : Type} (control : WordPort Q R) (qA minCap : ℕ → ℕ),
        (∀ κ, netCap κ ≤ minCap κ) → ∀ A,
        (multiComposeExecCutRuntimeSource party raw sub subNet₁ control ρ π qA netCap
          minCap).adversary A →
        ConcreteWitness
          (multiComposeExecCutRuntimeSource party raw sub subNet₁ control ρ π qA netCap minCap)
          (multiComposeExecCutRuntimeTarget party raw sub subNet₂ control ρ φ
            (fun κ => ucCompSimBound (ucMultiSimBound m (qD κ)) (qA κ)) minCap)
          (composeFamily ρ π) (composeFamily ρ φ) A (compSim (multiHybridSim S) A) (fun _ b => b)
          (fun κ b => ∑ j : Fin m, ε j κ (ucSessionHopBound m
            (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) (qπ κ) (qφ κ) (qD κ))) := by
  obtain ⟨rC, hrP, hrW⟩ := (hρR.composeFamily hπR).routeCorrupt.exists_repliesWithin (.const 0)
  obtain ⟨iC, hiP, hiW⟩ := (hρR.composeFamily hφR).routeCorrupt.exists_repliesWithin (.const 0)
  obtain ⟨sC, hsP, hsW⟩ :=
    (Machine.IsReplyBounded.multiHybridSim hSR party raw).exists_repliesWithin hiP
  let netCap (κ : ℕ) := rC κ + iC κ + sC κ
  refine ⟨netCap, (hrP.add hiP).add hsP, fun control qA minCap hmin A ⟨hAP, hAc, hAB, hAw⟩ => ?_⟩
  obtain ⟨hSimB, hComp⟩ := composeFamily_indistinguishableWithin hρB hπB hφB hSB hInd A hAB
  have hrLe : ∀ κ, rC κ ≤ netCap κ := fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hiLe : ∀ κ, iC κ ≤ netCap κ := fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact ConcreteWitness.of_ucWithinCalls_runtime hComp
    ⟨isPPT_compSim_multiHybridSim_of_cost hS hSR hAP hAc, hSimB⟩
    (fun _ _ _ _ _ hpT hcap _ =>
      ⟨execCap_composeFamily_compSim_of_replyBounded hρR hφR hSR hpT.1, hcap⟩)
    (fun κ C _ _ => execReplyBoundedOn_of_repliesWithin
      (hrW.mono fun k => le_min (hrLe k) ((hrLe k).trans (hmin k))) hAw κ C)
    (fun κ C _ _ => execReplyBoundedOn_of_repliesWithin
      (hiW.mono fun k => le_min le_rfl ((hiLe k).trans (hmin k)))
      (hAw.comp (hsW.mono fun _ => Nat.le_add_left _ _)) κ C)

include hρR hπR hφR hS hSR hρB hπB hφB hSB hInd in
/-- Asymptotic `Profile.execCut` `EmulatesOn` recovered from call-bounded `ucWithinCalls`
subroutine bounds (dropping `PolyBounded` and `RepliesWithin` on `A` and `Z`). -/
theorem composeFamily_execCut_emulatesOn_of_calls (control : WordPort Q R)
    (hqρ : PolynomiallyBounded qρ) (hqπ : PolynomiallyBounded qπ)
    (hqφ : PolynomiallyBounded qφ) (hqD : PolynomiallyBounded qD)
    (hneg : ∀ j (q : ℕ → ℕ), PolynomiallyBounded q → Negligible (fun κ => ε j κ (q κ))) :
    EmulatesOn party control (multiComposeExecCutSource party raw sub subNet₁ control ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ control ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) := by
  obtain ⟨nc, hncP, hcw⟩ := composeFamily_execCut_concreteWitness_runtime
    hρR hπR hφR hS hSR hρB hπB hφB hSB hInd
  let ctrl := multiOuterNetPort party raw sub subNet₁ m
  have hw0 := (hcw ctrl (fun _ => 1) nc (fun _ => le_rfl) (dummyAdversary n _ _)
    (multiComposeExecCutRuntimeSource_adversary_dummy party raw sub subNet₁ ρ π
      (fun _ => le_rfl) (fun _ => le_rfl))).toWitness_runtime hncP fun budget hbp => by
    obtain ⟨_, _, hst⟩ := hbp.env_poly
    have hq : PolynomiallyBounded (fun κ => ucSessionHopBound m
        (ucAbsorbBound (2 * (budget κ).env.steps) 1) (qρ κ) (qπ κ) (qφ κ) (qD κ)) := by
      dsimp only [ucSessionHopBound, ucSessionUnitBound, ucAbsorbBound]
      fun_prop
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun j _ => hneg j _ hq
  have hw : Witness party ctrl (multiComposeExecCutTarget party raw sub subNet₁ ctrl ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ ctrl ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) (dummyAdversary n _ _) (multiHybridSim S) :=
    ⟨⟨Adversary.IsPPT.multiHybridSim party raw hS, trivial⟩,
      fun C Z hz => ⟨hz.1, ReplyCap.of_global Z C
          ((Machine.IsReplyBounded.multiHybridSim hSR party raw).liftRight
            (iL := WordInterface.net party)),
        protocolCap_composeFamily_of_replyBounded hρR hφR _ C Z⟩,
      fun C Z hz => (hw0.close C Z hz).trans (Close.of_eval_eq fun _ _ => by
        rw [exec_compSim, absorbAdversary_dummy])⟩
  exact fun _ hA => ⟨_, composeFamily_execCut_witness_of_dummy hSR hw hA⟩

end Runtime

include hparty hsub hρ hρR hπ hπR hφ hφR hS hSR in
/-- Asymptotic `Profile.execCut` dummy witness for `composeFamily` (all `m`, incl. `m = 0`), needing
`IsPPT` on `π j` only for `0 < j.val` and `IsPPT`/`AdversaryRequestCostBounded` on `φ j`/`S j` only
for `j.val + 1 < m`. -/
theorem composeFamily_execCut_dummyWitness
    (hScost : ∀ j : Fin m, j.val + 1 < m →
      AdversaryRequestCostBounded (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) (S j))
    (child : ∀ j, Witness sub (WordPort.sum sub subNet₁)
      (Profile.execCut sub subNet₁ (WordPort.sum sub subNet₁) (π j))
      (pf j) (π j) (φ j) (dummyAdversary n _ _) (S j)) :
    let ctrl := multiOuterNetPort party raw sub subNet₁ m
    Witness party ctrl (multiComposeExecCutTarget party raw sub subNet₁ ctrl ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ ctrl ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) (dummyAdversary n _ _) (multiHybridSim S) := by
  refine ⟨⟨Adversary.IsPPT.multiHybridSim party raw hS, trivial⟩,
    fun C Z hz => ⟨hz.1, ReplyCap.of_global Z C
        ((Machine.IsReplyBounded.multiHybridSim hSR party raw).liftRight
          (iL := WordInterface.net party)),
      protocolCap_composeFamily_of_replyBounded hρR hφR _ C Z⟩,
    fun C Z hz => close_composeFamily_dummy_of_hops fun j => (child j).close C _ ?_⟩
  exact ⟨multiSessionHopEnv_isPPT_of_replyBounded hparty hsub hρ hρR C j hz.1
      (fun k hk => hπ k (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)) (fun k _ => hπR k)
      (fun k hk => (execMachine_isPPT_of_replyBounded_cost hsub (hφ k (lt_of_le_of_lt hk j.isLt))
        (hφR k) (hS k) (hScost k (lt_of_le_of_lt hk j.isLt))).toPackage C)
      (fun k _ => (((hSR k).liftRight (iL := WordInterface.net sub)).comp
        (hφR k).routeCorrupt).toPackage C),
    adversaryCap_dummy sub _ C _, ReplyCap.of_global _ C (hπR j).routeCorrupt⟩

include hparty hsub hρ hρR hπ hπR hφ hφR in
/-- Asymptotic computational `Profile.execCut` `EmulatesOn` for `composeFamily` (all `m`). -/
theorem composeFamily_execCut_emulatesOn (control : WordPort Q R)
    (hpfNet : ∀ j, (pf j).network = WordPort.sum sub subNet₂)
    (hpfSim : ∀ j D, (pf j).Eligible (WordPort.sum sub subNet₁) D →
      Machine.IsReplyBounded D (WordInterface.net (WordPort.sum sub subNet₂))
        (WordInterface.net (WordPort.sum sub subNet₁)) ∧
      (j.val + 1 < m →
        AdversaryRequestCostBounded (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) D))
    (child : ∀ j, EmulatesOn sub (WordPort.sum sub subNet₁)
      (Profile.execCut sub subNet₁ (WordPort.sum sub subNet₁) (π j)) (pf j) (π j) (φ j)) :
    EmulatesOn party control (multiComposeExecCutSource party raw sub subNet₁ control ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ control ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) := by
  choose S hS using fun j => child j (dummyAdversary n _ _)
    ⟨Adversary.isPPT_dummyAdversary n _, trivial⟩
  have hSR := fun j => (hpfSim j (S j) (hS j).eligible).1
  have hw := composeFamily_execCut_dummyWitness hparty hsub hρ hρR hπ hπR hφ hφR
    (fun j => hpfNet j ▸ (hS j).eligible.1) hSR (fun j => (hpfSim j (S j) (hS j).eligible).2) hS
  exact fun _ hA => ⟨_, composeFamily_execCut_witness_of_dummy hSR hw hA⟩

include hparty in
/-- Zero-session (`m = 0`) boundary: strict-PPT, reply-bounded `ρ₀` gives unrestricted
`BoundedEmulation` for arbitrary `Fin 0` families (no subroutine party-index extraction). -/
theorem composeFamily_zero_boundedEmulation
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂) (control : WordPort Q R)
    {ρ₀ : MultiHybridProtocol 0 n In Out NetQ NetR SubIn SubOut}
    (π₀ : Fin 0 → Protocol n SubIn SubOut NQ₁ NR₁)
    (φ₀ : Fin 0 → Protocol n SubIn SubOut NQ₂ NR₂)
    (hρ₀ : ρ₀.IsPPT party raw (fun _ => sub))
    (hρ₀R : Machine.IsReplyBounded ρ₀ (hetMultiPartyInterface fun _ : Fin 0 => sub)
      (WordInterface.protocol party raw)) :
    BoundedEmulation party control (WordPort.multiNet 0 raw (WordPort.sum sub subNet₁))
      (WordPort.multiNet 0 raw (WordPort.sum sub subNet₂))
      (composeFamily ρ₀ π₀) (composeFamily ρ₀ φ₀) := by
  have hp : ∀ {XQ XR : Type} (sn : WordPort XQ XR) (τ : Fin 0 → Protocol n SubIn SubOut XQ XR),
      (composeFamily ρ₀ τ).IsPPT party (WordPort.multiNet 0 raw (WordPort.sum sub sn)) :=
    fun sn _ => (isPPT_multiHybridWrap hρ₀ (WordPort.sum sub sn)).comp_of_replyBounded_subsingleton
      ⟨parFinDepCert fun j => j.elim0⟩ (Machine.IsReplyBounded.sessionRouter fun j => j.elim0)
      fun _ _ => ⟨fun _ _ => funext fun j => j.elim0⟩
  let S₀ : (j : Fin 0) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) := fun j => j.elim0
  have hS₀R := Machine.IsReplyBounded.multiHybridSim (S := S₀) (sub := sub) (subNet₁ := subNet₁)
    (subNet₂ := subNet₂) (fun j => j.elim0) party raw
  have hS₀P := Adversary.IsPPT.multiHybridSim (S := S₀) (sub := sub) (subNet₁ := subNet₁)
    (subNet₂ := subNet₂) party raw fun j => j.elim0
  let ctrl := multiOuterNetPort party raw sub subNet₁ 0
  have hw : Witness party ctrl (multiComposeExecCutTarget party raw sub subNet₁ ctrl ρ₀ π₀)
      (multiComposeExecCutTarget party raw sub subNet₂ ctrl ρ₀ φ₀)
      (composeFamily ρ₀ π₀) (composeFamily ρ₀ φ₀) (dummyAdversary n _ _) (multiHybridSim S₀) :=
    ⟨⟨hS₀P, trivial⟩, fun C Z hz => ⟨hz.1,
        ReplyCap.of_global Z C (hS₀R.liftRight (iL := WordInterface.net party)),
        protocolCap_composeFamily_of_replyBounded hρ₀R (fun j => j.elim0) _ C Z⟩,
      fun _ _ _ => close_composeFamily_dummy_of_hops fun j => j.elim0⟩
  exact ⟨hparty, hp subNet₁ π₀, hp subNet₂ φ₀, fun _ hA => ⟨_,
    lift_dummy_execCut (S := S₀) (fun j => j.elim0) hw hA.1
      (hA.1.comp_of_replyBounded_subsingleton hS₀P hS₀R
        fun _ _ => ⟨fun _ _ => funext fun j => j.elim0⟩) fun _ _ h => h⟩⟩

/-! ### Untruncated closed strict-PPT output laws -/

include hparty hsub hρ hσ in
/-- Untruncated `exec (composeFamily ρ σ) A C Z` is closed strict PPT from reachable cuts on `A`,
`ρ`, and `sessionRouter`, without a `Machine.comp` certificate or `Machine.IsReplyBounded`. -/
theorem isPPT_exec_composeFamily_of_cuts
    (hA : A.IsPPT (multiOuterNetPort party raw sub subNet m) control) (hZ : Z.IsPPT party control)
    (capA : AdversaryCap party (multiOuterNetPort party raw sub subNet m) control A C Z)
    (capP : ReplyCap (fun κ set => routeCorrupt set (multiHybridWrap (ρ κ set)))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub (WordPort.sum sub subNet))
      party (multiOuterNetPort party raw sub subNet m) C (absorbAdversary C A Z))
    (capS : ReplyCapOn (fun κ set => sessionRouter set fun j => σ j κ set) WordInterface.empty
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub (WordPort.sum sub subNet))
      C (absorbMultiHybrid C ρ (absorbAdversary C A Z))) :
    IsPPT encBool (fun κ z => exec (composeFamily ρ σ) A C Z κ z) :=
  (Machine.isPPT_run_of_reachable
    (absorbMultiHybrid_isPPT_of_reachable hparty hρ C (hZ.absorbAdversary_of_reachable hA C capA)
      capP)
    ⟨parFinDepCert fun j => Classical.choice ((hσ j).corruptRouter hsub)⟩ C capS).congr
    fun _ _ => by
      rw [exec_eq_exec_dummy, exec_composeFamily_dummy]
      rfl

include hparty hsub hρ hρR hσ hσR in
/-- Untruncated `exec (composeFamily ρ σ) A C Z` is strict PPT under reply bounds and a cap. -/
theorem isPPT_exec_composeFamily_of_replyBounded
    (hA : A.IsPPT (multiOuterNetPort party raw sub subNet m) control) (hZ : Z.IsPPT party control)
    (capA : AdversaryCap party (multiOuterNetPort party raw sub subNet m) control A C Z) :
    IsPPT encBool (fun κ z => exec (composeFamily ρ σ) A C Z κ z) :=
  isPPT_exec_composeFamily_of_cuts hparty hsub hρ hσ hA hZ capA
    (ReplyCap.of_global _ C (hρR.multiHybridWrap (WordPort.sum sub subNet)).routeCorrupt)
    (ReplyCapOn.of_global _ C (Machine.IsReplyBounded.sessionRouter hσR))

end Core

/-! ### Sharp echo-doubling and non-reply-bounded separations (`#10521`) -/

section Separations

private def echoLoop {ι : Type} {E : ι → Type} (mkQ : List Bool → ι)
    (getR : ∀ w, E (mkQ w) → List Bool) (k : ℕ) (w : List Bool) : ProbOracleComp E (List Bool) :=
  OracleComp.iterate k (fun u => getR u <$> ProbOracleComp.query (mkQ u)) w

private theorem not_replyCapOn_of_echo {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {C : Finset (Fin n)} {Z : ℕ → List Bool → ProbOracleComp E Bool} {pad : ℕ}
    (o : iI.Channel × List Bool → StateT Unit PMF (List Bool))
    (hiff : ∀ κ L s0, RepliesFitOn (M κ C) iI iE 0 L o (Z κ []) s0 () → 2 ^ (κ + 1) + pad ≤ L) :
    ¬ ReplyCapOn M iI iE C Z := by
  rintro ⟨cap, hcap, hfit⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d
    (by norm_num : (1 : ℝ) < 2)).exists
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  have hlt : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR
  have h2 : 2 ^ κ < 2 ^ (κ + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self κ)
  obtain ⟨s0, hs0⟩ := (M κ C).init.eval.support_nonempty
  have hge := hiff κ (cap ⟨κ, 0, []⟩) s0 (hfit ⟨κ, 0, []⟩ Unit o () s0 hs0)
  omega

private theorem not_replyBounded_of_double {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (s0 : (M 0 ∅).State) (mkQ : List Bool → ιE) (rep : ∀ w, E (mkQ w))
    (hrun : ∀ w, ((M 0 ∅).handle (mkQ w)).run s0 = pure (rep w, s0))
    (hlen : ∀ w, w.length ≤ (iE.reply (mkQ w) (rep w)).length) :
    ¬ Machine.IsReplyBounded M iI iE := by
  rintro ⟨bd, _, hle⟩
  let w := List.replicate (bd ⟨0, 0, ∅⟩ + 1) false
  have hm : (rep w, s0) ∈ OracleComp.support
      (ProbOracleComp.lowerWith iI 0 (((M 0 ∅).handle (mkQ w)).run s0)) := by
    rw [hrun w, ProbOracleComp.lowerWith_pure]
    simp [OracleComp.support]
  have h := (hlen w).trans (hle ⟨0, 0, ∅⟩ (mkQ w) s0 (rep w, s0) hm)
  simp only [w, List.length_replicate] at h
  omega

private theorem repliesFitOn_echoLoop_iff {ιI ιE State : Type} {I : ιI → Type} {E : ιE → Type}
    {M : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L pad : ℕ}
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (mkQ : List Bool → ιE) (getR : ∀ w, E (mkQ w) → List Bool) (rep : ∀ w, E (mkQ w))
    (s0 : M.State) (sO : State)
    (hrun : ∀ u, (M.handle (mkQ u)).run s0 = pure (rep u, s0))
    (hget : ∀ u, getR u (rep u) = u ++ u)
    (hlen : ∀ u, (iE.reply (mkQ u) (rep u)).length = 2 * u.length + pad) :
    ∀ (k : ℕ) (w : List Bool),
      RepliesFitOn M iI iE b L oracle (echoLoop mkQ getR (k + 1) w >>= fun _ => pure true) s0 sO ↔
        2 ^ (k + 1) * w.length + pad ≤ L := by
  have hq : ∀ (u : List Bool) (cont : E (mkQ u) → ProbOracleComp E Bool),
      RepliesFitOn M iI iE b L oracle (ProbOracleComp.query (mkQ u) >>= cont) s0 sO ↔
        2 * u.length + pad ≤ L ∧
          RepliesFitOn M iI iE b L oracle (cont (rep u)) s0 sO := fun u cont => by
    have hsupp : ∀ x, x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((M.handle (mkQ u)).run s0)) sO).support ↔
        x = ((rep u, s0), sO) := fun x => by
      rw [hrun u, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff]
    refine ⟨fun h => ?_, fun ⟨hl, hc⟩ => .query
      (fun x hx => ((hsupp x).mp hx).symm ▸ (hlen u).le.trans hl)
      (fun x hx => ((hsupp x).mp hx).symm ▸ hc)⟩
    generalize hp : (ProbOracleComp.query (mkQ u) >>= cont) = prog at h
    cases h with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      exact ⟨(hlen u).symm.le.trans (fits _ ((hsupp _).mpr rfl)), next _ ((hsupp _).mpr rfl)⟩
  intro k
  induction k with
  | zero =>
    intro w
    simp only [echoLoop, OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind, bind_map_left]
    exact (hq w _).trans ⟨And.left, fun h => ⟨h, .pure true s0 sO⟩⟩
  | succ k ih =>
    intro w
    have hstep : echoLoop mkQ getR (k + 2) w >>= (fun _ => pure true) =
        ProbOracleComp.query (mkQ w) >>= fun r =>
          echoLoop mkQ getR (k + 1) (getR w r) >>= fun _ => pure true := by
      simp only [echoLoop, OracleComp.iterate_succ_bind (k + 1), bind_assoc, bind_map_left]
    rw [hstep, hq w, hget w, ih (w ++ w), List.length_append, ← two_mul, ← Nat.mul_assoc,
      ← Nat.pow_succ]
    have h2 : 2 * w.length ≤ 2 ^ (k + 2) * w.length :=
      Nat.mul_le_mul_right _ (by
        have := Nat.one_le_two_pow (n := k + 1)
        rw [Nat.pow_succ]
        omega)
    exact ⟨And.right, fun h => ⟨(Nat.add_le_add_right h2 pad).trans h, h⟩⟩

private theorem isOraclePPTOn_echoEnv {ι : Type} {E : ι → Type}
    (iE : WordInterface E) (op : iE.Channel) (mkQ : List Bool → ι)
    (getR : ∀ w, E (mkQ w) → List Bool) (reqW decW : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqW encBits encBits)
    (hdec : ComputableInPolyTime decW encBits encBits) (hdecLen : ∀ w, (decW w).length ≤ w.length)
    (hch : ∀ u, iE.channel (mkQ u) = op) (hreqEq : ∀ u, iE.request (mkQ u) = reqW u)
    (hdecEq : ∀ u w, getR u (iE.decodeReply (mkQ u) w) = decW w) :
    IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iE e.replyBound
        (echoLoop mkQ getR (e.secParam + 1) [false] >>= fun _ => pure true) := by
  let step (e : EnvParam) (u : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    decW <$> (List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool) (op, reqW u))
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hstep : IsOraclePPTOn (encProd encEnvParam encBits) encBits (fun p => step p.1 p.2) :=
    (IsOraclePPTOn.query_take op (hreq.comp (.snd encEnvParam encBits))
      (hlim.comp (.fst encEnvParam encBits))).map hdec
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (initial := fun _ => [false])
    (step := step) (by realize_ppt : ComputableInPolyTime (fun e : EnvParam => e.secParam + 1)
      encEnvParam encUnary) (.const [false]) hstep hlim.polyBounded fun e _ _ hnxt => by
    supp_cases hnxt [step] with ⟨_, ⟨w, _, rfl⟩, rfl⟩
    exact ((hdecLen _).trans (List.length_take_le e.replyBound w)).trans (Nat.le_add_left _ _)
  refine (hloop.map (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true)).of_eq
    fun e => ?_
  have hit : OracleComp.iterate (e.secParam + 1) (step e) [false] =
      ProbOracleComp.lowerWith iE e.replyBound (echoLoop mkQ getR (e.secParam + 1) [false]) := by
    simp only [echoLoop, ProbOracleComp.lowerWith, ProbOracleComp.simulate,
      OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
    refine congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [false]) (funext fun u => ?_)
    change step e u = ProbOracleComp.lowerWith iE e.replyBound
      (getR u <$> ProbOracleComp.query (mkQ u))
    simp only [step, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map, hch u, hreqEq u]
    exact congrArg (· <$> _) (funext fun w => (hdecEq u (List.take e.replyBound w)).symm)
  rw [hit, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, map_eq_bind_pure_comp,
    Function.comp_def]

private def statelessProto {n : ℕ} {ιI In Out NQ NR : Type} (I : ιI → Type) (f : NQ → NR) :
    ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NQ NR) :=
  fun _ _ => { State := PUnit, init := pure PUnit.unit, handle := fun q _ => match q with
    | .inl _ => pure (none, PUnit.unit)
    | .inr x => pure (f x, PUnit.unit) }

private theorem isPPT_statelessProto {n : ℕ} {ιI In Out NQ NR : Type} {I : ιI → Type}
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (f : NQ → NR) (fw : List Bool → List Bool) (hfw : ComputableInPolyTime fw encBits encBits)
    (hfeq : ∀ w, net.reply (f (net.queryDecoder.decode w)) = fw w) :
    Machine.IsPPTFamily (statelessProto (n := n) I f) iI (WordInterface.protocol party net) := by
  let iE := WordInterface.protocol party net
  let br : iE.Channel → WordCodec.Call n iE.Channel → List Bool × List Bool
    | .inl (), _ => (party.reply none, [])
    | .inr (), c => (fw c.request.payload, [])
  have := WordCodec.call_pay_pt (n := n) (ch := iE.Channel)
  have hf : ComputableInPolyTime (fun c : WordCodec.Call n iE.Channel => br c.request.channel c)
      (WordCodec.callEnc n) (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite iE.Channel)
      (tag := fun c : WordCodec.Call n iE.Channel => c.request.channel) (branch := br)
      WordCodec.call_ch_pt fun ch => by
        rcases ch with ⟨⟩ | ⟨⟩
        · exact .const (party.reply none, [])
        · change ComputableInPolyTime
            (fun c : WordCodec.Call n iE.Channel => (fw c.request.payload, ([] : List Bool)))
            (WordCodec.callEnc n) (encProd encBits encBits)
          realize_ppt
  refine ⟨{ codec := fun _ _ => punitWordCodec
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            normalize := by realize_ppt [punitWordCodec]
            growth := fun _ _ => 0, growth_poly := .const 0
            handle := ((hf.comp (WordCodec.callEnc_of_handler n)).isOraclePPTOn).of_eq
              fun ⟨_, ⟨ch, w⟩, _⟩ => ?_
            preserve := fun _ _ _ _ hr => by
              obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
              exact le_rfl }⟩
  rcases ch with ⟨⟩ | ⟨⟩
  · rfl
  · change pure (fw w, []) = pure (net.reply (f (net.queryDecoder.decode w)), [])
    rw [hfeq w]

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (sub : WordPort (Fin n × SubIn) (Option SubOut))
  (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)

/-- Sharp `AdversaryCap` echo-doubling separation (`#10521`): for every `m, n` (including `m = 0`),
a `SteadyAdversaryAdmissible` non-reply-bounded `A` and strict-PPT `Z` pass `Profile.all` with exact
threshold `2 ^ (κ + 1) ≤ L`, yet fail `AdversaryCap` and both `execCut` profiles. -/
theorem multiCompose_adversaryCap_echoDoubling_separation (subNet : WordPort NQ NR)
    (σ : Fin m → Protocol n SubIn SubOut NQ NR) (C : Finset (Fin n)) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let net := multiOuterNetPort party raw sub subNet m
    ∃ (A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
        (NetR ⊕ RoutedNetR SubOut NR) (List Bool) (List Bool))
      (Z : Environment n In Out (List Bool) (List Bool)),
      (multiComposeExecCutSource party raw sub subNet bits ρ σ).Eligible bits A ∧
      SteadyAdversaryAdmissible net bits A ∧
      ¬ Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net bits) ∧
      (Profile.all net).Tests party bits A C Z ∧
      (∀ κ b L (State : Type)
        (o : (WordInterface.exec party net).Channel × List Bool → StateT State PMF (List Bool))
        (sO : State) (s0 : (A κ C).State),
        RepliesFitOn (liftAdversary (A κ C)) (WordInterface.exec party net)
          (WordInterface.exec party bits) b L o (Z κ []) s0 sO ↔ 2 ^ (κ + 1) ≤ L) ∧
      ¬ AdversaryCap party net bits A C Z ∧
      ¬ (multiComposeExecCutTarget party raw sub subNet bits ρ σ).Tests party bits A C Z ∧
      ¬ (multiComposeExecCutSource party raw sub subNet bits ρ σ).Tests party bits A C Z := by
  intro bits net
  let A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) (List Bool) (List Bool) :=
    fun _ _ => ⟨Unit, pure (), fun w _ => pure (w ++ w, ())⟩
  let Z : Environment n In Out (List Bool) (List Bool) :=
    fun κ _ => echoLoop Sum.inr (fun _ r => r) (κ + 1) [false] >>= fun _ => pure true
  have hAst : SteadyAdversaryAdmissible net bits A :=
    SteadyAdversaryAdmissible.of_decoder Decoder.unit (.const ())
      ((by realize_ppt [bits, WordPort.ofDecoder] :
        ComputableInPolyTime (fun x : (PPTParam n × Unit) × List Bool => (x.2 ++ x.2, ()))
          (encProd (encProd (encPPTParam n) encUnit) bits.query)
          (encProd bits.reply encUnit)).isOraclePPTOn.of_eq fun _ => rfl)
      0 0 (fun _ _ _ _ y hy => by
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact Nat.le_add_right _ _) (fun _ _ _ _ => .pure _ _)
  have hZ : Z.IsPPT party bits :=
    isOraclePPTOn_echoEnv (WordInterface.exec party bits) (.inr ()) Sum.inr (fun _ r => r) id id
      .id' .id' (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  have hiff : ∀ κ b L (State : Type) o (sO : State) (s0 : (A κ C).State),
      RepliesFitOn (liftAdversary (A κ C)) (WordInterface.exec party net)
        (WordInterface.exec party bits) b L o (Z κ []) s0 sO ↔ 2 ^ (κ + 1) ≤ L := by
    intro κ b L _ o sO ⟨⟩
    simpa only [List.length_singleton, Nat.mul_one, Nat.add_zero] using
      repliesFitOn_echoLoop_iff (M := liftAdversary (A κ C)) (pad := 0) o Sum.inr
        (fun _ r => r) (fun u => u ++ u) () sO
        (fun u => Machine.liftRightProgram_pure (partySpec n In Out) (u ++ u, ()))
        (fun _ => rfl) (fun u => by
          change (u ++ u).length = 2 * u.length + 0
          simp only [List.length_append, two_mul, Nat.add_zero]) κ [false]
  have hnotCap : ¬ AdversaryCap party net bits A C Z :=
    not_replyCapOn_of_echo (pad := 0) (fun _ _ => PMF.pure ([], ())) fun κ L s0 h =>
      (hiff κ 0 L Unit _ () s0).mp h
  have hnotRB : ¬ Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net bits) :=
    not_replyBounded_of_double () id (fun w => w ++ w) (fun _ => rfl) fun w => by
      change w.length ≤ (w ++ w).length
      simp
  obtain ⟨cA, _⟩ := hAst.steady
  exact ⟨A, Z, ⟨⟨cA⟩, hAst.requestCostBounded⟩, hAst, hnotRB, ⟨hZ, trivial⟩, hiff, hnotCap,
    fun ⟨_, hA, _⟩ => hnotCap hA, fun ⟨_, hA, _⟩ => hnotCap hA⟩

variable (σb : Fin m → Protocol n SubIn SubOut (List Bool) (List Bool)) (j₀ : Fin m)
  (C : Finset (Fin n))

private theorem corruptRouter_composeFamily_echo_sub
    (hσ : σb j₀ = statelessProto OracleSpec.empty fun w => w ++ w) (κ : ℕ) (u : List Bool)
    (sρ : (ρ κ C).State) (sσ : ∀ j : Fin m, (σb j κ C).State) :
    ((corruptRouter C (composeFamily ρ σb κ C)).handle (.inr (.inr (.sub j₀ (.inr u))))).run
      (sρ, sσ) = pure (.inr (.inr (.inr (u ++ u))), (sρ, sσ)) := by
  have hsub : ∀ t : (σb j₀ κ C).State,
      ((corruptRouter C (σb j₀ κ C)).handle (.inr (.inr u))).run t = pure (.inr (u ++ u), t) := by
    rw [hσ]
    exact fun ⟨⟩ => rfl
  refine (StateT.run_map Sum.inr
    ((composeFamily ρ σb κ C).handle (.inr (.sub j₀ (.inr u)))) (sρ, sσ)).trans
    ((congrArg (_ <$> ·) (pkgComposeHetFamily_handle_sub_run
      (multiReplyPkg m SubOut (List Bool)) ρ σb κ C j₀ (.inr u) sρ sσ)).trans ?_)
  refine (congrArg (fun t => _ <$> (_ <$> t)) (hsub (sσ j₀))).trans
    ((congrArg (_ <$> ·) (map_pure _ _)).trans ((map_pure _ _).trans ?_))
  let r : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut (List Bool)) := .inr (.inr (.inr (u ++ u)))
  exact congrArg (fun f => (pure (r, (sρ, f)) : ProbOracleComp OracleSpec.empty _))
    (Function.update_eq_self j₀ sσ)

/-- Sharp `ProtocolCap` echo-doubling separation (`#10521`): a strict-PPT non-reply-bounded slot
`j₀` passes `Profile.withAdversaryCap` with exact threshold `2 ^ (κ + 1) + 3 ≤ L`, yet fails
`ProtocolCap`, `Machine.IsReplyBounded`, `multiComposeExecCutTarget`, and reflexive `Witness`. -/
theorem multiCompose_protocolCap_echoDoubling_separation :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let ctrl := multiOuterNetPort party raw sub bits m
    ∃ (πe : Protocol n SubIn SubOut (List Bool) (List Bool))
      (Z : Environment n In Out
        (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn (List Bool))))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut (List Bool)))),
      let σ' := Function.update σb j₀ πe
      πe.IsPPT sub bits ∧
      ¬ Machine.IsReplyBounded πe WordInterface.empty (WordInterface.protocol sub bits) ∧
      ((Profile.all ctrl).withAdversaryCap party ctrl).Tests party ctrl (dummyAdversary n _ _) C Z ∧
      (∀ κ b L (State : Type)
        (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
        (s0 : (corruptRouter C (composeFamily ρ σ' κ C)).State),
        RepliesFitOn (corruptRouter C (composeFamily ρ σ' κ C)) WordInterface.empty
          (WordInterface.exec party ctrl) b L o
          (absorbAdversary C (dummyAdversary n _ _) Z κ []) s0 sO ↔ 2 ^ (κ + 1) + 3 ≤ L) ∧
      ¬ ProtocolCap party (WordPort.multiNet m raw (WordPort.sum sub bits))
        (composeFamily ρ σ') (dummyAdversary n _ _) C Z ∧
      ¬ Machine.IsReplyBounded (composeFamily ρ σ') WordInterface.empty
        (WordInterface.protocol party (WordPort.multiNet m raw (WordPort.sum sub bits))) ∧
      ¬ (multiComposeExecCutTarget party raw sub bits ctrl ρ σ').Tests
        party ctrl (dummyAdversary n _ _) C Z ∧
      ¬ Witness party ctrl ((Profile.all ctrl).withAdversaryCap party ctrl)
        (multiComposeExecCutTarget party raw sub bits ctrl ρ σ') (composeFamily ρ σ')
        (composeFamily ρ σ') (dummyAdversary n _ _) (dummyAdversary n _ _) := by
  intro bits ctrl
  let πe : Protocol n SubIn SubOut (List Bool) (List Bool) :=
    statelessProto OracleSpec.empty fun w => w ++ w
  let mkQ (u : List Bool) : (Fin n × In) ⊕
      RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn (List Bool))) :=
    .inr (.inr (.sub j₀ (.inr u)))
  let getR : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut (List Bool)) → List Bool
    | .inr (.inr (.inr v)) => v | _ => []
  let decW (w : List Bool) : List Bool :=
    if w.headD false && w.tail.headD false && w.tail.tail.headD false then w.tail.tail.tail else []
  let Z : Environment n In Out _ _ :=
    fun κ _ => echoLoop mkQ (fun _ r => getR r) (κ + 1) [false] >>= fun _ => pure true
  have htag : ComputableInPolyTime (fun _ : List Bool => delimit (encFinEnum (Fin m) j₀))
      encBits encBits := .const _
  have hZ : Z.IsPPT party ctrl :=
    isOraclePPTOn_echoEnv (WordInterface.exec party ctrl) (.inr ()) mkQ (fun _ r => getR r)
      (fun u => true :: true :: (delimit (encFinEnum (Fin m) j₀) ++ (true :: u))) decW
      (by realize_ppt) (by realize_ppt [decW]) (fun w => by
        dsimp only [decW]
        split_ifs <;> simp only [List.length_tail, List.length_nil] <;> omega)
      (fun _ => rfl) (fun _ => rfl)
      (fun _ w => by rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> rfl)
  let σ' := Function.update σb j₀ πe
  have hiff : ∀ κ b L (State : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
      (s0 : (corruptRouter C (composeFamily ρ σ' κ C)).State),
      RepliesFitOn (corruptRouter C (composeFamily ρ σ' κ C)) WordInterface.empty
        (WordInterface.exec party ctrl) b L o
        (absorbAdversary C (dummyAdversary n _ _) Z κ []) s0 sO ↔ 2 ^ (κ + 1) + 3 ≤ L := by
    intro κ b L _ o sO ⟨sρ, sσ⟩
    rw [absorbAdversary_dummy]
    simpa only [List.length_singleton, Nat.mul_one] using
      repliesFitOn_echoLoop_iff (M := corruptRouter C (composeFamily ρ σ' κ C))
        (iE := WordInterface.exec party ctrl) (pad := 3) o mkQ (fun _ r => getR r)
        (fun u => Sum.inr (Sum.inr (Sum.inr (u ++ u)))) (sρ, sσ) sO
        (fun u => corruptRouter_composeFamily_echo_sub ρ σ' j₀ C (Function.update_self j₀ _ σb)
          κ u sρ sσ) (fun _ => rfl) (fun u => by
          change (true :: true :: true :: (u ++ u)).length = 2 * u.length + 3
          simp only [List.length_cons, List.length_append, two_mul]) κ [false]
  have hnotP : ¬ ProtocolCap party (WordPort.multiNet m raw (WordPort.sum sub bits))
      (composeFamily ρ σ') (dummyAdversary n _ _) C Z :=
    not_replyCapOn_of_echo (pad := 3) (fun cw _ => cw.1.elim) fun κ L s0 h =>
      (hiff κ 0 L Unit _ () s0).mp h
  have hZok : ((Profile.all ctrl).withAdversaryCap party ctrl).Tests
      party ctrl (dummyAdversary n _ _) C Z := ⟨hZ, trivial, adversaryCap_dummy party ctrl C Z⟩
  exact ⟨πe, Z, isPPT_statelessProto WordInterface.empty sub bits _ (fun w => w ++ w)
      (by realize_ppt) (fun _ => rfl),
    not_replyBounded_of_double PUnit.unit Sum.inr (fun w => w ++ w) (fun _ => rfl) fun w =>
      (List.length_append (as := w) (bs := w)).symm ▸ Nat.le_add_right _ _,
    hZok, hiff, hnotP, fun hR => hnotP (ReplyCap.of_global _ C hR.routeCorrupt),
    fun ⟨_, _, hP⟩ => hnotP hP, fun w => hnotP (w.carry C Z hZok).2.2⟩

end Separations

/-! ### Inline boundary, non-vacuity, and separation witnesses -/

section Examples

private theorem askOnceEnv_isPPT_local {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (askOnceEnv (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT unitPartyPort adv := by
  let iface := WordInterface.exec unitPartyPort adv
  have hcall := iface.isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ : EnvParam => (Sum.inl ((0 : Fin 1), ()) : (Fin 1 × Unit) ⊕ AdvQ))
    (limit := fun e : EnvParam => e.replyBound) (.const (Sum.inl ())) (.const _) (by realize_ppt)
  have hdec : ComputableInPolyTime
      (fun w : List Bool => (unitPartyPort.replyDecoder.decode w).getD false) encBits encBool :=
    (ComputableInPolyTime.optionGetDWithInput .id' (.const false)).comp
      unitPartyPort.replyDecoder.computableInPolyTime
  refine (hcall.map hdec).of_eq fun e => ?_
  simp only [askOnceEnv, map_eq_bind_pure_comp, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_pure, bind_assoc, pure_bind, Function.comp_def]
  refine congrArg (ProbOracleComp.lowerWith iface e.replyBound
    (ProbOracleComp.query (Sum.inl ((0 : Fin 1), ()))) >>= ·) (funext fun x => ?_)
  exact congrArg (fun o : Option Bool => (pure (o.getD false) : FunctionOracleComp _ Bool))
    (unitPartyPort.replyDecoder.decode_enc x)

/-- `m = 0` boundary: `BoundedEmulation` and closed `IsPPT encBool` hold while `AdversaryCap` fails
at `2 ^ (κ + 1) - 1` with `ProtocolCap` intact. -/
private example (κ : ℕ) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let net := multiOuterNetPort unitPartyPort uP unitPartyPort bits 0
    let ρ0 : MultiHybridProtocol 0 1 Unit Bool Unit Unit Unit Bool :=
      statelessProto (multiPartySpec 0 1 Unit Bool) fun _ => ()
    let π0 : Fin 0 → Protocol 1 Unit Bool (List Bool) (List Bool) := Fin.elim0
    let φ0 : Fin 0 → Protocol 1 Unit Bool Unit Unit := Fin.elim0
    BoundedEmulation unitPartyPort bits (WordPort.multiNet 0 uP (unitPartyPort.sum bits))
      (WordPort.multiNet 0 uP (unitPartyPort.sum uP))
      (composeFamily ρ0 π0) (composeFamily ρ0 φ0) ∧
    IsPPT encBool (fun k z =>
      exec (composeFamily ρ0 π0) (dummyAdversary 1 _ _) ∅ askOnceEnv k z) ∧
    ∃ A Z, A.IsPPT net bits ∧ (Profile.all net).Tests unitPartyPort bits A ∅ Z ∧
      ProtocolCap unitPartyPort (WordPort.multiNet 0 uP (unitPartyPort.sum bits))
        (composeFamily ρ0 π0) A ∅ Z ∧
      ¬ AdversaryCap unitPartyPort net bits A ∅ Z ∧
      ∀ s0, ¬ RepliesFitOn (liftAdversary (A κ ∅)) (WordInterface.exec unitPartyPort net)
        (WordInterface.exec unitPartyPort bits) 0 (2 ^ (κ + 1) - 1)
        (fun _ _ => PMF.pure ([], ())) (Z κ []) s0 () := by
  intro uP bits net ρ0 π0 φ0
  have hidx := WordPort.computable_partyIndex (n := 1) unitBoolPort
  have hρP : ρ0.IsPPT unitPartyPort uP (fun _ => unitPartyPort) :=
    isPPT_statelessProto (hetMultiPartyInterface fun _ : Fin 0 => unitPartyPort) unitPartyPort uP
      (fun _ => ()) (fun _ => []) (.const []) fun _ => rfl
  have hρR := Machine.isReplyBounded_protocol_of_finite ρ0
    (hetMultiPartyInterface fun _ : Fin 0 => unitPartyPort) unitPartyPort uP
  obtain ⟨A, Z, hA, _, _, hZ, hiff, hnotA, _, _⟩ :=
    multiCompose_adversaryCap_echoDoubling_separation unitPartyPort uP unitPartyPort ρ0 bits π0 ∅
  refine ⟨composeFamily_zero_boundedEmulation hidx bits uP bits π0 φ0 hρP hρR,
    isPPT_exec_composeFamily_of_replyBounded hidx hidx hρP hρR (fun j => j.elim0)
      (fun j => j.elim0) (Adversary.isPPT_dummyAdversary 1 net) (askOnceEnv_isPPT_local net)
      (adversaryCap_dummy unitPartyPort net ∅ _),
    A, Z, hA.1, hZ, protocolCap_composeFamily_of_replyBounded (σ := π0) (subNet := bits) hρR
      (fun j => j.elim0) A ∅ Z, hnotA, fun s0 hf => ?_⟩
  have hle := (hiff κ 0 (2 ^ (κ + 1) - 1) Unit _ () s0).mp hf
  have hpos : 1 ≤ 2 ^ (κ + 1) := Nat.one_le_two_pow
  omega

/-- Concrete `RuntimeBudget` non-vacuity and sharp `m * ε` factor refutation on `orMultiHybrid`. -/
private example (m : ℕ) {c : ℝ≥0} (hc : c < m) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let ctrl := multiOuterNetPort unitPartyPort uP unitPartyPort uP m
    ∃ (L : ℕ) (nc : ℕ → ℕ),
      let src := multiComposeExecCutRuntimeSource unitPartyPort uP unitPartyPort uP ctrl
        (orMultiHybrid m) (fun _ => bernInitProto L) (fun _ => 1) nc nc
      let tgt := multiComposeExecCutRuntimeTarget unitPartyPort uP unitPartyPort uP ctrl
        (orMultiHybrid m) (fun _ => falseInitProto)
        (fun _ => ucCompSimBound (ucMultiSimBound m 1) 1) nc
      ConcreteEmulates src tgt (composeMulti (orMultiHybrid m) (bernInitProto L))
        (composeMulti (orMultiHybrid m) falseInitProto) (fun _ b => b)
        (fun _ _ => (m : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
      ∀ S, ¬ ConcreteWitness src tgt (composeMulti (orMultiHybrid m) (bernInitProto L))
        (composeMulti (orMultiHybrid m) falseInitProto) (dummyAdversary 1 _ _) S
        (fun _ b => b) (fun _ _ => c * ((1 : ℝ≥0) / 2 ^ L)) := by
  intro uP ctrl
  obtain ⟨L, hL⟩ := NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow hc
  have hρR := Machine.isReplyBounded_protocol_of_finite (orMultiHybrid m)
    (hetMultiPartyInterface fun _ : Fin m => unitPartyPort) unitPartyPort uP
  have hπR := Machine.isReplyBounded_protocol_of_finite (bernInitProto (In := Unit) (NQ := Unit) L)
    WordInterface.empty unitPartyPort uP
  have hφR := Machine.isReplyBounded_protocol_of_finite (falseInitProto (In := Unit) (NQ := Unit))
    WordInterface.empty unitPartyPort uP
  have hDB : ∀ κ C, (dummyAdversary 1 (RoutedNetQ 1 Unit Unit)
      (RoutedNetR Bool Unit) κ C).IsBounded 1 := fun κ C => by
    simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 1 _ _ κ C
  obtain ⟨nc, hncP, hW⟩ := composeFamily_execCut_concreteWitness_runtime
    hρR (fun _ => hπR) (fun _ => hφR) (fun _ => Adversary.isPPT_dummyAdversary 1 _)
    (fun _ => Machine.isReplyBounded_id _) (orMultiHybrid_isBounded m)
    (fun _ => bernInitProto_isBounded L) (fun _ => falseInitProto_isBounded) (fun _ => hDB)
    (fun _ => bernInitProto_dummy_indistinguishableWithin L)
  refine ⟨L, nc, fun A hA => ⟨compSim (multiHybridSim fun _ => dummyAdversary 1 _ _) A, ?_⟩,
    fun S => ?_⟩
  · simpa only [composeMulti, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      hW ctrl (fun _ => 1) nc (fun _ => le_rfl) A hA
  · obtain ⟨bd, _, hcap, hrun⟩ := exists_polyRuntimeSchedule (askOnceEnv_isPPT_local ctrl)
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn nc hncP
    refine ConcreteWitness.not_of_lt 0 (bd 0) ∅ askOnceEnv (fun _ => pure [])
      ⟨⟨adversaryCap_dummy unitPartyPort ctrl ∅ _,
        protocolCap_composeFamily_of_replyBounded hρR (fun _ => hπR) _ ∅ _⟩, hcap 0, hrun 0⟩ ?_
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact lt_of_lt_of_eq hL (advantage_composeMulti_bernInit_eq m L S 0).symm

/-- Broken-protocol refutation (`m = 1`): `multiComposeExecCutSource` separates `bernInitProto 0`
from `falseInitProto`, and at `m = 2` (any `C`) slot-1 `ProtocolCap` fails at `2 ^ (κ + 1) + 2`. -/
private example (C : Finset (Fin 1)) (κ : ℕ) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let c1 := multiOuterNetPort unitPartyPort uP unitPartyPort uP 1
    let c2 := multiOuterNetPort unitPartyPort uP unitPartyPort bits 2
    let σ2 : Fin 2 → Protocol 1 Unit Bool (List Bool) (List Bool) :=
      fun _ => statelessProto OracleSpec.empty fun _ => []
    ¬ EmulatesOn unitPartyPort c1
      (multiComposeExecCutSource unitPartyPort uP unitPartyPort uP c1
        (orMultiHybrid 1) (fun _ => bernInitProto 0))
      (multiComposeExecCutTarget unitPartyPort uP unitPartyPort uP c1
        (orMultiHybrid 1) (fun _ => falseInitProto))
      (composeMulti (orMultiHybrid 1) (bernInitProto 0))
      (composeMulti (orMultiHybrid 1) falseInitProto) ∧
    ∃ πe Z, πe.IsPPT unitPartyPort bits ∧
      ((Profile.all c2).withAdversaryCap unitPartyPort c2).Tests
        unitPartyPort c2 (dummyAdversary 1 _ _) C Z ∧
      ∀ s0, ¬ RepliesFitOn
        (corruptRouter C (composeFamily (orMultiHybrid 2) (Function.update σ2 1 πe) κ C))
        WordInterface.empty (WordInterface.exec unitPartyPort c2) 0 (2 ^ (κ + 1) + 2)
        (fun cw _ => cw.1.elim) (absorbAdversary C (dummyAdversary 1 _ _) Z κ []) s0 () := by
  intro uP bits c1 c2 σ2
  refine ⟨fun hEm => ?_, ?_⟩
  · obtain ⟨S, w⟩ := hEm (dummyAdversary 1 _ _)
      (multiComposeExecCutSource_eligible_dummy unitPartyPort uP unitPartyPort uP _ _)
    have hρR := Machine.isReplyBounded_protocol_of_finite (orMultiHybrid 1)
      (hetMultiPartyInterface fun _ : Fin 1 => unitPartyPort) unitPartyPort uP
    have hπR := Machine.isReplyBounded_protocol_of_finite
      (bernInitProto (In := Unit) (NQ := Unit) 0) WordInterface.empty unitPartyPort uP
    have hneg := w.close ∅ askOnceEnv ⟨askOnceEnv_isPPT_local c1,
      adversaryCap_dummy unitPartyPort c1 ∅ _,
      protocolCap_composeFamily_of_replyBounded hρR (fun _ => hπR) _ ∅ _⟩
      (fun _ => pure []) (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    have h1 : ∀ k, Game.advantage
        (sampled (exec (composeMulti (orMultiHybrid 1) (bernInitProto 0))
          (dummyAdversary 1 _ _) ∅ askOnceEnv) (fun _ => pure []) k)
        (sampled (exec (composeMulti (orMultiHybrid 1) falseInitProto)
          S ∅ askOnceEnv) (fun _ => pure []) k) = 1 := fun k => by
      simpa [sampled, ucDummyGame, ucGame] using advantage_composeMulti_bernInit_eq 1 0 S k
    exact not_negligible_const one_ne_zero (by simpa only [h1] using hneg)
  · obtain ⟨πe, Z, hπe, _, hZok, hiff, _, _, _, _⟩ :=
      multiCompose_protocolCap_echoDoubling_separation
        unitPartyPort uP unitPartyPort (orMultiHybrid 2) σ2 1 C
    exact ⟨πe, Z, hπe, hZok, fun s0 hf => by
      have := (hiff κ 0 (2 ^ (κ + 1) + 2) Unit (fun cw _ => cw.1.elim) () s0).mp hf
      omega⟩

end Examples

end Cslib.Crypto.Protocols.UC

end
