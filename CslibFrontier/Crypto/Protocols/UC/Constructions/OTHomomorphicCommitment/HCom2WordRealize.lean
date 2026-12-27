/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.PairSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.SwapTransport
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Uniform Strict-PPT Two-Session Realization of Bidirectional Homomorphic Commitment

Lifts any pair `(P 0, P 1)` of dummy-adversary uniform strict-PPT realizations of the two
directional commitment functionalities `(fHComWord 0 cap, fHComWord 1 cap)` (`HCom2.Core`) and any
single directional realization `(π₀, S₀)` of `fHComWord 0 cap` (via `HCom2.SwapTransport`) into a
realization of `fHCom2Word cap` composed through `hCom2Hybrid` (#1212, #5293, #10521, #11047).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (`Computational`, `PPT`, `RuntimeConcrete`) with zero computational hardness
assumptions (no equivalence with interactive Turing machine UC [Canetti2020] is claimed):

* `hCom2CostBoundedSource subNet` restricts `Computational.Profile.all` to strict-PPT environments
  carrying a polynomial-time computable `OracleComp.IsCostBounded` request-cost bound. This bounds
  the replies truncated inside each single-session hop without `IsReplyBounded` hypotheses on `P 1`
  or `execMachine (fHComWord 0 cap).toProtocol (S 0)`.
* `hCom2Target` is uncapped `Computational.Profile.all hCom2IdealNetPort` (#10521).
* All three witnesses are for the dummy adversary. They require strict PPT of `P 1` (or `π₀`) and
  `SteadyAdversaryAdmissible` of `S 0` (or `S₀`, #5293). The source adversary predicates of the
  per-session witnesses are arbitrary.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hCom2CostBoundedSource`: cost-bounded uniform strict-PPT source
  profile for two-session `hCom2Hybrid` compositions over `hCom2RealNetPortOf subNet`.

## Main results

* `Cslib.Crypto.Protocols.UC.hCom2Hybrid_compose_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2Hybrid_compose_fHCom2Word_dummyWitness`: two directional
  realizations compose through `hCom2Hybrid`, into the pair `fHComWord j cap` and into
  `fHCom2Word cap`.
* `Cslib.Crypto.Protocols.UC.hCom2Hybrid_of_hCom0_dummyWitness`: one directional realization and
  its party swap realize `fHCom2Word cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted to this library's static-corruption pull-based word-port framework.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFinDep` and
  `SSP.hybridReductionDep` multi-session hybrid reduction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

section ComposeTwoSessions

open SSP

/-! ### Strict PPT of the single-session hop environments -/

private lemma hybridReductionDep_hCom2_isPPT_of_cost {NQ NR : Type} (subNet : WordPort NQ NR)
    (j₀ : Fin 2) (C : Finset (Fin 2))
    (F : (i : {j : Fin 2 // j ≠ j₀}) → Package OracleSpec.empty
      (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)))
    (hF : ∀ i, (F i).IsPPT WordInterface.empty
      (WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)))
    {Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR))}
    (hZ : Z.IsPPT hcomPartyPort (hCom2RealNetPortOf subNet))
    (hZCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)).requestCost
        (Z κ z) (B (κ, z))) :
    Environment.IsPPT
      (fun κ z =>
        (SSP.hybridReductionDep j₀ fun i => F i κ).link (absorbMultiHybrid C hCom2Hybrid Z κ z))
      hcomPartyPort (hcomPartyPort.sum subNet) := by
  let iSub := WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)
  let iDep := depSessionInterface fun _ : Fin 2 => iSub
  have hAbs := absorbMultiHybrid_hCom2Hybrid_isPPT subNet C Z hZ
  have hHop : Machine.IsPPTFamily (n := 0)
      (fun κ _ => SSP.hybridReductionDep j₀ fun i => F i κ) iSub iDep :=
    SSP.isPPT_hybridReductionDep j₀ (iE := fun _ : Fin 2 => iSub) hF
  obtain ⟨B, hB_pt, hB⟩ := hZCost
  have hCostAbs : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded iDep.requestCost
        (absorbMultiHybrid C hCom2Hybrid Z κ z) (B (κ, z)) :=
    ⟨B, hB_pt, fun κ z => absorbMultiHybrid_hCom2Hybrid_isCostBounded subNet C Z κ z (B (κ, z))
      (hB κ z)⟩
  obtain ⟨cap, hcap, hreach⟩ := hHop.replyCapOn_of_cost (∅ : Finset (Fin 0)) _ hCostAbs
  exact Machine.isOraclePPTOn_lowerWith_link_of_reachable hAbs hHop (∅ : Finset (Fin 0))
    cap hcap hreach

/-! ### Two-session and single-direction composition -/

/-- Uniform strict-PPT adversaries and environments over `hCom2RealNetPortOf subNet`, where each
environment also carries a polynomial-time computable bound on its total request cost. -/
@[expose] noncomputable def hCom2CostBoundedSource {NQ NR : Type} (subNet : WordPort NQ NR) :
    Computational.Profile 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ))
      (Empty ⊕ RoutedNetR HComOutput NR)
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)) :=
  (Computational.Profile.all (hCom2RealNetPortOf subNet)).andTester fun _ _ Z =>
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)).requestCost
        (Z κ z) (B (κ, z))

/-- Intermediate step toward `#1212` (dummy adversary only, `hCom2CostBoundedSource` testers, and
uncapped target, `#10521`): dummy-adversary realizations `P j` of `fHComWord j cap` with simulators
`S j` compose through `hCom2Hybrid`, with simulator `multiHybridSim S`. The hybrid argument runs
session `1` for real and session `0` ideally, which needs `P 1` strict PPT and `S 0`
`SteadyAdversaryAdmissible` (`#5293`). -/
theorem hCom2Hybrid_compose_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {srcAdv₀ srcAdv₁ : ExecAdversary 2 HComInput HComOutput NQ NR
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) → Prop}
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hP1 : (P 1).IsPPT hcomPartyPort subNet)
    (hS0 : SteadyAdversaryAdmissible (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) (S 0))
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₀, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 0) (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) (S 0))
    (h1 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₁, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 1) (fHComWord 1 cap).toProtocol (dummyAdversary 2 _ _) (S 1)) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (Computational.Profile.all hCom2RealNetPort)
      (composeFamily hCom2Hybrid P)
      (composeFamily hCom2Hybrid fun j => (fHComWord j cap).toProtocol)
      (dummyAdversary 2 _ _) (multiHybridSim S) := by
  refine ⟨⟨hCom2_multiHybridSim_isPPT subNet S
    (Fin.forall_fin_two.mpr ⟨h0.eligible.1, h1.eligible.1⟩), trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ => ?_⟩
  let real (j : Fin 2) (κ : ℕ) := corruptRouter C (P j κ C)
  let ideal (j : Fin 2) (κ : ℕ) := execMachine (fHComWord j cap).toProtocol (S j) κ C
  have hsim (j₀ : Fin 2) (i : {j : Fin 2 // j ≠ j₀}) :
      Package.IsPPT (fun κ => Game.hybridFamily (real · κ) (ideal · κ) j₀.val i.val)
        WordInterface.empty (WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)) := by
    obtain ⟨_, _, _, hstep⟩ := fHComWord_stepPolyBounded 0 hcap
    obtain ⟨i, hi⟩ := i
    fin_cases j₀ <;> fin_cases i
    exacts [absurd rfl hi, (hP1.corruptRouter (WordPort.computable_partyIndex hcomIn)).toPackage C,
      (hstep.execMachine_isPPT hS0).toPackage C, absurd rfl hi]
  let hop (j : Fin 2) : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ)
      (RoutedNetR HComOutput NR) := fun κ z =>
    hybridDistinguisherDep (real · κ) (ideal · κ) (absorbMultiHybrid C hCom2Hybrid Z κ z) j
  have hhop (j : Fin 2) : (hop j).IsPPT hcomPartyPort (hcomPartyPort.sum subNet) :=
    hybridReductionDep_hCom2_isPPT_of_cost subNet j C _ (hsim j) hZ.1 hZ.2.2
  have hclose : ∀ j, Computational.Close (exec (P j) (dummyAdversary 2 _ _) C (hop j))
      (exec (fHComWord j cap).toProtocol (S j) C (hop j)) := Fin.forall_fin_two.mpr
    ⟨h0.close C (hop 0) ⟨hhop 0, trivial⟩, h1.close C (hop 1) ⟨hhop 1, trivial⟩⟩
  have hpar := Computational.Close.parFinDep (real := real) (ideal := ideal)
    (A := absorbMultiHybrid C hCom2Hybrid Z) fun j =>
      (Computational.Close.of_eval_eq (y := exec (P j) (dummyAdversary 2 _ _) C (hop j))
        fun κ z => by rw [exec_dummyAdversary]).trans (hclose j)
  exact (Computational.Close.of_eval_eq fun κ z =>
    congrArg _ (exec_composeFamily_dummy hCom2Hybrid P C Z κ z)).trans
    (hpar.trans (Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_composeFamily_multiHybridSim _ _ S C Z κ z).symm))

/-- Intermediate step toward `#1212` (dummy adversary only, `hCom2CostBoundedSource` testers, and
uncapped `hCom2Target`, `#10521`): under the hypotheses of `hCom2Hybrid_compose_dummyWitness`, the
composition `composeFamily hCom2Hybrid P` realizes `(fHCom2Word cap).toProtocol` with simulator
`compSim hCom2Sim (multiHybridSim S)`. -/
theorem hCom2Hybrid_compose_fHCom2Word_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {srcAdv₀ srcAdv₁ : ExecAdversary 2 HComInput HComOutput NQ NR
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) → Prop}
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hP1 : (P 1).IsPPT hcomPartyPort subNet)
    (hS0 : SteadyAdversaryAdmissible (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) (S 0))
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₀, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 0) (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) (S 0))
    (h1 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₁, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 1) (fHComWord 1 cap).toProtocol (dummyAdversary 2 _ _) (S 1)) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (hCom2Target
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
      (composeFamily hCom2Hybrid P) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) (compSim hCom2Sim (multiHybridSim S)) := by
  have w := hCom2Hybrid_compose_dummyWitness subNet hcap P S hP1 hS0 h0 h1
  exact ⟨⟨isPPT_compSim_hCom2Sim w.eligible.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z hZ => (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z =>
      eval_exec_hCom2Word_compSim_eq cap (multiHybridSim S) C Z κ z)⟩

/-- Intermediate step toward `#1212` (dummy adversary only, `hCom2CostBoundedSource` testers, and
uncapped `hCom2Target`, `#10521`): one strict-PPT dummy-adversary realization `π₀` of
`fHComWord 0 cap` with a `SteadyAdversaryAdmissible` simulator `S₀` (`#5293`) realizes
`(fHCom2Word cap).toProtocol`, using `π₀` as session `0` and its party swap `π₀.embedPair 1 0 _` as
session `1`. -/
theorem hCom2Hybrid_of_hCom0_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {srcAdv₀ : ExecAdversary 2 HComInput HComOutput NQ NR
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) → Prop}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (S₀ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hπ₀ : π₀.IsPPT hcomPartyPort subNet)
    (hS₀ : SteadyAdversaryAdmissible (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) S₀)
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₀, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      π₀ (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) S₀) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (hCom2Target
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
      (composeFamily hCom2Hybrid ![π₀, π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)])
      (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _)
      (compSim hCom2Sim
        (multiHybridSim ![S₀, embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀])) :=
  let ⟨cert⟩ := hπ₀
  hCom2Hybrid_compose_fHCom2Word_dummyWitness subNet hcap _ _
    ⟨cert.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)⟩ hS₀ h0
    (hCom0_embedPair_dummyWitness subNet cap π₀ S₀ h0)

end ComposeTwoSessions

end Cslib.Crypto.Protocols.UC

end
