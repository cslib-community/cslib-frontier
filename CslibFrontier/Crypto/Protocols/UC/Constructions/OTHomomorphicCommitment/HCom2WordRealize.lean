/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.PairSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.SwapTransport
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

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

* `hCom2CostBoundedSource subNet` restricts adversaries to strict PPT over `hCom2RealNetPortOf
  subNet` and requires strict-PPT environments `Z` to carry an explicit polynomial-time computable
  `OracleComp.IsCostBounded` request-cost bound `B : ℕ × List Bool → ℕ` over
  `WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)` (needed to bound single-hop
  internal reply truncation across `SSP.hybridReductionDep` without separate `IsReplyBounded`
  hypotheses on `P 1` or `execMachine (fHComWord 0 cap).toProtocol (S 0)`).
* `hCom2Target` is uncapped `Computational.Profile.all hCom2IdealNetPort` (#10521).
* `hCom2Hybrid_compose_dummyWitness`, `hCom2Hybrid_compose_fHCom2Word_dummyWitness`, and
  `hCom2Hybrid_of_hCom0_dummyWitness` require `(P 1).IsPPT` (or `π₀.IsPPT`) and
  `SteadyAdversaryAdmissible` on `S 0` (`S₀`, #5293), and produce `dummyAdversary` witnesses via
  `hCom2PairSim` and `compSim hCom2Sim (hCom2PairSim _)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hCom2CostBoundedSource`: cost-bounded uniform strict-PPT source
  profile for two-session `hCom2Hybrid` compositions over `hCom2RealNetPortOf subNet`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_composeFamily_hCom2PairSim_eq`: exact `0`-error execution
  identity equating `composeFamily hCom2Hybrid (fun j => (fHComWord j cap).toProtocol)` paired
  with `hCom2PairSim S` to `SSP.parFinDep` over `absorbMultiHybrid C hCom2Hybrid`.
* `Cslib.Crypto.Protocols.UC.hCom2Hybrid_compose_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2Hybrid_compose_fHCom2Word_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2Hybrid_of_hCom0_dummyWitness`: arbitrary pair-session and
  single-direction (`embedPair 1 0`) uniform strict-PPT UC lifting into
  `(fHCom2Word cap).toProtocol`.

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
open scoped NNReal

section ComposeTwoSessions

open SSP

/-! ### 1. Exact simulation equivalence for `hCom2PairSim` -/

private abbrev hCom2Wrap (NQ NR : Type) (κ : ℕ) (C : Finset (Fin 2)) :=
  routeCorrupt C (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
    (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C))

private def liftHCom2SubNet {NQ NR α : Type} (j : Fin 2)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α) :
    ProbOracleComp (depSessionSpec fun _ : Fin 2 =>
      execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query ⟨j, Sum.inr q⟩) prog

private def parLiftHCom2Adv {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : Fin 2 → Machine (netSpec (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂))
      (netSpec (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁))) :
    Machine
      (depSessionSpec fun _ : Fin 2 =>
        execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂))
      (depSessionSpec fun _ : Fin 2 =>
        execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁))
    where
  State := (j : Fin 2) → (S j).State
  init := OracleComp.pi fun j => (S j).init
  handle
    | ⟨j, .inl p⟩ => StateT.lift (ProbOracleComp.query
        (spec := depSessionSpec fun _ : Fin 2 =>
          execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂))
        ⟨j, Sum.inl p⟩)
    | ⟨j, .inr q⟩ => fun s =>
        liftHCom2SubNet j ((fun x => (x.1, Function.update s j x.2)) <$> ((S j).handle q).run (s j))

private lemma liftHCom2SubNet_map {NQ NR α β : Type} (j : Fin 2) (f : α → β)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α) :
    liftHCom2SubNet j (f <$> p) = f <$> liftHCom2SubNet j p :=
  ProbOracleComp.simulate_map _ _ _

private lemma liftNet_liftHCom2PairSub {α : Type} (j : Fin 2)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput))) α) :
    liftNet (liftHCom2PairSub j p) =
      ProbOracleComp.simulate
        (fun q => hCom2PairSubReply <$> ProbOracleComp.query
          (spec := protocolSpec 2 HComInput HComOutput
            (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
            (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
          (.inr (.inr (.sub j q)))) p := by
  induction p using OracleComp.induction with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · rw [show OracleComp.query (Sum.inl k) = ProbOracleComp.sample (.unifFin k) from rfl]
      simp only [liftHCom2PairSub, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
      exact bind_congr fun r => ih r
    · rw [show (OracleComp.query (Sum.inr q) : ProbOracleComp _ _) = ProbOracleComp.query q
        from rfl]
      simp only [liftHCom2PairSub, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_map,
        Machine.liftRightProgram_query]
      exact bind_congr fun r => ih r

private lemma hCom2HybridWrap_runFrom_simulate_sub {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 2)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput))) α)
    (s : (hCom2Wrap HComBackdoor (Option HComOutput) κ C).State) :
    (hCom2Wrap HComBackdoor (Option HComOutput) κ C).runFrom (liftNet (liftHCom2PairSub j p)) s =
      (fun x => (x, s)) <$> ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (Sigma.mk j (Sum.inr q))) p := by
  rw [liftNet_liftHCom2PairSub]
  refine Machine.runFrom_simulate_of_forward _ s _ _ (fun q => ?_) p
  rw [Machine.runFrom_map, Machine.runFrom_query,
    hCom2HybridWrap_inr_inr_run (NQ := HComBackdoor) (NR := Option HComOutput) κ C j q s]
  simp only [map_eq_pure_bind]
  rfl

private lemma hCom2PairSim_handle_swap_inl {NQ NR : Type}
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (s : ((hCom2Wrap NQ NR κ C).comp (parLiftHCom2Adv fun j => S j κ C)).State) :
    (((liftAdversary (hCom2PairSim S κ C)).comp
        (hCom2Wrap HComBackdoor (Option HComOutput) κ C)).handle (.inl (i, x))).run (s.2, s.1) =
      (Prod.map _root_.id fun s' => (s'.2, s'.1)) <$>
        (((hCom2Wrap NQ NR κ C).comp
          (parLiftHCom2Adv fun j => S j κ C)).handle (.inl (i, x))).run s := by
  rcases s with ⟨⟨⟩, sS⟩
  let uB : (hCom2Wrap HComBackdoor (Option HComOutput) κ C).State := PUnit.unit
  let uN : (hCom2Wrap NQ NR κ C).State := PUnit.unit
  change Equiv.prodAssoc _ _ _ <$>
      (hCom2Wrap HComBackdoor (Option HComOutput) κ C).runFrom
        (ProbOracleComp.query (.inl (i, x)) >>= fun a => pure (a, sS)) uB =
    (Prod.map _root_.id fun s' => (s'.2, s'.1)) <$>
      (Equiv.prodAssoc _ _ _ <$> (parLiftHCom2Adv fun j => S j κ C).runFrom
        (((hCom2Wrap NQ NR κ C).handle (.inl (i, x))).run uN) sS)
  by_cases hi : i ∈ C
  · have hB : ((hCom2Wrap HComBackdoor (Option HComOutput) κ C).handle (.inl (i, x))).run uB =
        pure (none, uB) := by
      rw [hCom2HybridWrap_inl_run (NQ := HComBackdoor) (NR := Option HComOutput) κ C i x uB,
        ite_eq_left hi]
      rfl
    have hN : ((hCom2Wrap NQ NR κ C).handle (.inl (i, x))).run uN = pure (none, uN) := by
      rw [hCom2HybridWrap_inl_run (NQ := NQ) (NR := NR) κ C i x uN, ite_eq_left hi]
      rfl
    rw [Machine.runFrom_bind, Machine.runFrom_query, hB, hN]
    simp only [pure_bind, Machine.runFrom_pure, Functor.map_map, Equiv.prodAssoc]
    rfl
  · have hB : ((hCom2Wrap HComBackdoor (Option HComOutput) κ C).handle (.inl (i, x))).run uB =
        (fun r => (r, uB)) <$> ProbOracleComp.query
          (spec := depSessionSpec fun _ : Fin 2 =>
            execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComBackdoor)
              (RoutedNetR HComOutput (Option HComOutput)))
          ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩ := by
      rw [hCom2HybridWrap_inl_run (NQ := HComBackdoor) (NR := Option HComOutput) κ C i x uB,
        ite_eq_right hi, map_eq_pure_bind]
      rfl
    have hN : ((hCom2Wrap NQ NR κ C).handle (.inl (i, x))).run uN =
        (fun r => (r, uN)) <$> ProbOracleComp.query
          (spec := depSessionSpec fun _ : Fin 2 =>
            execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
          ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩ := by
      rw [hCom2HybridWrap_inl_run (NQ := NQ) (NR := NR) κ C i x uN,
        ite_eq_right hi, map_eq_pure_bind]
      rfl
    rw [Machine.runFrom_bind, Machine.runFrom_query, hB, hN, bind_map_left, Machine.runFrom_map,
      Machine.runFrom_query]
    dsimp only [parLiftHCom2Adv, StateT.run, StateT.lift]
    simp only [Machine.runFrom_pure, ← map_eq_pure_bind, Functor.map_map, Equiv.prodAssoc]
    rfl

private lemma hCom2PairSim_handle_swap_inr_inl {NQ NR : Type}
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (s : ((hCom2Wrap NQ NR κ C).comp (parLiftHCom2Adv fun j => S j κ C)).State) :
    (((liftAdversary (hCom2PairSim S κ C)).comp
        (hCom2Wrap HComBackdoor (Option HComOutput) κ C)).handle
        (.inr (.inl (i, x)))).run (s.2, s.1) =
      (Prod.map _root_.id fun s' => (s'.2, s'.1)) <$>
        (((hCom2Wrap NQ NR κ C).comp (parLiftHCom2Adv fun j => S j κ C)).handle
          (.inr (.inl (i, x)))).run s := by
  rcases s with ⟨⟨⟩, sS⟩
  let uB : (hCom2Wrap HComBackdoor (Option HComOutput) κ C).State := PUnit.unit
  let uN : (hCom2Wrap NQ NR κ C).State := PUnit.unit
  change Equiv.prodAssoc _ _ _ <$>
      (hCom2Wrap HComBackdoor (Option HComOutput) κ C).runFrom
        (ProbOracleComp.query (.inr (.inl (i, x))) >>= fun a => pure (outerReply a, sS)) uB =
    (Prod.map _root_.id fun s' => (s'.2, s'.1)) <$>
      (Equiv.prodAssoc _ _ _ <$> (parLiftHCom2Adv fun j => S j κ C).runFrom
        (((hCom2Wrap NQ NR κ C).handle (.inr (.inl (i, x)))).run uN) sS)
  rw [Machine.runFrom_bind, Machine.runFrom_query]
  by_cases hi : i ∈ C
  · have hB : ((hCom2Wrap HComBackdoor (Option HComOutput) κ C).handle
        (.inr (.inl (i, x)))).run uB =
        (fun r => (Sum.inl r, uB)) <$> ProbOracleComp.query
          (spec := depSessionSpec fun _ : Fin 2 =>
            execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComBackdoor)
              (RoutedNetR HComOutput (Option HComOutput)))
          ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩ := by
      rw [hCom2HybridWrap_inr_inl_run (NQ := HComBackdoor) (NR := Option HComOutput) κ C hi x uB,
        map_eq_pure_bind]
      rfl
    have hN : ((hCom2Wrap NQ NR κ C).handle (.inr (.inl (i, x)))).run uN =
        (fun r => (Sum.inl r, uN)) <$> ProbOracleComp.query
          (spec := depSessionSpec fun _ : Fin 2 =>
            execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
          ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩ := by
      rw [hCom2HybridWrap_inr_inl_run (NQ := NQ) (NR := NR) κ C hi x uN, map_eq_pure_bind]
      rfl
    rw [hB, hN, bind_map_left, Machine.runFrom_map, Machine.runFrom_query]
    dsimp only [parLiftHCom2Adv, StateT.run, StateT.lift]
    simp only [Machine.runFrom_pure, ← map_eq_pure_bind, Functor.map_map, Equiv.prodAssoc]
    rfl
  · have hno : ∀ {NQ' NR' : Type} (u : (hCom2Wrap NQ' NR' κ C).State),
        ((hCom2Wrap NQ' NR' κ C).handle (.inr (.inl (i, x)))).run u =
          pure (Sum.inl none, u) := fun {NQ' NR'} u => by
      dsimp only [hCom2Wrap, routeCorrupt, routeNet]; rw [ite_eq_right hi]; rfl
    rw [hno uB, hno uN]
    simp only [pure_bind, Machine.runFrom_pure, Functor.map_map, Equiv.prodAssoc]
    rfl

private lemma hCom2PairSim_handle_swap_sub {NQ NR : Type}
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2) (q : RoutedNetQ 2 HComInput NQ)
    (s : ((hCom2Wrap NQ NR κ C).comp (parLiftHCom2Adv fun j => S j κ C)).State) :
    (((liftAdversary (hCom2PairSim S κ C)).comp
        (hCom2Wrap HComBackdoor (Option HComOutput) κ C)).handle
        (.inr (.inr (.sub j q)))).run (s.2, s.1) =
      (Prod.map _root_.id fun s' => (s'.2, s'.1)) <$>
        (((hCom2Wrap NQ NR κ C).comp (parLiftHCom2Adv fun j => S j κ C)).handle
          (.inr (.inr (.sub j q)))).run s := by
  rcases s with ⟨⟨⟩, sS⟩
  let uB : (hCom2Wrap HComBackdoor (Option HComOutput) κ C).State := PUnit.unit
  let uN : (hCom2Wrap NQ NR κ C).State := PUnit.unit
  dsimp only [Machine.comp, liftAdversary, Machine.liftRight, hCom2PairSim,
    parLiftHCom2Adv, StateT.run]
  change (Equiv.prodAssoc _ _ _ <$> (hCom2Wrap HComBackdoor (Option HComOutput) κ C).runFrom
      (liftNet (liftHCom2PairSub j
        ((fun x : RoutedNetR HComOutput NR × (S j κ C).State =>
          ((Sum.inr (Sum.inr x.1) : RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)),
            Function.update sS j x.2)) <$>
          ((S j κ C).handle q).run (sS j)))) uB = _)
  have hL := hCom2HybridWrap_runFrom_simulate_sub κ C j
    ((fun x : RoutedNetR HComOutput NR × (S j κ C).State =>
      ((Sum.inr (Sum.inr x.1) : RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)),
        Function.update sS j x.2)) <$> ((S j κ C).handle q).run (sS j)) uB
  rw [hL, Functor.map_map]
  have hR : ((hCom2Wrap NQ NR κ C).handle (.inr (.inr (.sub j q)))).run uN =
      (fun r => ((Sum.inr (Sum.inr r) :
          RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)), uN)) <$>
        ProbOracleComp.query
          (spec := depSessionSpec fun _ : Fin 2 =>
            execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
          ⟨j, Sum.inr q⟩ := by
    rw [hCom2HybridWrap_inr_inr_run (NQ := NQ) (NR := NR) κ C j q uN]
    rfl
  change _ = (Prod.map _root_.id fun s' => (s'.2, s'.1)) <$>
    (Equiv.prodAssoc _ _ _ <$> (parLiftHCom2Adv fun j => S j κ C).runFrom
      (((hCom2Wrap NQ NR κ C).handle (.inr (.inr (.sub j q)))).run uN) sS)
  rw [hR, Machine.runFrom_map, Machine.runFrom_query]
  dsimp only [liftHCom2SubNet, parLiftHCom2Adv, StateT.run]
  simp only [ProbOracleComp.simulate_map, Functor.map_map, Equiv.prodAssoc, Prod.map_apply, id_eq]
  rfl

private def sessionRouterUpdate {NQ NR : Type} (C : Finset (Fin 2))
    (φ : Fin 2 → Machine OracleSpec.empty (protocolSpec 2 HComInput HComOutput NQ NR))
    (s : (sessionRouter C φ).State) (j : Fin 2) (t : (corruptRouter C (φ j)).State) :
    (sessionRouter C φ).State :=
  Function.update s j t

private lemma runFrom_sessionRouter_liftHCom2SubNet {NQ NR α : Type} (C : Finset (Fin 2))
    (φ : Fin 2 → Machine OracleSpec.empty (protocolSpec 2 HComInput HComOutput NQ NR))
    (j : Fin 2)
    (program : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α)
    (s : (sessionRouter C φ).State) :
    (sessionRouter C φ).runFrom (liftHCom2SubNet j program) s =
      (fun x => (x.1, sessionRouterUpdate C φ s j x.2)) <$>
        (corruptRouter C (φ j)).runFrom (liftNet program) (s j) := by
  induction program using OracleComp.induction generalizing s with
  | pure a =>
    rw [liftHCom2SubNet, ProbOracleComp.simulate_pure, liftNet, Machine.liftRightProgram_pure,
      Machine.runFrom_pure, Machine.runFrom_pure, map_pure]
    exact congrArg (fun t => pure (a, t)) (Function.update_eq_self j s).symm
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · rw [show OracleComp.query (Sum.inl k) = ProbOracleComp.sample (.unifFin k) from rfl]
      simp only [liftHCom2SubNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
        Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      exact bind_congr fun a => ih a s
    · rw [show (OracleComp.query (Sum.inr q) : ProbOracleComp _ _) = ProbOracleComp.query q
        from rfl]
      rw [liftHCom2SubNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
        Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_bind, Machine.runFrom_query]
      have hstep : ((sessionRouter C φ).handle ⟨j, Sum.inr q⟩).run s =
          (fun x => (x.1, sessionRouterUpdate C φ s j x.2)) <$>
            ((corruptRouter C (φ j)).handle (Sum.inr q)).run (s j) := rfl
      rw [hstep, bind_map_left, map_bind]
      refine bind_congr fun x => ?_
      dsimp only
      refine (ih x.1 (sessionRouterUpdate C φ s j x.2)).trans ?_
      rw [show sessionRouterUpdate C φ s j x.2 j = x.2 from Function.update_self ..]
      exact congrArg (· <$> _) (funext fun y =>
        Prod.ext rfl (Function.update_idem
          (f := (s : (j : Fin 2) → (corruptRouter C (φ j)).State)) ..))

private lemma eval_run_parLiftHCom2Adv_comp_sessionRouter {NQ₁ NR₁ NQ₂ NR₂ α : Type}
    (C : Finset (Fin 2))
    (φ : Fin 2 → Machine OracleSpec.empty (protocolSpec 2 HComInput HComOutput NQ₂ NR₂))
    (S : Fin 2 → Machine (netSpec (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂))
      (netSpec (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)))
    (prog : ProbOracleComp (depSessionSpec fun _ : Fin 2 =>
      execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)) α) :
    (((parLiftHCom2Adv S).comp (sessionRouter C φ)).run prog).eval =
      ((parFinDep fun j => (liftAdversary (S j)).comp (corruptRouter C (φ j))).run prog).eval := by
  refine SSP.eval_run_eq_of_represent ((parLiftHCom2Adv S).comp (sessionRouter C φ))
    (parFinDep fun j => (liftAdversary (S j)).comp (corruptRouter C (φ j)))
    (fun s j => (s.1 j, s.2 j)) ?_ ?_ prog
  · have hpair := congrArg (PMF.map fun f (j : Fin 2) => (f j).swap)
      (ProbComp.eval_pi_pair (fun j => (φ j).init) (fun j => (S j).init))
    rw [← ProbComp.eval_pi_map] at hpair
    simp only [map_bind, map_pure, Prod.swap_prod_mk, PMF.map_bind, PMF.map_comp] at hpair
    uc_norm [Machine.comp, parLiftHCom2Adv, sessionRouter, hetSessionRouter, parFinDep]
    exact hpair.symm
  · rintro ⟨j, q⟩ ⟨sS, sφ⟩
    rcases q with p | nq
    · dsimp only [Machine.comp, parLiftHCom2Adv, sessionRouter, hetSessionRouter, parFinDep,
        liftAdversary, Machine.liftRight, StateT.run] at sS sφ ⊢
      simp only [StateT.lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
        StateT.run]
      uc_norm
      refine congrArg (PMF.map · _) (funext fun x => Prod.ext rfl (funext fun i => ?_))
      obtain rfl | hi := eq_or_ne i j <;> simp [*]
    · have hsub := runFrom_sessionRouter_liftHCom2SubNet C φ j (((S j).handle nq).run (sS j)) sφ
      dsimp only [Machine.comp, parLiftHCom2Adv, sessionRouter, hetSessionRouter, parFinDep,
        liftAdversary, Machine.liftRight, StateT.run] at hsub sS sφ ⊢
      rw [liftHCom2SubNet_map, Machine.runFrom_map, hsub, liftNet]
      dsimp only [sessionRouterUpdate]
      uc_norm
      refine congrArg (fun f => PMF.map f _)
        (funext fun x => Prod.ext rfl (funext fun i => ?_))
      obtain rfl | hi := eq_or_ne i j <;> simp [*]

/-- Exact execution equivalence expressing `composeFamily hCom2Hybrid (fun j => (fHComWord j
cap).toProtocol)` paired with `hCom2PairSim S` as the absorbed two-session `parFinDep` execution
over `(execMachine ((fHComWord j cap).toProtocol) (S j) κ C)`. -/
theorem eval_exec_composeFamily_hCom2PairSim_eq {NQ NR : Type}
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
    (κ : ℕ) (z : List Bool) :
    (exec (composeFamily hCom2Hybrid fun j => (fHComWord j cap).toProtocol)
        (hCom2PairSim S) C Z κ z).eval =
      ((parFinDep fun j => execMachine ((fHComWord j cap).toProtocol) (S j) κ C).run
        (absorbMultiHybrid C hCom2Hybrid Z κ z)).eval := by
  dsimp only [exec, execMachine, composeFamily, pkgComposeHetFamily, multiReplyPkg, multiHybridWrap]
  rw [corruptRouter_comp, Machine.run_comp, Machine.run_comp, ← Machine.link_comp]
  have hswap := eval_run_link_swap (liftAdversary (hCom2PairSim S κ C))
    (hCom2Wrap HComBackdoor (Option HComOutput) κ C) (hCom2Wrap NQ NR κ C)
    (parLiftHCom2Adv fun j => S j κ C) _root_.id _root_.id (id_map' _) (id_map' _)
    (fun q s => by
      rcases q with ⟨i, x⟩ | ⟨i, x⟩ | e | ⟨j, q⟩
      · exact hCom2PairSim_handle_swap_inl S κ C i x s
      · exact hCom2PairSim_handle_swap_inr_inl S κ C i x s
      · exact Empty.elim e
      · exact hCom2PairSim_handle_swap_sub S κ C j q s)
    (sessionRouter C fun j => (fHComWord j cap).toProtocol κ C) (Z κ z)
  rw [hswap, Machine.link_comp, ← Machine.run_comp]
  exact eval_run_parLiftHCom2Adv_comp_sessionRouter C
    (fun j => (fHComWord j cap).toProtocol κ C) (fun j => S j κ C)
    (absorbMultiHybrid C hCom2Hybrid Z κ z)

/-! ### 2. Single-hop reductions via `SSP.hybridReductionDep` and cost-bounded transport -/

private lemma hCom2Hybrid_hop0_eq {NQ NR : Type}
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
    (κ : ℕ) (z : List Bool) :
    let G0 : ℕ → Fin 2 → Machine OracleSpec.empty
        (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :=
      fun κ' j => corruptRouter C (P j κ' C)
    let Z0 : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ)
        (RoutedNetR HComOutput NR) :=
      fun κ' z' => (SSP.hybridReductionDep (0 : Fin 2) fun i => G0 κ' i.val).link
        (absorbMultiHybrid C hCom2Hybrid Z κ' z')
    (exec (composeFamily hCom2Hybrid P) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (P 0) (dummyAdversary 2 _ _) C Z0 κ z).eval := by
  intro G0 Z0
  rw [exec_composeFamily_dummy, exec_dummyAdversary, ← Machine.run_comp]
  change ((parFinDep (G0 κ)).run (absorbMultiHybrid C hCom2Hybrid Z κ z)).eval = _
  have heq := SSP.eval_run_hybridReductionDep_comp (G0 κ) (0 : Fin 2)
    (corruptRouter C (P 0 κ C)) (absorbMultiHybrid C hCom2Hybrid Z κ z)
  rw [Function.update_eq_self] at heq
  exact heq.symm

private lemma hCom2Hybrid_hop01_eq {NQ NR : Type}
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
    (κ : ℕ) (z : List Bool) :
    let G0 : ℕ → Fin 2 → Machine OracleSpec.empty
        (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :=
      fun κ' j => corruptRouter C (P j κ' C)
    let G1 : ℕ → Fin 2 → Machine OracleSpec.empty
        (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :=
      fun κ' j => match j with
        | ⟨0, _⟩ => execMachine ((fHComWord 0 cap).toProtocol) (S 0) κ' C
        | ⟨1, _⟩ => corruptRouter C (P 1 κ' C)
    let Z0 : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ)
        (RoutedNetR HComOutput NR) :=
      fun κ' z' => (SSP.hybridReductionDep (0 : Fin 2) fun i => G0 κ' i.val).link
        (absorbMultiHybrid C hCom2Hybrid Z κ' z')
    let Z1 : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ)
        (RoutedNetR HComOutput NR) :=
      fun κ' z' => (SSP.hybridReductionDep (1 : Fin 2) fun i => G1 κ' i.val).link
        (absorbMultiHybrid C hCom2Hybrid Z κ' z')
    (exec (fHComWord 0 cap).toProtocol (S 0) C Z0 κ z).eval =
      (exec (P 1) (dummyAdversary 2 _ _) C Z1 κ z).eval := by
  intro G0 G1 Z0 Z1
  let pAbs := absorbMultiHybrid C hCom2Hybrid Z κ z
  have hSub : (fun i : {j : Fin 2 // j ≠ 0} => G0 κ i.val) =
      fun i : {j : Fin 2 // j ≠ 0} => G1 κ i.val := by
    funext ⟨j, hne⟩
    fin_cases j <;> [exact absurd rfl hne; rfl]
  have hL : (exec (fHComWord 0 cap).toProtocol (S 0) C Z0 κ z).eval =
      ((parFinDep (G1 κ)).run pAbs).eval := by
    dsimp only [exec, Z0]
    rw [hSub, ← Machine.run_comp]
    have h := SSP.eval_run_hybridReductionDep_comp (G1 κ) (0 : Fin 2)
      (execMachine (fHComWord 0 cap).toProtocol (S 0) κ C) pAbs
    rwa [show Function.update (G1 κ) 0 (execMachine (fHComWord 0 cap).toProtocol (S 0) κ C) =
      G1 κ from Function.update_eq_self ..] at h
  have hR : (exec (P 1) (dummyAdversary 2 _ _) C Z1 κ z).eval =
      ((parFinDep (G1 κ)).run pAbs).eval := by
    rw [exec_dummyAdversary, ← Machine.run_comp]
    have h := SSP.eval_run_hybridReductionDep_comp (G1 κ) (1 : Fin 2)
      (corruptRouter C (P 1 κ C)) pAbs
    rwa [show Function.update (G1 κ) 1 (corruptRouter C (P 1 κ C)) =
      G1 κ from Function.update_eq_self ..] at h
  exact hL.trans hR.symm

private lemma hCom2Hybrid_hop1_eq {NQ NR : Type}
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
    (κ : ℕ) (z : List Bool) :
    let G1 : ℕ → Fin 2 → Machine OracleSpec.empty
        (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :=
      fun κ' j => match j with
        | ⟨0, _⟩ => execMachine ((fHComWord 0 cap).toProtocol) (S 0) κ' C
        | ⟨1, _⟩ => corruptRouter C (P 1 κ' C)
    let Z1 : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ)
        (RoutedNetR HComOutput NR) :=
      fun κ' z' => (SSP.hybridReductionDep (1 : Fin 2) fun i => G1 κ' i.val).link
        (absorbMultiHybrid C hCom2Hybrid Z κ' z')
    (exec (fHComWord 1 cap).toProtocol (S 1) C Z1 κ z).eval =
      (exec (composeFamily hCom2Hybrid fun j => (fHComWord j cap).toProtocol)
        (hCom2PairSim S) C Z κ z).eval := by
  intro G1 Z1
  let G2 : Fin 2 → Machine OracleSpec.empty
      (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :=
    fun j => execMachine ((fHComWord j cap).toProtocol) (S j) κ C
  let pAbs := absorbMultiHybrid C hCom2Hybrid Z κ z
  have hSub : (fun i : {j : Fin 2 // j ≠ 1} => G1 κ i.val) =
      fun i : {j : Fin 2 // j ≠ 1} => G2 i.val := by
    funext ⟨j, hne⟩
    fin_cases j <;> [rfl; exact absurd rfl hne]
  have hL : (exec (fHComWord 1 cap).toProtocol (S 1) C Z1 κ z).eval =
      ((parFinDep G2).run pAbs).eval := by
    dsimp only [exec, Z1]
    rw [hSub, ← Machine.run_comp]
    have h := SSP.eval_run_hybridReductionDep_comp G2 (1 : Fin 2)
      (execMachine (fHComWord 1 cap).toProtocol (S 1) κ C) pAbs
    rwa [Function.update_eq_self] at h
  rw [eval_exec_composeFamily_hCom2PairSim_eq]
  exact hL

private lemma absorbMultiHybrid_hCom2Hybrid_isCostBounded {NQ NR : Type} (subNet : WordPort NQ NR)
    (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
    (κ : ℕ) (z : List Bool) (B : ℕ)
    (hZ : OracleComp.IsCostBounded
      (WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)).requestCost
      (Z κ z) B) :
    OracleComp.IsCostBounded
      (depSessionInterface fun _ : Fin 2 =>
        WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)).requestCost
      (absorbMultiHybrid C hCom2Hybrid Z κ z) B := by
  let iSub := WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)
  let iDep := depSessionInterface fun _ : Fin 2 => iSub
  let iOuter := WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)
  dsimp only [absorbMultiHybrid, pkgAbsorbHetMultiHybrid, multiReplyPkg, Machine.link]
  refine ((ProbOracleComp.isCostBounded_sample (fun q => (iDep.request q).length + 1) _).bind
    fun s => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret
        (cost := fun q => (iOuter.request q).length + 1)
        (cost' := fun q => (iDep.request q).length + 1) (fun q s => ?_) hZ s)).mono
    (Nat.zero_add B).le
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (e | ⟨session, rq⟩))
  · rw [hCom2HybridWrap_inl_run (NQ := NQ) (NR := NR) κ C i x s]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · exact (OracleComp.IsCostBounded.query (cost := iDep.requestCost) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  · by_cases hi : i ∈ C
    · rw [hCom2HybridWrap_inr_inl_run (NQ := NQ) (NR := NR) κ C hi x s]
      refine ((OracleComp.IsCostBounded.query (cost := iDep.requestCost) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono ?_
      change (hcomPartyPort.query (i, x)).length + 1 + 0 ≤
        (false :: hcomPartyPort.query (i, x)).length + 1
      rw [List.length_cons]
      omega
    · have hno : ((routeCorrupt C (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
          (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C))).handle
            (.inr (.inl (i, x)))).run s = pure (Sum.inl none, s) := by
        dsimp only [routeCorrupt, routeNet]; rw [ite_eq_right hi]; rfl
      rw [hno]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · exact Empty.elim e
  · rw [hCom2HybridWrap_inr_inr_run (NQ := NQ) (NR := NR) κ C session rq s]
    refine ((OracleComp.IsCostBounded.query (cost := iDep.requestCost) _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono ?_
    change ((hcomPartyPort.sum subNet).query rq).length + 1 + 0 ≤
      (true :: (hCom2CompNetPortOf subNet).query (.sub session rq)).length + 1
    rw [List.length_cons]
    have hlen : ((WordPort.sum hcomPartyPort subNet).query rq).length ≤
        ((hCom2CompNetPortOf subNet).query (.sub session rq)).length := by
      change _ ≤ (Encoding.delimit (encFinEnum (Fin 2) session) ++
        (WordPort.sum hcomPartyPort subNet).query rq).length
      rw [List.length_append]
      exact Nat.le_add_left _ _
    omega

private lemma hComExecMachine_stepPolyBounded_isPPT {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (net₁ : WordPort NQ₁ NR₁) (net₂ : WordPort NQ₂ NR₂)
    {φ : Protocol 2 HComInput HComOutput NQ₁ NR₁} {c d : ℕ}
    {certφ : PPTCertificate φ WordInterface.empty (WordInterface.protocol hcomPartyPort net₁)}
    (hstep : StepPolyBounded certφ c d)
    {S : ExecAdversary 2 HComInput HComOutput NQ₁ NR₁ (RoutedNetQ 2 HComInput NQ₂)
      (RoutedNetR HComOutput NR₂)}
    (hSS : SteadyAdversaryAdmissible (hcomPartyPort.sum net₁) (hcomPartyPort.sum net₂) S) :
    Machine.IsPPTFamily (fun κ C => execMachine φ S κ C) WordInterface.empty
      (WordInterface.exec hcomPartyPort (hcomPartyPort.sum net₂)) := by
  obtain ⟨certS, hsteadyS⟩ := hSS.steady
  obtain ⟨budgetS, hbudS_pt, hbudS⟩ := hSS.sends
  have hRoute := StepPolyBounded.routeCorrupt hstep (inPort := hcomIn)
  let budget : PPTParam 2 → List Bool → ℕ := fun p req =>
    budgetS p req + (hcomPartyPort.query (hcomPartyPort.queryDecoder.decode req)).length + 1
  have hbud_pt : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have := hbudS_pt
    have := hcomPartyPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  refine hRoute.isPPT_comp (certS.liftAdversary hcomPartyPort) (fun p b w => hsteadyS p b w)
    budget hbud_pt fun p req s => ?_
  rcases req with ⟨_ | _, w⟩
  · change OracleComp.IsCostBounded
        (WordInterface.protocol hcomPartyPort (hcomPartyPort.sum net₁)).requestCost
        (((liftAdversary (S p.secParam p.corrupted)).handle
          (Sum.inl (hcomPartyPort.queryDecoder.decode w))).run s)
        (budget p w)
    let s' : (liftAdversary (S p.secParam p.corrupted)).State := s
    have hrun : (((liftAdversary (S p.secParam p.corrupted)).handle
        (Sum.inl (hcomPartyPort.queryDecoder.decode w))).run s) =
        ((fun r => (r, s')) <$> ProbOracleComp.query
          (spec := protocolSpec 2 HComInput HComOutput
            (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁))
          (Sum.inl (hcomPartyPort.queryDecoder.decode w))) := by
      dsimp only [liftAdversary, Machine.liftRight]
      change (StateT.lift (ProbOracleComp.query
        (spec := protocolSpec 2 HComInput HComOutput
          (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁))
        (Sum.inl (hcomPartyPort.queryDecoder.decode w))) :
        StateT (liftAdversary (S p.secParam p.corrupted)).State _ _).run s' = _
      rw [StateT.run_lift, bind_pure_comp]; rfl
    rw [hrun, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.query (cost := (WordInterface.protocol hcomPartyPort
        (hcomPartyPort.sum net₁)).requestCost) _).mono ?_
    change (hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w)).length + 1 ≤ budget p w
    dsimp only [budget]; omega
  · change OracleComp.IsCostBounded
        (WordInterface.protocol hcomPartyPort (hcomPartyPort.sum net₁)).requestCost
        (((liftAdversary (S p.secParam p.corrupted)).handle
          (Sum.inr ((hcomPartyPort.sum net₂).queryDecoder.decode w))).run s)
        (budget p w)
    dsimp only [liftAdversary, Machine.liftRight]
    exact (isCostBounded_liftRightProgram (WordInterface.net hcomPartyPort)
      (WordInterface.net (hcomPartyPort.sum net₁)) (hbudS p w s)).mono
      (by dsimp only [budget]; omega)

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
      hcomPartyPort (hCom2RealNetPortOf subNet |> fun _ => hcomPartyPort.sum subNet) := by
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

/-! ### 3. Cost-bounded source profile and two-session / single-direction composition -/

/-- Cost-bounded uniform strict-PPT source profile for two-session `hCom2Hybrid` protocol
compositions over `hCom2RealNetPortOf subNet`. -/
@[expose] noncomputable def hCom2CostBoundedSource {NQ NR : Type} (subNet : WordPort NQ NR) :
    Computational.Profile 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ))
      (Empty ⊕ RoutedNetR HComOutput NR)
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)) where
  network := hCom2RealNetPortOf subNet
  adversary A := A.IsPPT (hCom2RealNetPortOf subNet) (hCom2RealNetPortOf subNet)
  tester _ _ Z :=
    Z.IsPPT hcomPartyPort (hCom2RealNetPortOf subNet) ∧
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)).requestCost
        (Z κ z) (B (κ, z))

/-- Two-session composition theorem for `hCom2Hybrid`: any pair `(P 0, P 1)` of dummy-adversary
strict-PPT realizations of `(fHComWord 0 cap, fHComWord 1 cap)` (with `(P 1)` strict PPT and `(S 0)`
`SteadyAdversaryAdmissible`) realizes
`composeFamily hCom2Hybrid fun j => (fHComWord j cap).toProtocol`
over `hCom2CostBoundedSource subNet` using simulator `hCom2PairSim S`. -/
theorem hCom2Hybrid_compose_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hP1PPT : (P 1).IsPPT hcomPartyPort subNet)
    (hS0Steady : SteadyAdversaryAdmissible (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) (S 0))
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 0) (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) (S 0))
    (h1 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 1) (fHComWord 1 cap).toProtocol (dummyAdversary 2 _ _) (S 1)) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (Computational.Profile.all hCom2RealNetPort)
      (composeFamily hCom2Hybrid P)
      (composeFamily hCom2Hybrid fun j => (fHComWord j cap).toProtocol)
      (dummyAdversary 2 _ _) (hCom2PairSim S) := by
  have hSPPT : ∀ j : Fin 2, (S j).IsPPT (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) := fun j => by
    fin_cases j
    · exact h0.eligible.1
    · exact h1.eligible.1
  refine ⟨⟨hCom2PairSim_isPPT subNet S hSPPT, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z hZ => ?_⟩
  let G0 : ℕ → Fin 2 → Machine OracleSpec.empty
      (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :=
    fun κ' j => corruptRouter C (P j κ' C)
  let G1 : ℕ → Fin 2 → Machine OracleSpec.empty
      (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :=
    fun κ' j => match j with
      | ⟨0, _⟩ => execMachine ((fHComWord 0 cap).toProtocol) (S 0) κ' C
      | ⟨1, _⟩ => corruptRouter C (P 1 κ' C)
  let Z0 : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ)
      (RoutedNetR HComOutput NR) :=
    fun κ' z' => (SSP.hybridReductionDep (0 : Fin 2) fun i => G0 κ' i.val).link
      (absorbMultiHybrid C hCom2Hybrid Z κ' z')
  let Z1 : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ)
      (RoutedNetR HComOutput NR) :=
    fun κ' z' => (SSP.hybridReductionDep (1 : Fin 2) fun i => G1 κ' i.val).link
      (absorbMultiHybrid C hCom2Hybrid Z κ' z')
  have hP1Pkg : Package.IsPPT (fun κ' => corruptRouter C (P 1 κ' C))
      WordInterface.empty (WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)) :=
    (hP1PPT.corruptRouter (WordPort.computable_partyIndex (n := 2) hcomIn)).toPackage C
  have hS0Pkg : Package.IsPPT (fun κ' => execMachine ((fHComWord 0 cap).toProtocol) (S 0) κ' C)
      WordInterface.empty (WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)) := by
    obtain ⟨c₀, d₀, cert₀, hstep₀⟩ := fHComWord_stepPolyBounded 0 hcap
    exact (hComExecMachine_stepPolyBounded_isPPT hcomBackPort subNet hstep₀ hS0Steady).toPackage C
  have hZ0 : Z0.IsPPT hcomPartyPort (hcomPartyPort.sum subNet) :=
    hybridReductionDep_hCom2_isPPT_of_cost subNet 0 C (fun i => fun κ' => G0 κ' i.val)
      (fun ⟨j, hne⟩ => by
        fin_cases j <;> [exact absurd rfl hne; exact hP1Pkg])
      hZ.2.1 hZ.2.2
  have hZ1 : Z1.IsPPT hcomPartyPort (hcomPartyPort.sum subNet) :=
    hybridReductionDep_hCom2_isPPT_of_cost subNet 1 C (fun i => fun κ' => G1 κ' i.val)
      (fun ⟨j, hne⟩ => by
        fin_cases j <;> [exact hS0Pkg; exact absurd rfl hne])
      hZ.2.1 hZ.2.2
  have h01 := Computational.Close.of_eval_eq (fun κ z => hCom2Hybrid_hop0_eq P C Z κ z)
  have h12 := Computational.Close.of_eval_eq (fun κ z => hCom2Hybrid_hop01_eq P S cap C Z κ z)
  have h23 := Computational.Close.of_eval_eq (fun κ z => hCom2Hybrid_hop1_eq P S cap C Z κ z)
  exact h01.trans ((h0.close C Z0 ⟨hZ0, trivial⟩).trans
    (h12.trans ((h1.close C Z1 ⟨hZ1, trivial⟩).trans h23)))

/-- Full two-session composition realizing `(fHCom2Word cap).toProtocol` from any pair
`(P 0, P 1)` of dummy-adversary realizations of `(fHComWord 0 cap, fHComWord 1 cap)` via
`compSim hCom2Sim (hCom2PairSim S)`. -/
theorem hCom2Hybrid_compose_fHCom2Word_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hP1PPT : (P 1).IsPPT hcomPartyPort subNet)
    (hS0Steady : SteadyAdversaryAdmissible (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) (S 0))
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 0) (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) (S 0))
    (h1 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 1) (fHComWord 1 cap).toProtocol (dummyAdversary 2 _ _) (S 1)) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (hCom2Target
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
      (composeFamily hCom2Hybrid P) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) (compSim hCom2Sim (hCom2PairSim S)) := by
  have wMid := hCom2Hybrid_compose_dummyWitness subNet hcap P S hP1PPT hS0Steady h0 h1
  refine ⟨⟨isPPT_compSim_hCom2Sim wMid.eligible.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z hZ => ?_⟩
  exact Game.Indistinguishable.trans (wMid.close C Z hZ)
    (Computational.Close.of_eval_eq fun κ z =>
      eval_exec_hCom2Word_compSim_eq cap (hCom2PairSim S) C Z κ z)

/-- Single-direction realization of `(fHCom2Word cap).toProtocol`: from one dummy-adversary
strict-PPT realization `(π₀, S₀)` of `fHComWord 0 cap` (`π₀` strict PPT and `S₀`
`SteadyAdversaryAdmissible`), constructs session `1` via `π₀.embedPair 1 0 _` and
`embedDummySim 1 0 _ S₀`, realizing `(fHCom2Word cap).toProtocol` over
`hCom2CostBoundedSource subNet`. -/
theorem hCom2Hybrid_of_hCom0_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (S₀ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hπ₀_ppt : π₀.IsPPT hcomPartyPort subNet)
    (hS₀_steady : SteadyAdversaryAdmissible (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) S₀)
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      π₀ (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) S₀) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (hCom2Target
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
      (composeFamily hCom2Hybrid fun j : Fin 2 =>
        match j with
        | ⟨0, _⟩ => π₀
        | ⟨1, _⟩ => π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _)
      (compSim hCom2Sim (hCom2PairSim fun j : Fin 2 =>
        match j with
        | ⟨0, _⟩ => S₀
        | ⟨1, _⟩ => embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀)) := by
  have h1 := hCom0_embedPair_dummyWitness subNet cap π₀ S₀ h0
  obtain ⟨cP0⟩ := hπ₀_ppt
  exact hCom2Hybrid_compose_fHCom2Word_dummyWitness subNet hcap
    (fun j : Fin 2 => match j with
      | ⟨0, _⟩ => π₀
      | ⟨1, _⟩ => π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
    (fun j : Fin 2 => match j with
      | ⟨0, _⟩ => S₀
      | ⟨1, _⟩ => embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀)
    ⟨cP0.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)⟩ hS₀_steady h0 h1

end ComposeTwoSessions

end Cslib.Crypto.Protocols.UC

end
