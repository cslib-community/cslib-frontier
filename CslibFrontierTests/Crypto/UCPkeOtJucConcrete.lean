/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Security Tests for `UCPKE`, `UCObliviousTransfer`, and `JointStateSignature`

Strict private `module` client verifying the public exports of:

1. `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Concrete`:
   `indcca2On_of_wordCCA2WithinTimeAndQueries` on `trivialPKE`, unconditional `0`-error
   `pkeProtocol_corruptDecryptor_indistinguishableWithin` (`C = {0}`, `{0, 1}`),
   `PKESavedCoinWithin` / `pkeProtocol_indistinguishableWithin` on `trivialPKE` at `C = ∅`, and
   `pkeProtocol_wordINDCCA2_indistinguishableWithin` on `cramerShoupWordPKEScheme` over `d23`.
2. `CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Concrete`:
   all four corruption sets (`C = {0}`, `{0, 1}`, `{1}`, `∅`), `pvwBothHonestQueryOverhead`,
   `pvwOT_dummy_withinTime`, and `pvwOT_dummy_withinTimeAndQueries` over `d23` (`order = 11`).
3. `CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Concrete`:
   `jucSig_dummy_indistinguishableWithin`, `jucSig_indistinguishableWithin`, concrete
   `Game.WithinTime encBool` instantiation via `jucSig_withinTime_indistinguishableWithin`, and
   `jucSig_tests_indistinguishableWithin` (`m = 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCPkeOtJucConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared finite-group fixture (`d23`, prime order `11`) -/

private abbrev sg : PrimeOrderGroupFamily := schnorrDecodableGroups.toPrimeOrderGroupFamily

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### 1. `UCPKE.Concrete` checks -/

private noncomputable def trivialPKE : WordPKEScheme where
  keyGen _ := pure ([], [])
  encrypt _ _ _ := pure []
  decrypt _ _ _ := some []
  validMsg _ m := m.isEmpty
  dummy _ _ := []

private theorem trivialPKE_leakagePPT : trivialPKE.LeakagePPT :=
  { validMsg := by dsimp only [trivialPKE]; polytime
    dummy := .const []
    dummy_valid := fun _ _ _ => rfl
    dummy_idem := fun _ _ _ => rfl }

private theorem trivialPKE_correct : trivialPKE.Correct := by
  intro _ _ _ m hm _ _
  dsimp only [trivialPKE] at hm ⊢
  cases m with
  | nil => rfl
  | cons _ _ => cases hm

private theorem trivialPKE_cca2_eq
    (adv : Encryption.WordCCA2Adversary) (κ : ℕ) :
    (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
      trivialPKE.encrypt trivialPKE.decrypt adv false κ).eval =
    (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
      trivialPKE.encrypt trivialPKE.decrypt adv true κ).eval := by
  simp only [Encryption.cca2GameOn, trivialPKE]
  rfl

private def trivialPKEEnv : Environment 2 PKEInput PKEOutput
    (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) :=
  fun _ _ => pure true

-- Concrete-to-asymptotic bridge: `(WordCCA2WithinTimeAndQueries pkLen scLen, 0)` on `trivialPKE`
-- with non-zero polynomial `(pkLen κ := κ + 1, scLen κ t₁ := 2 * t₁ + κ + 2)` yields
-- `Encryption.INDCCA2On`, plus negative query-budget witness on `pk = [true]`.
example :
    Encryption.INDCCA2On trivialPKE.validPair encBits encBits
      trivialPKE.keyGen trivialPKE.encrypt trivialPKE.decrypt := by
  have hpk : PolynomiallyBounded (fun κ : ℕ => κ + 1) := .add .id (.const 1)
  have hsc : ∀ t₁ : ℕ → ℕ, PolynomiallyBounded t₁ →
      PolynomiallyBounded (fun κ => 2 * t₁ κ + κ + 2) := fun t₁ ht₁ =>
    ((((PolynomiallyBounded.const 2).mul ht₁).add .id).add (.const 2))
  refine indcca2On_of_wordCCA2WithinTimeAndQueries _ encBits _ _ _
    (fun κ => κ + 1) hpk (fun κ t₁ => 2 * t₁ + κ + 2) hsc (fun _ _ => 0)
    (fun κ _ adv _ => ?_) (fun _ _ _ _ _ _ _ _ => negligible_zero)
  dsimp only
  rw [trivialPKE_cca2_eq adv κ, Game.advantage_self]

private def twoQueryChooseAdv : Encryption.WordCCA2Adversary where
  choose _ _ := do
    let _ ← ProbOracleComp.query ((), [])
    let _ ← ProbOracleComp.query ((), [])
    pure (([], []), [])
  guess _ _ _ := pure false

example (κ t₁ t₂ q₂ : ℕ) :
    ¬ WordCCA2WithinTimeAndQueries (fun _ => 1) (fun _ _ => 2) κ ((t₁, 1), (t₂, q₂))
        twoQueryChooseAdv := by
  intro ⟨⟨_, hq⟩, _⟩
  have h1 := hq [true] le_rfl
  have hlen := h1.length_transcript_le
    (oracle := fun _ (s : Unit) => PMF.pure ([], s))
    (s := ()) (s' := ()) (result := (([], []), []))
    (transcript := [⟨((), []), []⟩, ⟨((), []), []⟩]) (by
      simp only [twoQueryChooseAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure]
      simp [OracleComp.withTranscript])
  norm_num at hlen

-- Unconditional `0`-error corrupted-decryptor bounds (`C = {0}` and `C = {0, 1}`), plus
-- honest-decryptor concrete `PKESavedCoinWithin` bound (`C = ∅`) on `trivialPKEEnv`.
example (κ : ℕ) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (draw : Computational.Sampler) (Z : Environment 2 PKEInput PKEOutput Q R) :
    Game.advantage (Computational.sampled (exec (pkeProtocol trivialPKE) A {0} Z) draw κ)
        (Computational.sampled
          (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
            (compSim (pkeSim trivialPKE) A) {0} Z) draw κ) ≤ 0 ∧
      Game.advantage
          (Computational.sampled (exec (pkeProtocol trivialPKE) A {0, 1} Z) draw κ)
          (Computational.sampled
            (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
              (compSim (pkeSim trivialPKE) A) {0, 1} Z) draw κ) ≤ 0 := by
  refine ⟨?_, ?_⟩
  · exact pkeProtocol_corruptDecryptor_indistinguishableWithin trivialPKE A (by decide) draw
      (fun _ (_ : Unit) _ => True) κ () Z trivial
  · exact pkeProtocol_corruptDecryptor_indistinguishableWithin trivialPKE A (by decide) draw
      (fun _ (_ : Unit) _ => True) κ () Z trivial

example (κ : ℕ) :
    Game.advantage
        ((exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) ∅ trivialPKEEnv κ []).eval)
        ((exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
          (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) ∅ trivialPKEEnv κ []).eval) ≤
      (if (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) then 0 else dyadicSize 0 * 0) := by
  let prog : ℕ × List Bool → WordOracleComp pkeExecWire.Channel Bool := fun _ => pure true
  have hprog : IsOraclePPTOn (encProd encUnary encBits) encBool prog :=
    (ComputableInPolyTime.const (β := Bool) true).isOraclePPTOn
  obtain ⟨k, Control, _, machine, cm, dm, _, hsaved⟩ := IsOraclePPTOn.exists_savedCoins hprog
  let clk : ℕ → List Bool → ℕ :=
    fun κ' aux => cm * ((encProd encUnary encBits (κ', aux)).length + 1) ^ dm
  have hsaved' : ∀ (p : ℕ × List Bool) (Store : Type)
      (oracle : pkeExecWire.Channel × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> (absorbAdversary ∅ (dummyAdversary 2 _ _) trivialPKEEnv p.1 p.2).lowerWith
          pkeExecWire 0) s =
        (BitString.uniformList (clk p.1 p.2)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              coins (encProd encUnary encBits p)) s := by
    intro p Store oracle s
    have hZ : (absorbAdversary ∅ (dummyAdversary 2 _ _) trivialPKEEnv p.1 p.2).lowerWith
        pkeExecWire 0 = prog p := by
      simp [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
        trivialPKEEnv, ProbOracleComp.lowerWith, prog]
    rw [hZ]
    simpa [clk] using hsaved p Store oracle s
  have hW : PKESavedCoinWithin trivialPKE ∅ (dummyAdversary 2 _ _) (fun _ => pure [])
      (fun _ (_ : Unit) _ => True) (fun _ _ => ()) (fun _ _ => 0) κ () trivialPKEEnv := by
    intro _
    refine ⟨fun _ _ => 0, clk, fun _ _ => 1, k, Control, inferInstance, machine,
      fun _ _ _ _ => .pure _ _ _, fun _ _ _ _ => .pure _ _ _, hsaved', ?_, ?_, trivial⟩
    · intro aux _
      simp only [absorbAdversary_dummy, trivialPKEEnv, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure]
      exact OracleComp.IsCostBounded.pure _ _
    · intro _ _ _ _
      simp [trivialPKE, encOption]
  have hCCA : Game.IndistinguishableWithin
      (fun adv n => (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv false n).eval)
      (fun adv n => (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv true n).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := fun n _ adv _ => by
    dsimp only
    rw [trivialPKE_cca2_eq adv n, Game.advantage_self]
  simpa [Computational.sampled] using
    pkeProtocol_indistinguishableWithin trivialPKE_leakagePPT trivialPKE_correct
      (dummyAdversary 2 _ _) ∅ (fun _ => pure []) hCCA (fun _ _ => ()) (fun _ _ => 0)
      κ () trivialPKEEnv hW

-- Concrete `cramerShoupWordPKEScheme` (`d23`) and `fpkeWord` (`pkeProtocol_wordINDCCA2_*`) pins.
example (C : Finset (Fin 2)) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (draw : Computational.Sampler) {Res UCRes : Type}
    {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop} {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ =>
        let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
          (fun _ => 1)
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval)
      (fun adv κ =>
        let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
          (fun _ => 1)
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
      (fun _ => 1)
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pkeProtocol E) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ)
      (PKESavedCoinWithin E C A draw WithinCCA mapRes hops)
      (fun κ r =>
        if (0 : Fin 2) ∈ C then 0 else dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) :=
  pkeProtocol_indistinguishableWithin
    (cramerShoupWordPKEScheme_leakagePPT _ _ (.const d23))
    (cramerShoupWordPKEScheme_correct _ _ _ _)
    A C draw hCCA mapRes hops

example (C : Finset (Fin 2)) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (draw : Computational.Sampler) {Res UCRes : Type}
    {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop} {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits (fun _ => pure ([], [])) (fun _ _ m => pure m) (fun _ _ c => some c)
        adv false κ).eval)
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits (fun _ => pure ([], [])) (fun _ _ m => pure m) (fun _ _ c => some c)
        adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    let E : WordPKEScheme :=
      { keyGen := fun _ => pure ([], []), encrypt := fun _ _ m => pure m,
        decrypt := fun _ _ c => some c }
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pkeProtocol E) A C Z) draw κ)
      (fun Z κ =>
        Computational.sampled (exec fpkeWord.toProtocol (compSim (pkeSim E) A) C Z) draw κ)
      (PKESavedCoinWithin E C A draw WithinCCA mapRes hops)
      (fun κ r =>
        if (0 : Fin 2) ∈ C then 0 else dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) :=
  pkeProtocol_wordINDCCA2_indistinguishableWithin
    (fun _ _ _ _ _ _ hc => by simpa [ProbComp.eval_pure] using hc)
    A C draw hCCA mapRes hops

/-! ### 2. `UCObliviousTransfer.Concrete` checks (`d23`, all 4 corruptions) -/

-- Explicit overhead and four-corruption `pvwOT` bounds on `d23` (`order d23 = 11`).
example : pvwBothHonestQueryOverhead 5 = 6 := rfl

example (κ : ℕ) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (draw : Computational.Sampler) (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R) :
    Game.advantage
        (Computational.sampled (exec (pvwOTProtocolIdeal schnorrDecodableGroups (fun _ => d23))
          A {0} Z) draw κ)
        (Computational.sampled (exec (fot Bool).toProtocol
          (compSim (pvwOTSimIdeal schnorrDecodableGroups (fun _ => d23)) A) {0} Z) draw κ) ≤ 0 ∧
      Game.advantage
          (Computational.sampled (exec (pvwOTProtocolIdeal schnorrDecodableGroups (fun _ => d23))
            A {0, 1} Z) draw κ)
          (Computational.sampled (exec (fot Bool).toProtocol
            (compSim (pvwOTSimIdeal schnorrDecodableGroups (fun _ => d23)) A) {0, 1} Z)
            draw κ) ≤ 0 := by
  refine ⟨?_, ?_⟩
  · exact pvwOT_corruptSender_indistinguishableWithin schnorrDecodableGroups (fun _ => d23)
      (by decide) A draw (fun _ (_ : Unit) _ => True) κ () Z trivial
  · exact pvwOT_corruptSender_indistinguishableWithin schnorrDecodableGroups (fun _ => d23)
      (by decide) A draw (fun _ (_ : Unit) _ => True) κ () Z trivial

example {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (draw : Computational.Sampler)
    {Res UCRes : Type} {WithinDDH : ℕ → Res → sg.DDHDistinguisher → Prop} {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (sg.ddhRealGame fun _ => PMF.pure d23) (sg.ddhRandomGame fun _ => PMF.pure d23)
      WithinDDH εDDH)
    (WithinUC : ℕ → UCRes → Environment 2 (OTInput Bool) (OTOutput Bool) Q R → Prop)
    (mapRes : ℕ → UCRes → Res)
    (hW1 : ∀ κ r Z, WithinUC κ r Z →
      WithinDDH κ (mapRes κ r)
        (pvwDDHDistinguisher schnorrDecodableGroups {1} (absorbAdversary {1} A Z) draw))
    (hW0 : ∀ κ r Z, WithinUC κ r Z →
      WithinDDH κ (mapRes κ r)
        (pvwDDHDistinguisher schnorrDecodableGroups ∅ (absorbAdversary ∅ A Z) draw)) :
    Game.IndistinguishableWithin
        (fun Z κ =>
          Computational.sampled
            (exec (pvwOTProtocolIdeal schnorrDecodableGroups (fun _ => d23)) A {1} Z) draw κ)
        (fun Z κ =>
          Computational.sampled
            (exec (fot Bool).toProtocol
              (compSim (pvwOTSimIdeal schnorrDecodableGroups (fun _ => d23)) A) {1} Z) draw κ)
        WithinUC (fun κ r => εDDH κ (mapRes κ r) + (11 : ℝ≥0)⁻¹) ∧
      Game.IndistinguishableWithin
        (fun Z κ =>
          Computational.sampled
            (exec (pvwOTProtocolIdeal schnorrDecodableGroups (fun _ => d23)) A ∅ Z) draw κ)
        (fun Z κ =>
          Computational.sampled
            (exec (fot Bool).toProtocol
              (compSim (pvwOTSimIdeal schnorrDecodableGroups (fun _ => d23)) A) ∅ Z) draw κ)
        WithinUC (fun κ r => εDDH κ (mapRes κ r) + (11 : ℝ≥0)⁻¹) :=
  ⟨pvwOT_corruptReceiver_indistinguishableWithin schnorrDecodableGroups (fun _ => d23)
      A draw hDDH WithinUC mapRes hW1,
    pvwOT_bothHonest_indistinguishableWithin schnorrDecodableGroups (fun _ => d23)
      A draw hDDH WithinUC mapRes hW0⟩

example (C : Finset (Fin 2)) (wire : WordInterface PVWExecSpec) (L : ℕ → List Bool → ℕ)
    {Res : Type} {WithinDDH : ℕ → Res → sg.DDHDistinguisher → Prop} {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (sg.ddhRealGame fun _ => PMF.pure d23) (sg.ddhRandomGame fun _ => PMF.pure d23)
      WithinDDH εDDH)
    (mapTime : ℕ → ℕ → Res) (mapTQ : ℕ → ℕ × ℕ → Res)
    (hT : (0 : Fin 2) ∉ C → ∀ κ t (Z : PVWEnvironment),
      Game.WithinTime encBool κ t
        (exec (pvwOTProtocolIdeal schnorrDecodableGroups (fun _ => d23))
          (dummyAdversary 2 _ _) C Z) →
      WithinDDH κ (mapTime κ t) (pvwDDHDistinguisher schnorrDecodableGroups C Z (fun _ => pure [])))
    (hTQ : (0 : Fin 2) ∉ C → ∀ κ r (Z : PVWEnvironment),
      @Game.WithinTimeAndQueries wire.Channel Bool wire.decEq encBool κ r
        (fun n z => (Z n z).lowerWith wire (L n z)) →
      WithinDDH κ
        (mapTQ κ (r.1, if (1 : Fin 2) ∈ C then r.2 else pvwBothHonestQueryOverhead r.2))
        (pvwDDHDistinguisher schnorrDecodableGroups C Z (fun _ => pure []))) :
    Game.IndistinguishableWithin
        (fun (Z : PVWEnvironment) κ =>
          (exec (pvwOTProtocolIdeal schnorrDecodableGroups (fun _ => d23))
            (dummyAdversary 2 _ _) C Z κ []).eval)
        (fun (Z : PVWEnvironment) κ =>
          (exec (fot Bool).toProtocol
            (pvwOTSimIdeal schnorrDecodableGroups (fun _ => d23)) C Z κ []).eval)
        (fun κ t (Z : PVWEnvironment) =>
          Game.WithinTime encBool κ t
            (exec (pvwOTProtocolIdeal schnorrDecodableGroups (fun _ => d23))
              (dummyAdversary 2 _ _) C Z))
        (fun κ t => if (0 : Fin 2) ∈ C then 0 else εDDH κ (mapTime κ t) + (11 : ℝ≥0)⁻¹) ∧
      Game.IndistinguishableWithin
        (fun (Z : PVWEnvironment) κ =>
          (exec (pvwOTProtocolIdeal schnorrDecodableGroups (fun _ => d23))
            (dummyAdversary 2 _ _) C Z κ []).eval)
        (fun (Z : PVWEnvironment) κ =>
          (exec (fot Bool).toProtocol
            (pvwOTSimIdeal schnorrDecodableGroups (fun _ => d23)) C Z κ []).eval)
        (fun κ (r : ℕ × ℕ) (Z : PVWEnvironment) =>
          @Game.WithinTimeAndQueries wire.Channel Bool wire.decEq encBool κ r
            (fun n z => (Z n z).lowerWith wire (L n z)))
        (fun κ r =>
          if (0 : Fin 2) ∈ C then 0
          else
            εDDH κ (mapTQ κ (r.1, if (1 : Fin 2) ∈ C then r.2 else pvwBothHonestQueryOverhead r.2))
              + (11 : ℝ≥0)⁻¹) :=
  ⟨pvwOT_dummy_withinTime schnorrDecodableGroups (fun _ => d23) C hDDH mapTime hT,
    pvwOT_dummy_withinTimeAndQueries schnorrDecodableGroups (fun _ => d23) C wire L hDDH
      mapTQ hTQ⟩

/-! ### 3. `JointStateSignature.Concrete` checks (`m = 2`) -/

private def emptySigEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR :=
  fun _ _ => pure true

example (C : Finset (Fin 2)) (κ : ℕ) (draw : Computational.Sampler) :
    Game.advantage
        (Computational.sampled
          (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv) draw κ)
        (Computational.sampled
          (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) C emptySigEnv) draw κ) ≤ 0 ∧
      Game.advantage
        (Computational.sampled
          (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv) draw κ)
        (Computational.sampled
          (exec (fsig.multiSession (Fin 2)).toProtocol
            (compSim (jucSigSim 2) (dummyAdversary 2 _ _)) C emptySigEnv) draw κ) ≤ 0 := by
  refine ⟨?_, ?_⟩
  · exact jucSig_dummy_indistinguishableWithin 2 C draw
      (fun _ (_ : Unit) _ => True) κ () emptySigEnv trivial
  · exact jucSig_indistinguishableWithin 2 (dummyAdversary 2 _ _) C draw
      (fun _ (_ : Unit) _ => True) κ () emptySigEnv trivial

-- Concrete `Game.WithinTime encBool` and `.Tests` bounds on `emptySigEnv` (`m = 2`).
example (κ : ℕ) (C : Finset (Fin 2)) :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv κ []).eval = PMF.pure true ∧
      ∃ t, Game.WithinTime encBool κ t
          (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv) ∧
        Game.advantage
          ((exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv κ []).eval)
          ((exec (fsig.multiSession (Fin 2)).toProtocol
            (compSim (jucSigSim 2) (dummyAdversary 2 _ _)) C emptySigEnv κ []).eval) ≤ 0 := by
  have heval : ∀ n z,
      (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv n z).eval =
        (pure true : ProbComp Bool).eval := by
    intro n z
    suffices h :
        PMF.map (fun _ => true) (corruptRouter C (jucSigProtocol 2 n C)).init.eval =
          PMF.pure true by
      simpa [exec_dummyAdversary, Machine.run, Machine.link, emptySigEnv, ProbComp.eval_map,
        ProbComp.eval_pure] using h
    exact _root_.PMF.map_const _ true
  have hppt : IsPPTOn (encProd encUnary encBits) encBool (fun _ => pure true) :=
    (ComputableInPolyTime.const (β := Bool) true).isPPTOn
  obtain ⟨T, hPB, hT⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨c, d, hle⟩ := hPB.exists_le
  let t : ℕ → ℕ → ℕ := fun n m => c * (2 * n + m + 4) ^ d
  have hWT : Game.WithinTime encBool κ (t κ 0)
      (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv) := by
    refine ⟨t, fun m hm => by dsimp only [t]; rw [Nat.eq_zero_of_le_zero hm, Nat.add_zero], ?_⟩
    refine (ComputesInTimeOn.congr (program' := fun p : ℕ × List Bool =>
        exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv p.1 p.2)
      hT (fun p => (heval p.1 p.2).symm)).mono fun p => ?_
    exact (hle p).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len) d))
  exact ⟨by simpa [ProbComp.eval_pure] using heval κ [], t κ 0, hWT,
    jucSig_withinTime_indistinguishableWithin 2 (dummyAdversary 2 _ _) C κ (t κ 0) emptySigEnv hWT⟩

example (C : Finset (Fin 2)) (draw : Computational.Sampler) (κ : ℕ) :
    (jucSigSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
        (dummyAdversary 2 _ _) C emptySigEnv →
      Game.advantage
        (Computational.sampled
          (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C emptySigEnv) draw κ)
        (Computational.sampled
          (exec (fsig.multiSession (Fin 2)).toProtocol
            (compSim (jucSigSim 2) (dummyAdversary 2 _ _)) C emptySigEnv) draw κ) ≤ 0 :=
  fun hT => jucSig_tests_indistinguishableWithin 2 (jucRealNetPort 2) (dummyAdversary 2 _ _) C draw
    κ () emptySigEnv hT

end CslibFrontierTests.Crypto.UCPkeOtJucConcrete
