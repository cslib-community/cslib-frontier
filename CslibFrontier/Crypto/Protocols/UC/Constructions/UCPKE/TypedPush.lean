/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Lifting UC Public-Key Encryption (`UCPKE`) to `UC.TypedPush`

Lifts `UCPKE` (`pkeProtocol`, `fpke`, `pkeSim`, `compSim (pkeSim E) A`) across
`UCPKE.{Realize,Concrete,ExecCut,Reduction}` into the statically typed pull-to-push bridge
(`TypedPush.{PullBridge,PullBridgeConcrete,Concrete}`; original work toward `#8377`, `#11047`).

* **Scope & caveats:** applies strictly to embedded pull wrappers (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`), not native push components. No ITM UC equivalence and no IND-CPA claim (`UCPKE`
  uses single-challenge `INDCCA2On`, `WordINDCCA2`, or Cramer-Shoup DDH + CR). Inherits `fpke`'s
  differences from Canetti-Herzog App. B.2 Fig. 14, sealed-coin corruption (`0 ∈ C`, `C = {1}`),
  uncapped `pkeTargetProfile` (`#10521`) on `typedPush_of_pkeProtocol_realize`,
  `AdversaryRequestCostBounded`/`HasPolyRequestCost` on `pkeExecCutSource`, and
  `PKESavedCoinWithin`'s conditional transfer caveat on `_of_reduction_within`.
* **Budgets:** `pkeSim E κ C` makes at most `2` external queries per activation (refuting `1`) with
  no coin-draw bound on `E`, so `compSim (pkeSim E) A κ C` scales `tA` to `tA * 2` external queries.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Component budgets, reachable-run bounds, and completion -/

/-- Total call budget (private coin draws only) for `pkeProtocol E κ C`. -/
theorem pkeProtocol_isBounded {E : WordPKEScheme} {κ tK tE : ℕ}
    (hK : (E.keyGen κ).IsQueryBounded tK)
    (hEnc : ∀ pk m, (E.encrypt κ pk m).IsQueryBounded tE) (C : Finset (Fin 2)) :
    (pkeProtocol E κ C).IsBounded (max tK tE) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | (_ | _) <;> dsimp only [pkeProtocol, StateT.run]
  · by_cases hi : i = 0
    · rcases x with _ | ⟨_, _⟩ | _ | _ <;> simp only [hi, ↓reduceIte]
      · split_ifs
        · exact ((Machine.isQueryBounded_sample hK).bind fun _ => .pure _ 0).mono (le_max_left _ _)
        · exact .pure _ _
      · exact .pure _ _
      · split_ifs <;> exact .pure _ _
      · rcases s.ready0 with _ | _ | _ <;> try exact .pure _ _
        rcases s.keys with _ | ⟨_, _⟩ <;> exact .pure _ _
    · rcases x with _ | ⟨pk', m⟩ | _ | _ <;> simp only [hi, ↓reduceIte] <;> try exact .pure _ _
      split_ifs
      · exact ((Machine.isQueryBounded_sample (hEnc pk' m)).bind fun _ => .pure _ 0).mono
          (le_max_right _ _)
      · exact .pure _ _
  · rcases s.pending0 with _ | (_ | _) <;> exact .pure _ _
  · rcases s.pending1 with _ | _ <;> exact .pure _ _

/-- Per-activation external-query budget `2` for `pkeSim E κ C`, independent of `E`'s coin cost. -/
theorem pkeSim_isExtQueryBounded (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    (pkeSim E κ C).IsExtQueryBounded 2 := by
  have hq (x : RoutedNetQ 2 PKEInput PKEBackQ) : ProbOracleComp.IsQueryBounded
      (queryNet (NetR := RoutedNetR PKEOutput PKEBackR) x) 1 :=
    OracleComp.IsCostBounded.query (Sum.inr x)
  have hs (α) (m : ProbComp α) := ProbOracleComp.IsQueryBounded.sample
    (spec := netSpec (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) m
  intro q s
  rcases q with ⟨i, x⟩ | (_ | _) <;> dsimp only [pkeSim, StateT.run]
  · refine ((hq _).bind (m := 1) fun r => ?_).mono (by omega)
    rcases r with _ | _ <;> exact .pure _ 1
  · refine ((hq _).bind (m := 1) fun r => ?_).mono (by omega)
    rcases r with _ | ((_ | (_ | _ | _)) | _ | _) <;> try exact .pure _ 1
    · simpa only [Nat.zero_add] using (hs _ (E.keyGen κ)).bind fun _ => (hq _).bind_pure
    · exact (hq _).bind_pure
    · exact (hq _).bind_pure
  · refine ((hq _).bind (m := 1) fun r => ?_).mono (by omega)
    rcases r with _ | (_ | (_ | ⟨pk', m'⟩) | _) <;> try exact .pure _ 1
    simpa only [Nat.zero_add] using (hs _ (E.encrypt κ pk' m')).bind fun _ => (hq _).bind_pure

private theorem exists_isQueryBounded_of_sample_bind {ι α β : Type} {spec : OracleSpec ι}
    {m : ProbComp α} {f : α → ProbOracleComp spec β}
    (h : ProbOracleComp.IsQueryBounded (ProbOracleComp.sample m >>= f) 0) :
    ∃ a, ProbOracleComp.IsQueryBounded (f a) 0 := by
  induction m using OracleComp.induction with
  | pure a => exact ⟨a, h⟩
  | query_bind k cont ih =>
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 ⟨0, Nat.succ_pos k⟩
    exact ih ⟨0, Nat.succ_pos k⟩ h1

/-- Sharpness of `pkeSim_isExtQueryBounded`: `.inr .deliver0` from `none` makes two queries. -/
theorem not_isExtQueryBounded_one_pkeSim (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    ¬ (pkeSim E κ C).IsExtQueryBounded 1 := by
  intro h
  have h0 := h (.inr .deliver0) none
  dsimp only [pkeSim, StateT.run, queryNet] at h0
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).2 (.inr (.pending0 (some .keyGen)))
  simp only [Sum.elim_inr, Nat.sub_self] at h1
  obtain ⟨_, h2⟩ := exists_isQueryBounded_of_sample_bind h1
  have h3 := (OracleComp.IsCostBounded.liftBind_iff.mp h2).1
  simp only [Sum.elim_inr] at h3
  omega

/-- Composing `pkeSim E` scales any `tA`-external-query adversary to `tA * 2` external queries. -/
theorem isExtQueryBounded_compSim_pkeSim {Q R : Type} (E : WordPKEScheme)
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R} {κ tA : ℕ} {C : Finset (Fin 2)}
    (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (pkeSim E) A κ C).IsExtQueryBounded (tA * 2) :=
  hA.comp (pkeSim_isExtQueryBounded E κ C)

/-- Reachable-run total sampling budget for `ucTypedPushSystem (pkeProtocol E) A C Z κ`. -/
theorem isQueryBounded_run_ucTypedPushSystem_pkeProtocol {E : WordPKEScheme} {Q R : Type}
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R} {C : Finset (Fin 2)}
    {Z : Environment 2 PKEInput PKEOutput Q R} {κ tK tE tA tZ : ℕ} {z : List Bool}
    (hK : (E.keyGen κ).IsQueryBounded tK) (hEnc : ∀ pk m, (E.encrypt κ pk m).IsQueryBounded tE)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (pkeProtocol E) A C Z κ) z fuel).IsQueryBounded
      (tA + max tK tE + fuel * max tZ (max tA (max tK tE))) :=
  isQueryBounded_run_ucTypedPushSystem (pkeProtocol_isBounded hK hEnc C) hA hZ fuel

/-- Reachable-run total sampling budget for `fpke` paired with `compSim (pkeSim E) A`. -/
theorem isQueryBounded_run_ucTypedPushSystem_fpke_compSim {E : WordPKEScheme} {Q R : Type}
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R} {C : Finset (Fin 2)}
    {Z : Environment 2 PKEInput PKEOutput Q R} {κ tK tE tA tZ : ℕ} {z : List Bool}
    (hK : (E.keyGen κ).IsQueryBounded tK) (hEnc : ∀ pk m, (E.encrypt κ pk m).IsQueryBounded tE)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (fpke E.validMsg E.dummy).toProtocol
      (compSim (pkeSim E) A) C Z κ) z fuel).IsQueryBounded
      (ucCompSimBound (max tK tE + 2) tA + fuel * max tZ (ucCompSimBound (max tK tE + 2) tA)) := by
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem
    (fpke_isBounded E.validMsg E.dummy κ C) (hA.comp (pkeSim_isBounded hK hEnc C)) hZ fuel

/-- Zero timeout probability for `fpke` with `pkeSim E` at fuel `ucPullBridgeFuel bZ 2`. -/
theorem eval_run_ucTypedPushSystem_fpke_pkeSim_none_eq_zero (E : WordPKEScheme) (C : Finset (Fin 2))
    (Z : Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
    (κ : ℕ) (z : List Bool) {bZ fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ 2 ≤ fuel) : (run (ucTypedPushSystem (fpke E.validMsg
      E.dummy).toProtocol (pkeSim E) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero (fpke E.validMsg E.dummy).toProtocol (pkeSim E) C Z κ z
    hZ (pkeSim_isExtQueryBounded E κ C) hfuel

/-- Zero timeout probability for `fpke` with `compSim (pkeSim E) A` at `ucPullBridgeFuel`. -/
theorem eval_run_ucTypedPushSystem_fpke_compSim_none_eq_zero {E : WordPKEScheme} {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 PKEInput PKEOutput Q R) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (tA * 2) ≤ fuel) :
    (run (ucTypedPushSystem (fpke E.validMsg E.dummy).toProtocol
      (compSim (pkeSim E) A) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero (fpke E.validMsg E.dummy).toProtocol
    (compSim (pkeSim E) A) C Z κ z hZ (isExtQueryBounded_compSim_pkeSim E hA) hfuel

/-! ### 2. Pull-to-push game adapters and exact 1CCA identity -/

/-- Auxiliary-averaged `Game` view of `ucTypedPushSystem`, matching `UC.Computational.sampled`. -/
@[expose] noncomputable def ucTypedPushSampled {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : Computational.Sampler) (κ : ℕ) : Game :=
  (draw κ).eval.bind fun aux => ucTypedPushGame π A fuel ⟨C, Z, aux⟩ κ

/-- `ucTypedPushSampled` equals `UC.Computational.sampled` once fuel meets `ucPullBridgeFuel`. -/
theorem ucTypedPushSampled_eq_sampled {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : Computational.Sampler) {κ tA : ℕ}
    (hA : (A κ C).IsExtQueryBounded tA) (hsuff : ∀ aux ∈ (draw κ).eval.support,
    ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ aux) bZ ∧ ucPullBridgeFuel bZ tA ≤ fuel κ aux) :
    ucTypedPushSampled π A C Z fuel draw κ = Computational.sampled (UC.exec π A C Z) draw κ :=
  PMF.bind_congr_on_support _ _ _ fun aux haux => by
    obtain ⟨bZ, hZ, hfuel⟩ := hsuff aux haux
    exact ucTypedPushGame_eq_ucGame π A fuel hZ hA hfuel

private theorem ucPullBridgeFuel_mono_adv {bZ t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ucPullBridgeFuel bZ t₁ ≤ ucPullBridgeFuel bZ t₂ := by
  unfold ucPullBridgeFuel
  nlinarith

/-- Fuel-sufficiency predicate matching both real (`fuel₁`) and ideal (`fuel₂`) sampled runs. -/
@[expose] def PKETypedPushFuelWithin {Q R : Type} (C : Finset (Fin 2))
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (draw : Computational.Sampler) (fuel₁ fuel₂ : ℕ → List Bool → ℕ)
    (κ : ℕ) (Z : Environment 2 PKEInput PKEOutput Q R) : Prop :=
  ∃ tA, (A κ C).IsExtQueryBounded tA ∧
    ∀ aux ∈ (draw κ).eval.support,
      ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ aux) bZ ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ aux ∧ ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂ κ aux

private theorem sampled_eq_pair {E : WordPKEScheme} {Q R : Type}
    {F : Protocol 2 PKEInput PKEOutput PKEBackQ PKEBackR}
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R}
    {C : Finset (Fin 2)} {Z : Environment 2 PKEInput PKEOutput Q R}
    {draw : Computational.Sampler} {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {κ : ℕ}
    (hf : PKETypedPushFuelWithin C A draw fuel₁ fuel₂ κ Z) :
    ucTypedPushSampled (pkeProtocol E) A C Z fuel₁ draw κ =
        Computational.sampled (UC.exec (pkeProtocol E) A C Z) draw κ ∧
      ucTypedPushSampled F (compSim (pkeSim E) A) C Z fuel₂ draw κ =
        Computational.sampled (UC.exec F (compSim (pkeSim E) A) C Z) draw κ := by
  obtain ⟨tA, hA, hsuff⟩ := hf
  exact ⟨ucTypedPushSampled_eq_sampled _ _ _ _ _ _ hA fun aux h =>
      let ⟨bZ, hZ, hf1, _⟩ := hsuff aux h; ⟨bZ, hZ, hf1⟩,
    ucTypedPushSampled_eq_sampled _ _ _ _ _ _ (isExtQueryBounded_compSim_pkeSim E hA) fun aux h =>
      let ⟨bZ, hZ, _, hf2⟩ := hsuff aux h; ⟨bZ, hZ, hf2⟩⟩

/-- Exact multiplicative 1CCA identity lifted to `ucTypedPushSampled` for `0 ∉ C`. -/
theorem typedPush_advantage_pkeProtocol_eq_cca2 {E : WordPKEScheme} (hCorr : E.Correct) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (Z : Environment 2 PKEInput PKEOutput Q R) (L : List Bool → ℕ)
    (draw : Computational.Sampler) (clk decBound : ℕ → List Bool → ℕ) (hops : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {κ : ℕ}
    (hf : PKETypedPushFuelWithin C A draw fuel₁ fuel₂ κ Z)
    (hdummyValid : ∀ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true)
    (hdummyIdem : ∀ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m)
    (hsaved : ∀ aux, aux ∈ (draw κ).eval.support → ∀ (Store : Type)
      (oracle : pkeExecWire.Channel × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> (absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L aux)) s =
        (BitString.uniformList (clk κ aux)).bind fun coins => ProbOracleComp.runWith oracle
          (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
            coins (encProd encUnary encBits (κ, aux))) s)
    (hfitR : ∀ aux, aux ∈ (draw κ).eval.support → ∀ s0,
      s0 ∈ (corruptRouter C (pkeProtocol E κ C)).init.eval.support →
      RepliesFitOn (corruptRouter C (pkeProtocol E κ C)) WordInterface.empty pkeExecWire 0 (L aux)
        (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (absorbAdversary C A Z κ aux) s0 ())
    (hfitI : ∀ aux, aux ∈ (draw κ).eval.support → ∀ s0,
      s0 ∈ (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).init.eval.support →
      RepliesFitOn (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C)
        WordInterface.empty pkeExecWire 0 (L aux)
        (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (absorbAdversary C A Z κ aux) s0 ())
    (hqb : ∀ aux, aux ∈ (draw κ).eval.support →
      ((absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L aux)).IsQueryBounded (hops κ))
    (hdecSat : ∀ keys, keys ∈ (E.keyGen κ).eval.support → ∀ c,
      (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    let adv := pkeCCA2Adversary E C draw clk decBound machine hops
    Game.advantage (ucTypedPushSampled (pkeProtocol E) A C Z fuel₁ draw κ)
      (ucTypedPushSampled (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A)
        C Z fuel₂ draw κ) = dyadicSize (hops κ) * Game.advantage
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
          adv true κ).eval := by
  obtain ⟨hR, hI⟩ := sampled_eq_pair (E := E) (F := (fpke E.validMsg E.dummy).toProtocol) hf
  rw [hR, hI]
  exact advantage_pkeProtocol_eq_cca2 hCorr A h0 Z L draw clk decBound hops machine κ
    hdummyValid hdummyIdem hsaved hfitR hfitI hqb hdecSat

/-! ### 3. Concrete `Game.IndistinguishableWithin` lifts -/

/-- Exact zero-error `ucTypedPushGame` equality when `0 ∈ C` (sealed-key corruption). -/
theorem typedPush_pkeProtocol_corruptDecryptor_eq (E : WordPKEScheme) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R) {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    {κ bZ tA : ℕ} {test : UCTest 2 PKEInput PKEOutput Q R} (h0 : (0 : Fin 2) ∈ test.corrupted)
    (hZ : ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ)
    (hA : (A κ test.corrupted).IsExtQueryBounded tA)
    (hf1 : ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux)
    (hf2 : ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂ κ test.aux) : ucTypedPushGame (pkeProtocol E) A
      fuel₁ test κ = ucTypedPushGame (fpke E.validMsg E.dummy).toProtocol
      (compSim (pkeSim E) A) fuel₂ test κ := by
  rw [ucTypedPushGame_eq_ucGame (pkeProtocol E) A fuel₁ hZ hA hf1,
    ucTypedPushGame_eq_ucGame (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A)
      fuel₂ hZ (isExtQueryBounded_compSim_pkeSim E hA) hf2]
  exact eval_exec_pkeProtocol_of_mem E A h0 test.env κ test.aux

/-- Unconditional zero-error `Game.IndistinguishableWithin` on `ucTypedPushSampled` when `0 ∈ C`. -/
theorem typedPush_pkeProtocol_corruptDecryptor_indistinguishableWithin (E : WordPKEScheme)
    {Q R : Type} (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (draw : Computational.Sampler)
    (fuel₁ fuel₂ : ℕ → List Bool → ℕ) {UCRes : Type*}
    (Within : ℕ → UCRes → Environment 2 PKEInput PKEOutput Q R → Prop) :
    Game.IndistinguishableWithin (fun Z κ => ucTypedPushSampled (pkeProtocol E) A C Z fuel₁ draw κ)
      (fun Z κ => ucTypedPushSampled (fpke E.validMsg E.dummy).toProtocol
        (compSim (pkeSim E) A) C Z fuel₂ draw κ)
      (fun κ r Z => Within κ r Z ∧ PKETypedPushFuelWithin C A draw fuel₁ fuel₂ κ Z)
      (fun _ _ => 0) := by
  intro κ r Z ⟨hW, hf⟩
  obtain ⟨hR, hI⟩ := sampled_eq_pair (E := E) (F := (fpke E.validMsg E.dummy).toProtocol) hf
  dsimp only
  rw [hR, hI]
  exact pkeProtocol_corruptDecryptor_indistinguishableWithin E A h0 draw Within κ r Z hW

/-- Conditional 1CCA transfer step lifted to `ucTypedPushSampled` (`PKESavedCoinWithin`). -/
theorem typedPush_pkeProtocol_indistinguishableWithin_of_reduction_within {E : WordPKEScheme}
    (hdummyValid : ∀ κ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true)
    (hdummyIdem : ∀ κ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m)
    (hCorr : E.Correct) {Q R : Type} (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (C : Finset (Fin 2)) (draw : Computational.Sampler) (fuel₁ fuel₂ : ℕ → List Bool → ℕ)
    {Res UCRes : Type*} {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop}
    {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ => (Encryption.cca2GameOn E.validPair encBits
        E.keyGen E.encrypt E.decrypt adv false κ).eval)
      (fun adv κ => (Encryption.cca2GameOn E.validPair encBits
        E.keyGen E.encrypt E.decrypt adv true κ).eval) WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    Game.IndistinguishableWithin (fun Z κ => ucTypedPushSampled (pkeProtocol E) A C Z fuel₁ draw κ)
      (fun Z κ => ucTypedPushSampled (fpke E.validMsg E.dummy).toProtocol
        (compSim (pkeSim E) A) C Z fuel₂ draw κ)
      (fun κ r Z => PKESavedCoinWithin E C A draw WithinCCA mapRes hops κ r Z ∧
        PKETypedPushFuelWithin C A draw fuel₁ fuel₂ κ Z)
      (fun κ r => if (0 : Fin 2) ∈ C then 0 else dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) := by
  intro κ r Z ⟨hW, hf⟩
  obtain ⟨hR, hI⟩ := sampled_eq_pair (E := E) (F := (fpke E.validMsg E.dummy).toProtocol) hf
  dsimp only
  rw [hR, hI]
  exact pkeProtocol_indistinguishableWithin_of_reduction_within hdummyValid hdummyIdem hCorr A C
    draw hCCA mapRes hops κ r Z hW

/-- Conditional algebraic 1CCA transfer step specialized to `WordINDCCA2` and `fpkeWord`. -/
theorem typedPush_pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R) (C : Finset (Fin 2))
    (draw : Computational.Sampler) (fuel₁ fuel₂ : ℕ → List Bool → ℕ) {Res UCRes : Type*}
    {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop} {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits keyGen encrypt decrypt adv false κ).eval)
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits keyGen encrypt decrypt adv true κ).eval) WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Game.IndistinguishableWithin (fun Z κ => ucTypedPushSampled (pkeProtocol E) A C Z fuel₁ draw κ)
      (fun Z κ => ucTypedPushSampled fpkeWord.toProtocol (compSim (pkeSim E) A) C Z fuel₂ draw κ)
      (fun κ r Z => PKESavedCoinWithin E C A draw WithinCCA mapRes hops κ r Z ∧
        PKETypedPushFuelWithin C A draw fuel₁ fuel₂ κ Z)
      (fun κ r => if (0 : Fin 2) ∈ C then 0 else dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) := by
  let E : WordPKEScheme := { keyGen, encrypt, decrypt }
  exact typedPush_pkeProtocol_indistinguishableWithin_of_reduction_within
    (fun _ _ _ => rfl) (fun _ m _ => by simp) hCorr A C draw fuel₁ fuel₂
    (wordPKEScheme_validPair (keyGen := keyGen) (encrypt := encrypt) (decrypt := decrypt) ▸ hCCA)
    mapRes hops

/-! ### 4. Asymptotic realizations and `Profile.execCut` transfers -/

/-- Bundled `Profile.execCut` conclusion: target admission, closeness, and strict-PPT laws. -/
@[expose] def PKETypedPushExecCutBundle {Q R : Type} (control : WordPort Q R)
    (E : WordPKEScheme) (F : Protocol 2 PKEInput PKEOutput PKEBackQ PKEBackR)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (S : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 PKEInput PKEOutput Q R)
    (f : ℕ → List Bool → ℕ) : Prop :=
  (pkeExecCutTarget E.validMsg E.dummy control).Tests pkePartyPort control S C Z ∧
    Computational.Close (fun κ z => exec (ucTypedPushSystem (pkeProtocol E) A C Z κ) z (f κ z))
      (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (f κ z)) ∧
    IsPPT encBool (fun κ z => exec (ucTypedPushSystem (pkeProtocol E) A C Z κ) z (f κ z)) ∧
    IsPPT encBool (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (f κ z))

private theorem typedPush_close_compSim_pkeSim {E : WordPKEScheme} {Q R : Type}
    {F : Protocol 2 PKEInput PKEOutput PKEBackQ PKEBackR}
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R} {C : Finset (Fin 2)}
    {Z : Environment 2 PKEInput PKEOutput Q R} (hclose : Computational.Close
      (UC.exec (pkeProtocol E) A C Z) (UC.exec F (compSim (pkeSim E) A) C Z))
    {bZ f : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ f κ z) :
    Computational.Close (fun κ z => exec (ucTypedPushSystem (pkeProtocol E) A C Z κ) z (f κ z))
      (fun κ z => exec (ucTypedPushSystem F (compSim (pkeSim E) A) C Z κ) z (f κ z)) :=
  typedPush_of_close hclose hZ hA (fun κ => isExtQueryBounded_compSim_pkeSim E (hA κ))
    (fun κ z => (ucPullBridgeFuel_mono_adv (by omega : tA κ ≤ tA κ * 2)).trans (hf κ z)) hf

private theorem isPPT_typedPush_of_eq {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR} {bZ f : ℕ → List Bool → ℕ}
    {tA : ℕ → ℕ} (hppt : IsPPT encBool (UC.exec π A C Z))
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ f κ z) :
    IsPPT encBool (fun κ z => exec (ucTypedPushSystem π A C Z κ) z (f κ z)) :=
  hppt.congr fun κ z => (eval_exec_ucTypedPushSystem π A C Z κ z (hZ κ z) (hA κ) (hf κ z)).symm

private theorem pkeExecCut_bundle_of_witness {E : WordPKEScheme} {Q R : Type}
    {control : WordPort Q R} {source : Computational.Profile 2 PKEInput PKEOutput PKENetQ Unit Q R}
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R}
    (hnet : source.network = pkeRealNetPort) (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (hA : source.Eligible control A) (w : Computational.Witness pkePartyPort control source
      (pkeExecCutTarget E.validMsg E.dummy control) (pkeProtocol E)
      (fpke E.validMsg E.dummy).toProtocol A (compSim (pkeSim E) A))
    {C : Finset (Fin 2)} {Z : Environment 2 PKEInput PKEOutput Q R}
    (hZadm : source.Tests pkePartyPort control A C Z)
    (hRcap : Computational.ExecCap pkePartyPort pkeNetPort control (pkeProtocol E) A C Z)
    {bZ f : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ f κ z) :
    PKETypedPushExecCutBundle control E (fpke E.validMsg E.dummy).toProtocol
      A (compSim (pkeSim E) A) C Z f := by
  have hA' : A.IsPPT pkeRealNetPort control := by
    rw [← hnet]
    exact hA.1
  have hRppt := isPPT_exec_of_reachable (WordPort.computable_partyIndex pkeInputPort)
    (pkeProtocol_isPPT hPPT hLeak.validMsg) hA' hZadm.1 C hRcap.1 hRcap.2
  have hIppt := w.isPPT_ideal_exec rfl (fun ht => ht.2)
    (WordPort.computable_partyIndex pkeInputPort)
    (fpke_isPPT E.validMsg E.dummy hLeak.validMsg hLeak.dummy).toProtocol hZadm
  exact ⟨w.carry C Z hZadm, typedPush_close_compSim_pkeSim (w.close C Z hZadm) hZ hAext hf,
    isPPT_typedPush_of_eq hRppt hZ hAext
      (fun κ z => (ucPullBridgeFuel_mono_adv (by omega : tA κ ≤ tA κ * 2)).trans (hf κ z)),
    isPPT_typedPush_of_eq hIppt hZ (fun κ => isExtQueryBounded_compSim_pkeSim E (hAext κ)) hf⟩

/-- Lift `witness_pkeProtocol` over `pkeSourceProfile` (uncapped `pkeTargetProfile`, `#10521`). -/
theorem typedPush_of_pkeProtocol_realize {E : WordPKEScheme}
    (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeSourceProfile E control).Eligible control A)
    {C : Finset (Fin 2)} {Z : Environment 2 PKEInput PKEOutput Q R}
    (hZadm : (pkeSourceProfile E control).Tests pkePartyPort control A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (pkeProtocol E) A C Z κ) z (fuel κ z))
      (fun κ z => exec (ucTypedPushSystem (fpke E.validMsg E.dummy).toProtocol
        (compSim (pkeSim E) A) C Z κ) z (fuel κ z)) :=
  typedPush_close_compSim_pkeSim
    ((witness_pkeProtocol hPPT hLeak hCorr hCCA control A hA).close C Z hZadm) hZ hAext hfuel

/-- Lift `witness_pkeProtocol_execCut_dummy` (`dummyAdversary`, `pkeSim E`) to `UC.TypedPush`. -/
theorem typedPush_of_pkeProtocol_execCut_dummy {E : WordPKEScheme}
    (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {C : Finset (Fin 2)}
    {Z : Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)}
    (hZadm : (pkeExecCutSource pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) C Z)
    {bZ : ℕ → List Bool → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) 2 ≤ fuel κ z) :
    PKETypedPushExecCutBundle pkeRealNetPort E (fpke E.validMsg E.dummy).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      (pkeSim E) C Z fuel := by
  let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
  have w := witness_pkeProtocol_execCut_dummy hPPT hLeak hCorr hCCA
  have hD := pkeExecCutSource_eligible_dummy
  have hDext : ∀ κ, (D κ C).IsExtQueryBounded 1 := fun _ => Machine.isExtQueryBounded_id _
  have hSext : ∀ κ, (pkeSim E κ C).IsExtQueryBounded 2 := fun κ => pkeSim_isExtQueryBounded E κ C
  have hRcap := execCap_pkeProtocol_of_cost hPPT hD.1 hD.2 C Z hZadm.2
  have hRppt := isPPT_exec_of_reachable (WordPort.computable_partyIndex pkeInputPort)
    (pkeProtocol_isPPT hPPT hLeak.validMsg) hD.1 hZadm.1 C hRcap.1 hRcap.2
  have hIppt := isPPT_ideal_exec_pkeProtocol_dummy_execCut hPPT hLeak.validMsg hLeak.dummy C hZadm
  have hf1 : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel κ z :=
    fun κ z => (ucPullBridgeFuel_mono_adv (by omega : 1 ≤ 2)).trans (hfuel κ z)
  exact ⟨w.carry C Z hZadm, typedPush_of_close (w.close C Z hZadm) hZ hDext hSext hf1 hfuel,
    isPPT_typedPush_of_eq hRppt hZ hDext hf1, isPPT_typedPush_of_eq hIppt hZ hSext hfuel⟩

/-- Lift `witness_pkeProtocol_execCut` into `UC.TypedPush` for any `pkeExecCutSource` adversary. -/
theorem typedPush_of_pkeProtocol_execCut {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (hCorr : E.Correct) (hCCA : Encryption.INDCCA2On E.validPair encBits encBits
      E.keyGen E.encrypt E.decrypt) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A) {C : Finset (Fin 2)}
    {Z : Environment 2 PKEInput PKEOutput Q R} {bZ f : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZadm : (pkeExecCutSource control).Tests pkePartyPort control A C Z)
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ f κ z) :
    PKETypedPushExecCutBundle control E (fpke E.validMsg E.dummy).toProtocol
      A (compSim (pkeSim E) A) C Z f :=
  pkeExecCut_bundle_of_witness rfl hPPT hLeak hA
    (witness_pkeProtocol_execCut hPPT hLeak hCorr hCCA control A hA) hZadm
    (execCap_pkeProtocol_of_cost hPPT hA.1 hA.2 C Z hZadm.2) hZ hAext hf

/-- Lift `witness_pkeProtocol_wordINDCCA2_execCut` into `UC.TypedPush` targeting `fpkeWord`. -/
theorem typedPush_of_pkeProtocol_wordINDCCA2_execCut {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hDecrypt : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    (hCCA : Encryption.WordINDCCA2 keyGen encrypt decrypt) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A) {C : Finset (Fin 2)}
    {Z : Environment 2 PKEInput PKEOutput Q R} {bZ f : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZadm : (pkeExecCutSource control).Tests pkePartyPort control A C Z)
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ f κ z) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    PKETypedPushExecCutBundle control E fpkeWord.toProtocol A (compSim (pkeSim E) A) C Z f := by
  let E : WordPKEScheme := { keyGen, encrypt, decrypt }
  have hLeak : E.LeakagePPT :=
    ⟨.const true, by realize_ppt [E], fun _ _ _ => rfl, fun _ m _ => by simp [E]⟩
  exact pkeExecCut_bundle_of_witness rfl ⟨hKeyGen, hEncrypt, hDecrypt⟩ hLeak hA
    (witness_pkeProtocol_wordINDCCA2_execCut hKeyGen hEncrypt hDecrypt hCorr hCCA control A hA)
    hZadm (execCap_pkeProtocol_of_cost ⟨hKeyGen, hEncrypt, hDecrypt⟩ hA.1 hA.2 C Z hZadm.2)
    hZ hAext hf

/-- Lift `witness_cramerShoup_execCut` into `UC.TypedPush` under DDH and collision resistance. -/
theorem typedPush_of_cramerShoup_execCut {F : DecodablePrimeOrderGroupFamily}
    {H : (F.Desc × List Bool) × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd F.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
      (fun _ p => F.toPrimeOrderGroupFamily.isCramerShoupHashInput false F.isElem p.1))
    {Q R : Type} (control : WordPort Q R) (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeExecCutSource control).Eligible control A) {C : Finset (Fin 2)}
    {Z : Environment 2 PKEInput PKEOutput Q R} {bZ f : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZadm : (pkeExecCutSource control).Tests pkePartyPort control A C Z)
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ f κ z) :
    let E := cramerShoupWordPKEScheme F H d keyLen
    PKETypedPushExecCutBundle control E (fpke E.validMsg E.dummy).toProtocol
      A (compSim (pkeSim E) A) C Z f := by
  have hPPT := cramerShoupWordPKEScheme_isPPT hH hd hkeyLen
  exact pkeExecCut_bundle_of_witness rfl hPPT (cramerShoupWordPKEScheme_leakagePPT H keyLen hd) hA
    (witness_cramerShoup_execCut hH hd hkeyLen hDDH hCR control A hA) hZadm
    (execCap_pkeProtocol_of_cost hPPT hA.1 hA.2 C Z hZadm.2) hZ hAext hf

/-- Lift matched `Profile.execCut` emulation (`#10521`-safe) for `OutputBounded` schemes. -/
theorem typedPush_of_pkeProtocol_boundedEmulation {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (hCorr : E.Correct) (hOB : E.OutputBounded)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R) (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (Computational.Profile.execCut pkePartyPort pkeNetPort control (pkeProtocol E)).Eligible
      control A) {C : Finset (Fin 2)} {Z : Environment 2 PKEInput PKEOutput Q R}
    (hZadm : (Computational.Profile.execCut pkePartyPort pkeNetPort control (pkeProtocol E)).Tests
      pkePartyPort control A C Z) {bZ f : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ f κ z) :
    PKETypedPushExecCutBundle control E (fpke E.validMsg E.dummy).toProtocol
      A (compSim (pkeSim E) A) C Z f :=
  pkeExecCut_bundle_of_witness rfl hPPT hLeak hA
    (witness_pkeProtocol_execCut_of_outputBounded hPPT hLeak hCorr hOB hCCA control A hA) hZadm
    hZadm.2 hZ hAext hf

/-- Lift matched `Profile.execCut` Cramer-Shoup emulation over `schnorrDecodableGroups`. -/
theorem typedPush_of_cramerShoup_boundedEmulation
    {H : (schnorrDecodableGroups.Desc × List Bool) × List Bool → List Bool}
    {d : ℕ → schnorrDecodableGroups.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd schnorrDecodableGroups.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary schnorrDecodableGroups.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd schnorrDecodableGroups.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : schnorrDecodableGroups.Desc × List Bool) x =>
        (ofBits (H (p, x)) : ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1)) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (Computational.Profile.execCut pkePartyPort pkeNetPort control
      (pkeProtocol (cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen))).Eligible
        control A) {C : Finset (Fin 2)} {Z : Environment 2 PKEInput PKEOutput Q R}
    (hZadm : (Computational.Profile.execCut pkePartyPort pkeNetPort control
      (pkeProtocol (cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen))).Tests
        pkePartyPort control A C Z) {bZ f : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ f κ z) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen
    PKETypedPushExecCutBundle control E (fpke E.validMsg E.dummy).toProtocol
      A (compSim (pkeSim E) A) C Z f := by
  let E := cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen
  have hinv : Negligible fun n => (1 / schnorrDecodableGroups.order (d n) : ℝ≥0) := by
    simpa only [one_div] using PrimeOrderGroupFamily.DDH.negligible_inv_order hDDH
  have hCCA := DecodablePrimeOrderGroupFamily.DDH.indcca2On_cramerShoup hH hd hkeyLen hDDH hCR
    (fun n => (schnorrDecodableGroups.prime_order (d n)).pos) (fun _ => le_rfl) hinv
  have hval : E.validPair = schnorrDecodableGroups.cramerShoupValid d := by
    funext n pk m₀ m₁
    simp [WordPKEScheme.validPair, E, cramerShoupWordPKEScheme,
      DecodablePrimeOrderGroupFamily.cramerShoupValid, PrimeOrderGroupFamily.cramerShoupValid]
  exact typedPush_of_pkeProtocol_boundedEmulation (cramerShoupWordPKEScheme_isPPT hH hd hkeyLen)
    (cramerShoupWordPKEScheme_leakagePPT H keyLen hd)
    (cramerShoupWordPKEScheme_correct schnorrDecodableGroups H d keyLen)
    (schnorrDecodableGroups_cramerShoup_outputBounded hd hkeyLen) (hval ▸ hCCA)
    control A hA hZadm hZ hAext hf

/-! ### 5. Exact fuel-timeout sharpness and real-vs-ideal separation -/

/-- One-query environment invoking `.deliver0` through the adversary port and deciding `true`. -/
@[expose] def pkeDeliver0Env : Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
    (RoutedNetR PKEOutput Unit) :=
  fun _ _ => ProbOracleComp.query (.inr (.inr .deliver0)) >>= fun _ => pure true

/-- Three-query environment executing party `0`'s `keyGen`, `.deliver0`, and `poll`. -/
@[expose] def pkeKeyGenEnv : Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
    (RoutedNetR PKEOutput Unit) :=
  fun _ _ => ProbOracleComp.query (.inl (0, .keyGen)) >>= fun _ =>
    ProbOracleComp.query (.inr (.inr .deliver0)) >>= fun _ =>
      ProbOracleComp.query (.inl (0, .poll)) >>= fun (r : Option PKEOutput) =>
        pure (match r with | some (.publicKey _) => true | _ => false)

private theorem eval_run_ucTypedPush_pure_init {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (fuel : ℕ) {sA : (A κ C).State} {sP : (π κ C).State}
    (hA : (A κ C).init.eval = PMF.pure sA) (hP : (π κ C).init.eval = PMF.pure sP) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = ((fun x => x.1.output) <$> runFrom
      (ucTypedPushSystem π A C Z κ) fuel (SchedulerState.initial z)
      (SystemState.mk none (fun i => PushRole.casesOn i (.idle sA) sP))).eval := by
  rw [eval_run, eval_init_ucTypedPushSystem, hA, hP]
  simp only [PMF.pure_bind, PMF.pure_map, ProbComp.eval_map]

private theorem advance_sample_bind {ι α β : Type} {spec : ι → Type} (m : ProbComp α)
    (f : α → ProbOracleComp spec β) :
    UC.advance (ProbOracleComp.sample m >>= f) = m >>= fun a => UC.advance (f a) := by
  induction m using OracleComp.induction with
  | pure a => simp only [ProbOracleComp.sample_pure, pure_bind]
  | query_bind k cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind, bind_assoc]
    change UC.advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k))
      (fun a => ProbOracleComp.sample (cont a) >>= f)) = _
    rw [UC.advance_sample, bind_assoc]
    simp only [ih]
    rfl

private theorem sysState_eq_of_roles {envSig : PortSig} {nodeSig : PushRole → PortSig}
    {S : TypedSystem envSig nodeSig} {e₁ e₂ : S.env.State} {n₁ n₂ : ∀ i, (S.comp i).State}
    (he : e₁ = e₂) (ha : n₁ .adv = n₂ .adv) (hp : n₁ .proto = n₂ .proto) :
    SystemState.mk e₁ n₁ = SystemState.mk e₂ n₂ := by
  cases he
  congr 1
  funext i
  cases i
  · exact ha
  · exact hp

private def pkePollCont : Option PKEOutput → ProbOracleComp (execSpec 2 PKEInput PKEOutput
    (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) Bool :=
  fun r => pure (match r with | some (.publicKey _) => true | _ => false)

private theorem pkeDeliver0Env_run_prefix (E : WordPKEScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (z : List Bool) (g : ℕ) :
    let S := ucTypedPushSystem (pkeProtocol E)
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      C pkeDeliver0Env κ
    ∃ ts, ts.token = .env (.deliver ⟨.advReply, .inr ()⟩) ∧ ts.output = none ∧
      (run S z (g + 4)).eval = ((fun x => x.1.output) <$> runFrom S g ts
        (SystemState.mk (some ⟨.inr (.inr .deliver0), fun _ => pure true⟩)
          (fun i => PushRole.casesOn i (.idle ())
            (⟨none, none, none, none, none⟩ : RealPKEState)))).eval := by
  dsimp only
  let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
  let S := ucTypedPushSystem (pkeProtocol E) D C pkeDeliver0Env κ
  let W := S.wiring
  refine ⟨(SchedulerState.initial z).stepEnv W (.emit .advQuery (Sum.inr .deliver0))
    |>.stepNode W .adv (.emit .netQuery (Sum.inr .deliver0))
    |>.stepNode W .proto (.emit .netReply (Sum.inr ()))
    |>.stepNode W .adv (.emit .advReply (Sum.inr ())), rfl, rfl, ?_⟩
  rw [eval_run_ucTypedPush_pure_init (pkeProtocol E) D C pkeDeliver0Env κ z (g + 4)
    (sA := ()) (sP := ⟨none, none, none, none, none⟩) (ProbComp.eval_pure _) (ProbComp.eval_pure _),
    show g + 4 = g + 3 + 1 by omega,
    runFrom_succ_env_of_pure S (g + 3) (out := .emit .advQuery (Sum.inr PKENetQ.deliver0))
      (e' := some ⟨.inr (.inr .deliver0), fun _ => pure true⟩) rfl rfl rfl,
    runFrom_succ_node_of_pure S (g + 2) (i := .adv)
      (out := .emit .netQuery (Sum.inr PKENetQ.deliver0))
      (s' := .waiting fun rr => pure (rr, ())) rfl rfl (by simp [SchedulerState.initial]) rfl,
    runFrom_succ_node_of_pure S (g + 1) (i := .proto) (out := .emit .netReply (Sum.inr ()))
      (s' := (⟨none, none, none, none, none⟩ : RealPKEState)) rfl rfl
      (by simp [SchedulerState.initial]) (by uc_norm [S, ucTypedPushSystem, execSystem, ucProtoComp,
        pkeProtocol, UC.corruptRouter_handle_inr_inr, StateT.run]),
    runFrom_succ_node_of_pure S g (i := .adv) (out := .emit .advReply (Sum.inr ()))
      (s' := .idle ()) rfl rfl (by simp [SchedulerState.initial]) rfl]
  dsimp only
  congr 1
  congr 1
  exact congrArg (runFrom S g _) (sysState_eq_of_roles (S := S) rfl rfl rfl)

/-- Exact sharpness of `ucPullBridgeFuel 1 1 = 5`: `pkeDeliver0Env` times out at fuel `4`. -/
theorem eval_run_ucTypedPushSystem_pkeDeliver0Env_four (E : WordPKEScheme) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) :
    let S := ucTypedPushSystem (pkeProtocol E)
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      C pkeDeliver0Env κ
    (run S z (ucPullBridgeFuel 1 1 - 1)).eval none = 1 ∧
      typedPushTimeoutGame S z (ucPullBridgeFuel 1 1 - 1) true = 1 ∧
      typedPushGame S z (ucPullBridgeFuel 1 1 - 1) true = 0 := by
  intro S
  obtain ⟨ts, _, ho, hr⟩ := pkeDeliver0Env_run_prefix E C κ z 0
  have h4 : (run S z 4).eval = PMF.pure none := by
    simpa only [Nat.zero_add, runFrom_zero, map_pure, ProbComp.eval_pure, ho] using hr
  refine ⟨by simp [ucPullBridgeFuel, h4], ?_, ?_⟩
  · rw [eval_typedPushTimeoutGame_true]
    simp [ucPullBridgeFuel, h4]
  · rw [eval_typedPushGame_true]
    simp [ucPullBridgeFuel, h4]

/-- Exact completion at `ucPullBridgeFuel 1 1 = 5`: `pkeDeliver0Env` decides `true`. -/
theorem eval_run_ucTypedPushSystem_pkeDeliver0Env_five (E : WordPKEScheme) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) :
    let S := ucTypedPushSystem (pkeProtocol E)
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      C pkeDeliver0Env κ
    (run S z (ucPullBridgeFuel 1 1)).eval none = 0 ∧
      typedPushGame S z (ucPullBridgeFuel 1 1) true = 1 := by
  intro S
  obtain ⟨ts, ht, ho, hr⟩ := pkeDeliver0Env_run_prefix E C κ z 1
  have h5 : (run S z 5).eval = PMF.pure (some true) := by
    rw [show (5 : ℕ) = 1 + 4 by rfl, hr, runFrom_succ_env _ 0 ho ht]
    dsimp only [S, ucTypedPushSystem, execSystem, ucEnvComp, ucEnvAction]
    simp only [UC.advance_pure, map_pure, pure_bind]
    rw [runFrom_of_output_isSome _ _ rfl]
    rfl
  refine ⟨by simp [ucPullBridgeFuel, h5], ?_⟩
  rw [eval_typedPushGame_true]
  simp [ucPullBridgeFuel, h5]

/-- Real execution of `pkeKeyGenEnv` completes with `some true` at every fuel `9 + d` (`0 ∉ C`). -/
theorem eval_run_ucTypedPushSystem_pkeKeyGenEnv_real (E : WordPKEScheme) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) (d : ℕ) :
    (run (ucTypedPushSystem (pkeProtocol E)
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      C pkeKeyGenEnv κ) z (9 + d)).eval = PMF.pure (some true) := by
  let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
  let S := ucTypedPushSystem (pkeProtocol E) D C pkeKeyGenEnv κ
  rw [eval_run_ucTypedPush_pure_init (pkeProtocol E) D C pkeKeyGenEnv κ z (9 + d)
    (sA := ()) (sP := ⟨none, none, none, none, none⟩) (ProbComp.eval_pure _) (ProbComp.eval_pure _),
    show 9 + d = d + 8 + 1 by omega,
    runFrom_succ_env_of_pure S (d + 8) (out := .emit .partyQuery (0, .keyGen))
      (e' := some ⟨.inl (0, .keyGen), fun _ => ProbOracleComp.query (.inr (.inr .deliver0)) >>=
        fun _ => ProbOracleComp.query (.inl (0, .poll)) >>= pkePollCont⟩) rfl rfl rfl,
    runFrom_succ_node S (d + 7) (i := .proto) rfl rfl (by simp [SchedulerState.initial]),
    show (S.comp .proto).handle _ _ = E.keyGen κ >>= fun ks => pure
      (PushOutcome.emit PushProtoOut.partyReply none,
        ({ keys := none, pending0 := some (.keyGen ks), ready0 := none,
           pending1 := none, ready1 := none } : RealPKEState)) from by
      uc_norm [S, ucTypedPushSystem, execSystem, ucProtoComp, pkeProtocol,
        UC.corruptRouter_handle_inl_of_notMem _ _ h0, StateT.run]
      simp only [↓reduceIte, Option.isNone_none, Bool.and_self]
      uc_norm]
  uc_norm
  refine (PMF.bind_congr_on_support _ _ _ fun ks _ => ?_).trans (PMF.bind_const _ _)
  let s1 : RealPKEState := ⟨some ks, none, some .keyReady, none, none⟩
  rw [runFrom_succ_env_of_pure S (d + 6) (out := .emit .advQuery (Sum.inr .deliver0))
      (e' := some ⟨.inr (.inr .deliver0), fun _ =>
        ProbOracleComp.query (.inl (0, .poll)) >>= pkePollCont⟩) rfl rfl rfl,
    runFrom_succ_node_of_pure S (d + 5) (i := .adv) (out := .emit .netQuery (Sum.inr .deliver0))
      (s' := .waiting fun rr => pure (rr, ())) rfl rfl (by simp [SchedulerState.initial]) rfl,
    runFrom_succ_node_of_pure S (d + 4) (i := .proto) (out := .emit .netReply (Sum.inr ()))
      (s' := s1) rfl rfl (by simp [SchedulerState.initial]) (by uc_norm [S, ucTypedPushSystem,
        execSystem, ucProtoComp, pkeProtocol, UC.corruptRouter_handle_inr_inr, StateT.run, s1]),
    runFrom_succ_node_of_pure S (d + 3) (i := .adv) (out := .emit .advReply (Sum.inr ()))
      (s' := .idle ()) rfl rfl (by simp [SchedulerState.initial]) rfl,
    runFrom_succ_env_of_pure S (d + 2) (out := .emit .partyQuery (0, .poll))
      (e' := some ⟨.inl (0, .poll), pkePollCont⟩) rfl rfl rfl,
    runFrom_succ_node_of_pure S (d + 1) (i := .proto)
      (out := .emit .partyReply (some (.publicKey ks.1))) (s' := s1) rfl rfl
      (by simp [SchedulerState.initial]) (by uc_norm [S, ucTypedPushSystem, execSystem, ucProtoComp,
        pkeProtocol, UC.corruptRouter_handle_inl_of_notMem _ _ h0, StateT.run, s1]),
    runFrom_succ_env_of_pure S d (out := .decide true) (e' := none) rfl rfl rfl,
    runFrom_of_output_isSome _ _ rfl]
  exact PMF.pure_map _ _

private theorem pkeKeyGenEnv_ideal_run_prefix (E : WordPKEScheme) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) (g : ℕ) :
    let S := ucTypedPushSystem (fpke E.validMsg E.dummy).toProtocol (pkeSim E) C pkeKeyGenEnv κ
    ∃ ts : List Bool × List Bool → _,
      (∀ ks, (ts ks).token = .env (.deliver ⟨.partyReply, some (.publicKey ks.1)⟩) ∧
        (ts ks).output = none) ∧
      (run S z (g + 10)).eval = (E.keyGen κ).eval.bind fun ks =>
        ((fun x => x.1.output) <$> runFrom S g (ts ks)
          (SystemState.mk (some ⟨.inl (0, .poll), pkePollCont⟩)
            (fun i => PushRole.casesOn i (.idle (some ks))
              ({ secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C),
                 pk := some ks.1, ready0 := some (.publicKey ks.1) } : PKEState)))).eval := by
  let S := ucTypedPushSystem (fpke E.validMsg E.dummy).toProtocol (pkeSim E) C pkeKeyGenEnv κ
  let dc := decide ((0 : Fin 2) ∈ C)
  let sP1 : PKEState := { secParam := κ, decryptorCorrupt := dc, pending0 := some .keyGen }
  let W := S.wiring
  refine ⟨fun ks => (SchedulerState.initial z).stepEnv W (.emit .partyQuery (0, .keyGen))
    |>.stepNode W .proto (.emit .partyReply none) |>.stepEnv W (.emit .advQuery (.inr .deliver0))
    |>.stepNode W .adv (.emit .netQuery (.inr .readPending0))
    |>.stepNode W .proto (.emit .netReply (.inr (.pending0 (some .keyGen))))
    |>.stepNode W .adv (.emit .netQuery (.inr (.deliverKeyGen ks.1)))
    |>.stepNode W .proto (.emit .netReply (.inr .ack))
    |>.stepNode W .adv (.emit .advReply (.inr ())) |>.stepEnv W (.emit .partyQuery (0, .poll))
    |>.stepNode W .proto (.emit .partyReply (some (.publicKey ks.1))), fun _ => ⟨rfl, rfl⟩, ?_⟩
  rw [eval_run_ucTypedPush_pure_init (fpke E.validMsg E.dummy).toProtocol (pkeSim E) C
      pkeKeyGenEnv κ z (g + 10) (sA := none) (sP := { secParam := κ, decryptorCorrupt := dc })
      (ProbComp.eval_pure _) (ProbComp.eval_pure _), show g + 10 = g + 9 + 1 by omega,
    runFrom_succ_env_of_pure S (g + 9) (out := .emit .partyQuery (0, .keyGen))
      (e' := some ⟨.inl (0, .keyGen), fun _ => ProbOracleComp.query (.inr (.inr .deliver0)) >>=
        fun _ => ProbOracleComp.query (.inl (0, .poll)) >>= pkePollCont⟩) rfl rfl rfl,
    runFrom_succ_node_of_pure S (g + 8) (i := .proto) (out := .emit .partyReply none) (s' := sP1)
      rfl rfl (by simp [SchedulerState.initial]) (by
        uc_norm [S, ucTypedPushSystem, execSystem, ucProtoComp, fpke, IdealFunctionality.toProtocol,
          PKEState.input, UC.corruptRouter_handle_inl_of_notMem _ _ h0, StateT.run, sP1]),
    runFrom_succ_env_of_pure S (g + 7) (out := .emit .advQuery (Sum.inr .deliver0)) (e' := some
      ⟨.inr (.inr .deliver0), fun _ => ProbOracleComp.query (.inl (0, .poll)) >>= pkePollCont⟩)
      rfl rfl rfl,
    runFrom_succ_node_of_pure S (g + 6) (i := .adv) (out := .emit .netQuery (Sum.inr .readPending0))
      (s' := _) rfl rfl (by simp [SchedulerState.initial]) rfl,
    runFrom_succ_node_of_pure S (g + 5) (i := .proto)
      (out := .emit .netReply (Sum.inr (.pending0 (some .keyGen)))) (s' := sP1) rfl rfl
      (by simp [SchedulerState.initial]) (by
        uc_norm [S, ucTypedPushSystem, execSystem, ucProtoComp, fpke, IdealFunctionality.toProtocol,
          PKEState.backdoor, UC.corruptRouter_handle_inr_inr, StateT.run, sP1]),
    runFrom_succ_node S (g + 4) (i := .adv) rfl rfl (by simp [SchedulerState.initial]),
    show (S.comp .adv).handle _ _ = (E.keyGen κ >>= fun ks => pure (.emit .netQuery
      (.inr (.deliverKeyGen ks.1)), .waiting fun _ => pure (.inr (), some ks))) from by
        simp only [SystemState.updateNode, Function.update, ↓reduceDIte, reduceCtorEq]
        refine (show _ = ucAdvAction <$> UC.advance (ProbOracleComp.sample (E.keyGen κ) >>=
          fun keys => queryNet (Sum.inr (PKEBackQ.deliverKeyGen keys.1)) >>= fun _ =>
            pure (Sum.inr (), some keys)) from rfl).trans ?_
        rw [advance_sample_bind]
        uc_norm [ucAdvAction, queryNet, UC.advance_query]]
  uc_norm
  refine congrArg ((E.keyGen κ).eval.bind) (funext fun ks => ?_)
  let sP2 : PKEState :=
    { secParam := κ, decryptorCorrupt := dc, pk := some ks.1, ready0 := some (.publicKey ks.1) }
  rw [runFrom_succ_node_of_pure S (g + 3) (i := .proto) (out := .emit .netReply (Sum.inr .ack))
      (s' := sP2) rfl rfl (by simp [SchedulerState.initial]) (by
        uc_norm [S, ucTypedPushSystem, execSystem, ucProtoComp, fpke, IdealFunctionality.toProtocol,
          PKEState.backdoor, UC.corruptRouter_handle_inr_inr, StateT.run, sP2]),
    runFrom_succ_node_of_pure S (g + 2) (i := .adv) (out := .emit .advReply (Sum.inr ()))
      (s' := .idle (some ks)) rfl rfl (by simp [SchedulerState.initial]) rfl,
    runFrom_succ_env_of_pure S (g + 1) (out := .emit .partyQuery (0, .poll))
      (e' := some ⟨.inl (0, .poll), pkePollCont⟩) rfl rfl rfl,
    runFrom_succ_node_of_pure S g (i := .proto) (out := .emit .partyReply (some (.publicKey ks.1)))
      (s' := sP2) rfl rfl (by simp [SchedulerState.initial]) (by
        uc_norm [S, ucTypedPushSystem, execSystem, ucProtoComp, fpke, IdealFunctionality.toProtocol,
          PKEState.input, UC.corruptRouter_handle_inl_of_notMem _ _ h0, StateT.run, sP2])]
  dsimp only
  exact congrArg (PMF.map _ ∘ ProbComp.eval) (congrArg (runFrom S g _)
    (sysState_eq_of_roles (S := S) rfl rfl rfl))

/-- Exact real-vs-ideal fuel-timeout separation on `pkeKeyGenEnv` for every `E`, every honest
decryptor corruption set `0 ∉ C` (`∅` and `{1}`), every `κ`, and every `z`:
at fuel `10`, real completes (`none = 0`) while ideal times out (`none = 1`, `advantage = 1`);
at fuel `11`, ideal completes (`none = 0`, `advantage = 0`). -/
theorem eval_run_ucTypedPushSystem_pkeKeyGenEnv_separation (E : WordPKEScheme)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (pkeProtocol E)
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      C pkeKeyGenEnv κ
    let SI := ucTypedPushSystem (fpke E.validMsg E.dummy).toProtocol
      (pkeSim E) C pkeKeyGenEnv κ
    (run SR z 10).eval none = 0 ∧ (run SI z 10).eval none = 1 ∧
      Game.advantage (typedPushGame SR z 10) (typedPushGame SI z 10) = 1 ∧
      (run SI z 11).eval none = 0 ∧
      Game.advantage (typedPushGame SR z 11) (typedPushGame SI z 11) = 0 := by
  intro SR SI
  have hR10 := eval_run_ucTypedPushSystem_pkeKeyGenEnv_real E h0 κ z 1
  have hR11 := eval_run_ucTypedPushSystem_pkeKeyGenEnv_real E h0 κ z 2
  have hI10 : (run SI z 10).eval = PMF.pure none := by
    obtain ⟨ts, hts, h0'⟩ := pkeKeyGenEnv_ideal_run_prefix E h0 κ z 0
    have h0'' : ∀ ks, (ts ks).output = none := fun ks => (hts ks).2
    simpa only [Nat.zero_add, runFrom_zero, map_pure, ProbComp.eval_pure, h0'',
      PMF.bind_const] using h0'
  have hI11 : (run SI z 11).eval = PMF.pure (some true) := by
    obtain ⟨ts, hts, h1'⟩ := pkeKeyGenEnv_ideal_run_prefix E h0 κ z 1
    rw [show (11 : ℕ) = 1 + 10 by rfl, h1']
    refine (PMF.bind_congr_on_support _ _ _ fun ks _ => ?_).trans (PMF.bind_const _ _)
    rw [runFrom_succ_env _ 0 (hts ks).2 (hts ks).1]
    dsimp only [ucTypedPushSystem, execSystem, ucEnvComp, ucEnvAction, pkePollCont]
    simp only [UC.advance_pure, map_pure, pure_bind]
    rw [runFrom_of_output_isSome _ _ rfl]
    rfl
  refine ⟨by simp [SR, hR10], by simp [hI10], ?_, by simp [hI11], ?_⟩
  · simp only [typedPushGame, eval_exec, SR, hR10, hI10, PMF.pure_map]
    exact Game.advantage_pure_of_ne (by decide)
  · simp only [typedPushGame, eval_exec, SR, hR11, hI11, PMF.pure_map, Game.advantage_self]

/-! ### 6. Closed non-vacuous inline checks -/

private def unitPKEScheme : WordPKEScheme :=
  ⟨fun _ => pure ([], []), fun _ _ _ => pure [],
    fun _ _ _ => some [], fun _ _ => true, fun _ _ => []⟩

private theorem isQueryBounded_pkeKeyGenEnv : ProbOracleComp.IsQueryBounded (pkeKeyGenEnv 0 []) 3 :=
  let hq := fun q => ProbOracleComp.IsQueryBounded.query (spec := execSpec 2 PKEInput PKEOutput
    (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) q
  ((hq (.inl (0, .keyGen))).bind fun _ => (hq (.inr (.inr .deliver0))).bind fun _ =>
    (hq (.inl (0, .poll))).bind fun _ => .pure _ 0).mono (by omega)

private example :
    let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
    let S := ucTypedPushSystem (pkeProtocol unitPKEScheme) D ∅ pkeDeliver0Env 0
    (run S [] (ucPullBridgeFuel 1 1 - 1)).eval none = 1 ∧
      (run S [] (ucPullBridgeFuel 1 1)).eval none = 0 ∧
      (run S [] (ucPullBridgeFuel 1 1)).IsQueryBounded 6 := by
  have hD : (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ)
      (RoutedNetR PKEOutput Unit) 0 ∅).IsBounded 1 := Machine.isBounded_id _
  have hZ : OracleComp.IsQueryBounded (pkeDeliver0Env 0 []) 1 :=
    (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (Sum.inr (Sum.inr (Sum.inr PKENetQ.deliver0)))).bind fun _ => .pure true 0
  refine ⟨(eval_run_ucTypedPushSystem_pkeDeliver0Env_four unitPKEScheme ∅ 0 []).1,
    (eval_run_ucTypedPushSystem_pkeDeliver0Env_five unitPKEScheme ∅ 0 []).1, ?_⟩
  simpa [ucPullBridgeFuel] using isQueryBounded_run_ucTypedPushSystem_pkeProtocol
    (E := unitPKEScheme) (.pure _ 0) (fun _ _ => .pure _ 0) hD hZ (ucPullBridgeFuel 1 1)

private example :
    let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
    let SR := ucTypedPushSystem (pkeProtocol unitPKEScheme) D ∅ pkeKeyGenEnv 0
    let SI := ucTypedPushSystem (fpke unitPKEScheme.validMsg unitPKEScheme.dummy).toProtocol
      (pkeSim unitPKEScheme) ∅ pkeKeyGenEnv 0
    Game.advantage (typedPushGame SR [] 10) (typedPushGame SI [] 10) = 1 ∧
      Game.advantage (typedPushGame SR [] 11) (typedPushGame SI [] 11) = 0 ∧
      (run SI [] (ucPullBridgeFuel 3 2)).eval none = 0 := by
  obtain ⟨_, _, h10, _, h11⟩ := eval_run_ucTypedPushSystem_pkeKeyGenEnv_separation
    unitPKEScheme (C := ∅) (by simp) 0 []
  exact ⟨h10, h11, eval_run_ucTypedPushSystem_fpke_pkeSim_none_eq_zero unitPKEScheme ∅
    pkeKeyGenEnv 0 [] isQueryBounded_pkeKeyGenEnv le_rfl⟩

private example :
    let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
    (pkeSim unitPKEScheme 0 {(0 : Fin 2)}).IsExtQueryBounded 2 ∧
      ¬ (pkeSim unitPKEScheme 0 {(0 : Fin 2)}).IsExtQueryBounded 1 ∧
      Game.advantage (ucTypedPushSampled (pkeProtocol unitPKEScheme) D {(0 : Fin 2)} pkeKeyGenEnv
          (fun _ _ => ucPullBridgeFuel 3 1) (fun _ => pure []) 0)
        (ucTypedPushSampled (fpke unitPKEScheme.validMsg unitPKEScheme.dummy).toProtocol
          (compSim (pkeSim unitPKEScheme) D) {(0 : Fin 2)} pkeKeyGenEnv
          (fun _ _ => ucPullBridgeFuel 3 2) (fun _ => pure []) 0) = 0 := by
  have hle := typedPush_pkeProtocol_corruptDecryptor_indistinguishableWithin unitPKEScheme
    (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
    (C := {(0 : Fin 2)}) (by simp) (fun _ => pure []) (fun _ _ => ucPullBridgeFuel 3 1)
    (fun _ _ => ucPullBridgeFuel 3 2) (fun _ (_ : Unit) _ => True) 0 () pkeKeyGenEnv
    ⟨trivial, 1, Machine.isExtQueryBounded_id _, fun aux haux => by
      obtain rfl : aux = [] := by simpa [ProbComp.eval_pure] using haux
      exact ⟨3, isQueryBounded_pkeKeyGenEnv, le_rfl, le_rfl⟩⟩
  exact ⟨pkeSim_isExtQueryBounded unitPKEScheme 0 {(0 : Fin 2)},
    not_isExtQueryBounded_one_pkeSim unitPKEScheme 0 {(0 : Fin 2)}, le_antisymm hle zero_le⟩

end Cslib.Crypto.Protocols.UC.TypedPush
