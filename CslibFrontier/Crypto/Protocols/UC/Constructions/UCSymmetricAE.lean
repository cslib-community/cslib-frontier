/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.PPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Reduction
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support

/-!
# UC Realization of Symmetric Authenticated Encryption (`faeFixedLen`)

This module proves `UC.Computational.EmulatesOn` for the pre-shared-key symmetric authenticated
encryption protocol `aeProtocol E` realizing the ideal functionality `faeFixedLen` with designated
black-box simulator `compSim (aeSim E) A`, reducing directly to `SymmetricCipher.RealIdealAE`
(#8377, #5293). These are original theorems in this library's static-corruption, single-session,
fixed-party (`Fin 2`), pull-based, uniform strict-PPT word-port UC model (`UC.Computational`),
motivated by [Canetti2020] and built on the library's formalizations of symmetric authenticated
encryption from [KatzLindell2020] (§5.2.1, Definition 5.4 and Theorem 5.5) and [BonehShoup2023]
(Definition 9.2 and Theorem 9.2).

## Scope and modeling choices

* **Word-port UC model (not [Canetti2020] ITM UC)**: `UC.Computational.EmulatesOn` quantifies over
  uniform strict-PPT word-port adversaries, environments, and auxiliary-input samplers
  (`Adversary.IsPPT`, `Environment.IsPPT`, `IsPPTOn encUnary encBits`). No claim is made about
  [Canetti2020]'s cumulative-import ITM model or call-bounded `PolyBounded` predicates (nor any
  implication between `IsPPT` and `PolyBounded`).
* **Profile restrictions (`aeSourceProfile`, `aeTargetProfile`)**:
  - `aeSourceProfile control` requires `A.IsPPT aeRealNetPort control` (`adversary := fun _ =>
    True`) for adversary eligibility, and requires `Z.IsPPT aePartyPort control` together with
    `Computational.AdversaryCap aePartyPort aeRealNetPort control A C Z` (a caller-specific
    polynomial-time computable `ReplyCap` on `liftAdversary A`, needed to absorb `A` into a
    strict-PPT environment via `Environment.IsPPT.link_of_reachable`; satisfied automatically for
    every globally reply-bounded adversary such as `dummyAdversary` via `ReplyCap.of_global`).
  - `aeTargetProfile Q R` requires `S.IsPPT aeIdealNetPort control` (`adversary := fun _ => True`)
    and imposes no extra tester restriction (`tester := fun _ _ _ => True`).
* **Fixed `κ`-bit plaintexts and corrupted-mode `validMsg` filter**: every symmetric AE primitive
  in `CslibFrontier` (`SymmetricCipher`, `RealIdealAE`, `AuthenticatedEncryption`,
  `encryptThenMAC`, `prfEncryptThenMAC`) encrypts `κ`-bit plaintexts, so `aeProtocol E` targets
  `faeFixedLen`. In corrupted executions (`C.Nonempty`), `AEState.backdoor` filters injected
  `deliverRecv c m?` plaintexts through `m?.filter (fun m => m.length == s.secParam)`, matching
  `decryptChecked E κ k c` in `aeProtocol E` and `aeSim E`.
* **Exact corrupted-case equality under key compromise**: `aeProtocol E` models the post-key-
  exchange steady state where `init κ C` draws `k ← E.keyGen κ` and `AENetQ.getKey` exposes
  `some k` iff `C.Nonempty`. For every nonempty static corruption set (`{0}`, `{1}`, `{0, 1}`),
  `eval_exec_aeProtocol_of_nonempty` proves exact `PMF` equality (advantage `0`) with no
  cryptographic assumption and no PPT or reply-cap hypotheses on `A` or `Z`. No claim is made
  about key exchange, forward secrecy, or adaptive corruption.
* **Loss-free `1:1` honest-case reduction (`C = ∅`)**: `advantage_uc_ae_eq_realIdealAE` equates
  the UC distinguishing advantage at `C = ∅` identically (zero hybrid loss) to the
  `SymmetricCipher.RealIdealAE` advantage of `ucToAEAdversary ctBound A Z draw`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.aeSourceProfile`, `Cslib.Crypto.Protocols.UC.aeTargetProfile`:
  source and target computational UC profiles for `aeProtocol E` and `faeFixedLen`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_aeProtocol_of_nonempty`: exact `PMF` equality for all
  nonempty static corruption sets (`{0}`, `{1}`, `{0, 1}`).
* `Cslib.Crypto.Protocols.UC.eval_aeRealGame_ucToAEAdversary`,
  `Cslib.Crypto.Protocols.UC.eval_aeIdealGame_ucToAEAdversary`,
  `Cslib.Crypto.Protocols.UC.advantage_uc_ae_eq_realIdealAE`: real/ideal game bridges and tight
  `1:1` quantitative advantage equality for `C = ∅`.
* `Cslib.Crypto.Protocols.UC.witness_aeProtocol`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_aeProtocol`: designated simulator witness and main
  computational UC realization theorem from `SymmetricCipher.RealIdealAE`.
* `Cslib.Crypto.Protocols.UC.emulatesOn_aeProtocol_of_authenticatedEncryption`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_aeProtocol_of_indcca_encForge`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_encryptThenMAC`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_prfEncryptThenMAC`: instantiations from
  `AuthenticatedEncryption`, `INDCCA ∧ EncForge`, generic Encrypt-then-MAC, and a PRF alone.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Computational UC profiles -/

/-- Source computational UC profile for `aeProtocol E`: admits every uniform strict-PPT adversary
`A` on `(aeRealNetPort, control)` (`adversary := fun _ => True`) and every uniform strict-PPT
environment `Z` satisfying `Computational.AdversaryCap aePartyPort aeRealNetPort control A C Z`
(a caller-specific polynomial-time computable `ReplyCap` on `liftAdversary A`). -/
@[expose] def aeSourceProfile {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AEInput AEOutput AENetQ AENetR Q R where
  network := aeRealNetPort
  adversary _ := True
  tester A C Z := Computational.AdversaryCap aePartyPort aeRealNetPort control A C Z

/-- Target computational UC profile for `faeFixedLen.toProtocol`: admits every uniform strict-PPT
ideal adversary/simulator `S` on `(aeIdealNetPort, control)` and every uniform strict-PPT
environment `Z` with no additional tester restriction (`tester := fun _ _ _ => True`). -/
@[expose] def aeTargetProfile (Q R : Type) :
    Computational.Profile 2 AEInput AEOutput AEBackQ AEBackR Q R where
  network := aeIdealNetPort
  adversary _ := True
  tester _ _ _ := True

/-! ### Corrupted cases (`C.Nonempty`): exact `PMF` equality -/

private def corruptInv (E : SymmetricCipher) (κ : ℕ) (s : RealAEState) : Prop :=
  s.key.length ≤ keyLenBound E κ ∧ ∀ m, s.pending0 = some m → m.length = κ
private def corruptAEState (E : SymmetricCipher) (κ : ℕ) (s : RealAEState) : AEState :=
  { secParam := κ, anyCorrupt := true, pending0 := s.pending0,
    ready1 := s.ready1.map fun c => .plaintext (decryptChecked E κ s.key c), table := [] }
private def corruptRep (E : SymmetricCipher) (C : Finset (Fin 2)) (κ : ℕ) (s : RealAEState) :
    (execMachine faeFixedLen.toProtocol (aeSim E) κ C).State := (s.key, corruptAEState E κ s)

private theorem decryptChecked_filter_length (E : SymmetricCipher) (κ : ℕ) (k c : List Bool) :
    (decryptChecked E κ k c).filter (fun m => m.length == κ) = decryptChecked E κ k c := by
  unfold decryptChecked; cases E.decrypt κ k c with
  | none => rfl
  | some m => by_cases h : (m.length == κ) = true <;> simp [Option.filter, h]

private theorem corruptInv_partyStep (E : SymmetricCipher) (κ : ℕ) (i : Fin 2) (inp : AEInput)
    (s : RealAEState) (hs : corruptInv E κ s) :
    corruptInv E κ (RealAEState.partyStep E κ i inp s).2 := by
  dsimp only [RealAEState.partyStep]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte]
    cases inp with
    | poll => exact hs
    | send m =>
      by_cases hok : (s.pending0.isNone && (m.length == κ)) = true
      · simp only [hok, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨hs.1, fun m' hm' => by cases hm'; exact hok.2⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact hs
  · simp only [hi0, ↓reduceIte]
    cases inp with | send _ => exact hs | poll => cases s.ready1 <;> exact hs

private theorem partyStep_corruptRep (E : SymmetricCipher) (κ : ℕ) (i : Fin 2) (inp : AEInput)
    (s : RealAEState) :
    AEState.input (fun κ m => m.length == κ) i inp (corruptAEState E κ s) =
      ((RealAEState.partyStep E κ i inp s).1,
        corruptAEState E κ (RealAEState.partyStep E κ i inp s).2) ∧
    (RealAEState.partyStep E κ i inp s).2.key = s.key := by
  dsimp only [AEState.input, RealAEState.partyStep, corruptAEState]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte]
    cases inp with | poll => exact ⟨rfl, rfl⟩ | send _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  · simp only [hi0, ↓reduceIte]
    cases inp with
    | send _ => exact ⟨rfl, rfl⟩
    | poll =>
      cases hr : s.ready1 with
      | none => exact ⟨by simp [hr], rfl⟩ | some _ => simp [AEReady1.resolve]

private theorem closeEval_stateT_map {σ α β : Type} (f : α → β)
    (x : StateT σ (ProbOracleComp OracleSpec.empty) α) (s : σ) :
    Machine.closeEval ((f <$> x).run s) =
      (Machine.closeEval (x.run s)).map (fun r => (f r.1, r.2)) := by
  rw [StateT.run_map, Machine.closeEval_map]

private theorem runFrom_liftRight_pure {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (M : Machine OracleSpec.empty (L ⊕ₒ R)) (a : α) (s : M.State) :
    Machine.closeEval (M.runFrom (Machine.liftRightProgram L (pure a : ProbOracleComp R α)) s) =
      PMF.pure (a, s) := by
  rw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]

private theorem runFrom_liftRight_bind {ιL ιR α β : Type} {L : ιL → Type} {R : ιR → Type}
    (M : Machine OracleSpec.empty (L ⊕ₒ R))
    (p : ProbOracleComp R α) (k : α → ProbOracleComp R β) (s : M.State) :
    Machine.closeEval (M.runFrom (Machine.liftRightProgram L (p >>= k)) s) =
      (Machine.closeEval (M.runFrom (Machine.liftRightProgram L p) s)).bind fun r =>
        Machine.closeEval (M.runFrom (Machine.liftRightProgram L (k r.1)) r.2) := by
  rw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.closeEval_bind]

private theorem runFrom_liftRight_query {ιL ιR : Type} {L : ιL → Type} {R : ιR → Type}
    (M : Machine OracleSpec.empty (L ⊕ₒ R)) (q : ιR) (s : M.State) :
    Machine.closeEval (M.runFrom (Machine.liftRightProgram L (ProbOracleComp.query q)) s) =
      Machine.closeEval ((M.handle (.inr q)).run s) := by
  rw [Machine.liftRightProgram_query, Machine.runFrom_query]

private theorem runFrom_liftRight_sample {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (M : Machine OracleSpec.empty (L ⊕ₒ R)) (p : ProbComp α) (s : M.State) :
    Machine.closeEval (M.runFrom (Machine.liftRightProgram L (ProbOracleComp.sample p)) s) =
      p.eval.map fun a => (a, s) := by
  rw [Machine.liftRightProgram_sample, Machine.runFrom_sample, Machine.closeEval_map,
    Machine.closeEval_sample]

private theorem closeEval_real_handle (E : SymmetricCipher) (C : Finset (Fin 2)) (κ : ℕ)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : RealAEState) :
    Machine.closeEval (((corruptRouter C (aeProtocol E κ C)).handle q).run s) =
      match q with
      | .inl (i, inp) =>
        if i ∈ C then PMF.pure (none, s) else PMF.pure (RealAEState.partyStep E κ i inp s)
      | .inr (.inl (i, inp)) =>
        if i ∈ C then
          let r := RealAEState.partyStep E κ i inp s
          PMF.pure (.inl r.1, r.2)
        else PMF.pure (.inl none, s)
      | .inr (.inr nq) =>
        (RealAEState.netStep E κ C nq s).eval.map fun r => (.inr r.1, r.2) := by
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | nq)
  · by_cases hiC : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hiC, hiC, ↓reduceIte]; rfl
    · simp only [corruptRouter_handle_inl_of_notMem C _ hiC, hiC, ↓reduceIte, aeProtocol]; rfl
  · by_cases hiC : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hiC, hiC, ↓reduceIte, aeProtocol]
      exact (closeEval_stateT_map (σ := RealAEState) Sum.inl
        (fun s => pure (RealAEState.partyStep E κ i inp s)) s).trans
        (by simp only [StateT.run, Machine.closeEval_pure, PMF.pure_map]; rfl)
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hiC, hiC, ↓reduceIte]; rfl
  · simp only [corruptRouter_handle_inr_inr, aeProtocol]
    exact (closeEval_stateT_map (σ := RealAEState) Sum.inr
      (fun s => ProbOracleComp.sample (RealAEState.netStep E κ C nq s)) s).trans
      (by simp only [StateT.run, Machine.closeEval_sample]; rfl)

private theorem closeEval_runFrom_liftRight_pure {α : Type} (C : Finset (Fin 2)) (κ : ℕ)
    (a : α) (s : AEState) :
    Machine.closeEval ((corruptRouter C (faeFixedLen.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 AEInput AEOutput)
        (pure a : ProbOracleComp (netSpec _ _) α)) s) =
      PMF.pure (a, s) :=
  runFrom_liftRight_pure (corruptRouter C (faeFixedLen.toProtocol κ C)) a s

private theorem closeEval_runFrom_ideal_query {α : Type} (C : Finset (Fin 2)) (κ : ℕ)
    (q : RoutedNetQ 2 AEInput AEBackQ)
    (k : RoutedNetR AEOutput AEBackR → ProbOracleComp (netSpec _ _) α) (s : AEState) :
    Machine.closeEval ((corruptRouter C (faeFixedLen.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 AEInput AEOutput)
        (ProbOracleComp.query q >>= k)) s) =
      ((match q with
        | .inl (i, inp) =>
          if i ∈ C then
            let r := AEState.input (fun κ m => m.length == κ) i inp s
            PMF.pure (Sum.inl r.1, r.2)
          else PMF.pure (Sum.inl none, s)
        | .inr bq =>
          let r := AEState.backdoor (fun κ m => m.length == κ) bq s
          PMF.pure (Sum.inr r.1, r.2)) : PMF (RoutedNetR AEOutput AEBackR × AEState)).bind
        fun r => Machine.closeEval ((corruptRouter C (faeFixedLen.toProtocol κ C)).runFrom
          (Machine.liftRightProgram (partySpec 2 AEInput AEOutput) (k r.1)) r.2) := by
  refine (runFrom_liftRight_bind (corruptRouter C (faeFixedLen.toProtocol κ C))
    (ProbOracleComp.query q) k s).trans ?_
  have hq := runFrom_liftRight_query (corruptRouter C (faeFixedLen.toProtocol κ C)) q s
  refine congrArg (PMF.bind · _) (hq.trans ?_)
  rcases q with ⟨i, inp⟩ | bq
  · by_cases hiC : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hiC, hiC, ↓reduceIte,
        IdealFunctionality.toProtocol, faeFixedLen, fae]
      exact (closeEval_stateT_map (σ := AEState) Sum.inl _ s).trans
        (by simp only [StateT.run, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map])
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hiC, hiC, ↓reduceIte]; rfl
  · simp only [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, faeFixedLen, fae]
    exact (closeEval_stateT_map (σ := AEState) Sum.inr _ s).trans
      (by simp only [StateT.run, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map])

private theorem closeEval_runFrom_liftRight_sample {α β : Type} (C : Finset (Fin 2)) (κ : ℕ)
    (p : ProbComp α) (k : α → ProbOracleComp (netSpec _ _) β) (s : AEState) :
    Machine.closeEval ((corruptRouter C (faeFixedLen.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 AEInput AEOutput)
        (ProbOracleComp.sample p >>= k)) s) =
      p.eval.bind fun a => Machine.closeEval
        ((corruptRouter C (faeFixedLen.toProtocol κ C)).runFrom
          (Machine.liftRightProgram (partySpec 2 AEInput AEOutput) (k a)) s) := by
  refine (runFrom_liftRight_bind (corruptRouter C (faeFixedLen.toProtocol κ C))
    (ProbOracleComp.sample p) k s).trans ?_
  exact (congrArg (PMF.bind · _)
    (runFrom_liftRight_sample (corruptRouter C (faeFixedLen.toProtocol κ C)) p s)).trans
    (PMF.bind_map _ _ _)

private theorem map_assoc_pure {α β γ : Type} (a : α) (b : β) (c : γ) :
    PMF.map (fun p : (α × β) × γ => (p.1.1, p.1.2, p.2)) (PMF.pure ((a, b), c)) =
      PMF.pure (a, b, c) := by
  rw [PMF.pure_map]

private theorem map_assoc_bind_pure {α β γ δ : Type} (x : δ) (f : δ → (α × β) × γ) :
    PMF.map (fun p : (α × β) × γ => (p.1.1, p.1.2, p.2))
      ((PMF.pure x).bind fun r => PMF.pure (f r)) =
      PMF.pure ((f x).1.1, (f x).1.2, (f x).2) := by
  rw [PMF.pure_bind, PMF.pure_map]

private theorem corruptRep_bind_pure {α : Type} (E : SymmetricCipher) (C : Finset (Fin 2)) (κ : ℕ)
    (a : α) (s : RealAEState) :
    (PMF.pure (a, s)).bind (fun y => (PMF.pure (corruptRep E C κ y.2)).map fun s₁ => (y.1, s₁)) =
      PMF.pure (a, corruptRep E C κ s) := by
  rw [PMF.pure_bind, PMF.pure_map]

private theorem corruptRep_bind_map_pure {α β : Type} (E : SymmetricCipher) (C : Finset (Fin 2))
    (κ : ℕ) (f : α → β) (a : α) (s : RealAEState) :
    ((PMF.pure (a, s)).map fun r => (f r.1, r.2)).bind
        (fun y => (PMF.pure (corruptRep E C κ y.2)).map fun s₁ => (y.1, s₁)) =
      PMF.pure (f a, corruptRep E C κ s) := by
  rw [PMF.pure_map, PMF.pure_bind, PMF.pure_map]

private theorem corruptStep (E : SymmetricCipher) {C : Finset (Fin 2)} (hC : C.Nonempty) (κ : ℕ)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : RealAEState) (hs : corruptInv E κ s) :
    (PMF.pure (corruptRep E C κ s)).bind
        (fun s₁ => Machine.closeEval
          (((execMachine faeFixedLen.toProtocol (aeSim E) κ C).handle q).run s₁)) =
      (Machine.closeEval (((corruptRouter C (aeProtocol E κ C)).handle q).run s)).bind
        fun y => (PMF.pure (corruptRep E C κ y.2)).map fun s₁ => (y.1, s₁) := by
  rw [PMF.pure_bind, closeEval_real_handle]
  rcases q with ⟨i, inp⟩ | q
  · by_cases hiC : i ∈ C
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hiC]
      simp only [hiC, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure, PMF.pure_bind,
        PMF.pure_map]
    · obtain ⟨hstep, hkey⟩ := partyStep_corruptRep E κ i inp s
      rw [execMachine_handle_inl_of_notMem _ _ _ _ hiC]
      simp only [hiC, ↓reduceIte, corruptRep, IdealFunctionality.toProtocol, faeFixedLen, fae,
        StateT.run]
      refine Eq.trans ?_ (corruptRep_bind_pure E C κ (RealAEState.partyStep E κ i inp s).1
        (RealAEState.partyStep E κ i inp s).2).symm
      rw [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
      simp only [corruptRep, hstep, hkey]; rfl
  · rw [execMachine_handle_inr]; dsimp only [corruptRep, aeSim, aeSimOf, liftNet, StateT.run]
    rw [Machine.closeEval_map]
    rcases q with ⟨i, inp⟩ | (⟨⟩ | c | ⟨⟩)
    · rw [closeEval_runFrom_ideal_query]; by_cases hiC : i ∈ C
      · obtain ⟨hstep, hkey⟩ := partyStep_corruptRep E κ i inp s
        simp only [hiC, ↓reduceIte, PMF.pure_bind, hstep, hkey, closeEval_runFrom_liftRight_pure]
        exact (map_assoc_pure _ _ _).trans (by rw [← hkey]; exact (PMF.pure_map _ _).symm)
      · simp only [hiC, ↓reduceIte, PMF.pure_bind, closeEval_runFrom_liftRight_pure]
        exact (map_assoc_pure _ _ _).trans (PMF.pure_map _ _).symm
    · rw [closeEval_runFrom_ideal_query]; cases hp : s.pending0 with
      | none =>
        simp only [RealAEState.netStep, AEState.backdoor, corruptAEState, hp, Option.map_none,
          ProbComp.eval_pure, PMF.pure_bind, closeEval_runFrom_liftRight_pure]
        have h1 := corruptRep_bind_map_pure E C κ (Sum.inr : AENetR → RoutedNetR AEOutput AENetR)
          none s
        rw [corruptRep, corruptAEState, hp] at h1
        exact (map_assoc_pure _ _ _).trans h1.symm
      | some m =>
        have hmlen : (m.length == κ) = true := beq_iff_eq.mpr (hs.2 m hp)
        simp only [RealAEState.netStep, AEState.backdoor, corruptAEState, hp, hmlen, hs.1,
          ↓reduceIte, Option.map_some, ProbComp.eval_map, PMF.pure_bind, PMF.bind_map,
          closeEval_runFrom_liftRight_sample, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun c _ => ?_
        dsimp only [Function.comp_def]; rw [closeEval_runFrom_ideal_query]
        simp only [AEState.backdoor, ↓reduceIte, closeEval_runFrom_liftRight_pure]
        exact (map_assoc_bind_pure _ _).trans (PMF.pure_map _ _).symm
    · rw [closeEval_runFrom_ideal_query]
      simp only [RealAEState.netStep, AEState.backdoor, corruptAEState, hC, ↓reduceIte,
        decryptChecked_filter_length, ProbComp.eval_pure, closeEval_runFrom_liftRight_pure]
      have h1 := corruptRep_bind_map_pure E C κ (Sum.inr : AENetR → RoutedNetR AEOutput AENetR)
        none { s with ready1 := some c }
      exact (map_assoc_bind_pure _ _).trans h1.symm
    · rw [closeEval_runFrom_liftRight_pure]
      simp only [RealAEState.netStep, hC, hs.1, ↓reduceIte, decide_true, Bool.and_self,
        ProbComp.eval_pure]
      have h1 := corruptRep_bind_map_pure E C κ (Sum.inr : AENetR → RoutedNetR AEOutput AENetR)
        (some s.key) s
      exact (map_assoc_pure _ _ _).trans h1.symm

/-- Exact `PMF` equality (advantage `0`) whenever either party is statically corrupted
(`C = {0}`, `C = {1}`, or `C = {0, 1}`). Requires no cryptographic assumption on `E` and no PPT
or reply-cap hypotheses on `A` or `Z`. -/
theorem eval_exec_aeProtocol_of_nonempty {Q R : Type} (E : SymmetricCipher)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 AEInput AEOutput Q R) (κ : ℕ) (z : List Bool) :
    (exec (aeProtocol E) A C Z κ z).eval =
      (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_compSim]
  refine (Machine.eval_run_eq_of_kernel
    (execMachine faeFixedLen.toProtocol (aeSim E) κ C)
    (corruptRouter C (aeProtocol E κ C))
    (corruptInv E κ) (fun s => PMF.pure (corruptRep E C κ s))
    (corruptStep E hC κ) ?_ ?_ ?_ (absorbAdversary C A Z κ z)).symm
  · intro q s hs ⟨y1, y2⟩ hy
    rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | nq)
    · have hy' : (y1, y2) ∈ (if i ∈ C then PMF.pure (none, s)
          else PMF.pure (RealAEState.partyStep E κ i inp s)).support :=
        Eq.mp (congrArg (fun μ => (y1, y2) ∈ μ.support)
          (closeEval_real_handle E C κ (.inl (i, inp)) s)) hy
      by_cases hiC : i ∈ C <;> simp only [hiC, ↓reduceIte] at hy'
      · cases (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy')).2; exact hs
      · cases (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy')).2
        exact corruptInv_partyStep E κ i inp s hs
    · have hy' : (y1, y2) ∈ (if i ∈ C then PMF.pure (.inl (RealAEState.partyStep E κ i inp s).1,
            (RealAEState.partyStep E κ i inp s).2)
          else PMF.pure (.inl none, s)).support :=
        Eq.mp (congrArg (fun μ => (y1, y2) ∈ μ.support)
          (closeEval_real_handle E C κ (.inr (.inl (i, inp))) s)) hy
      by_cases hiC : i ∈ C <;> simp only [hiC, ↓reduceIte] at hy'
      · cases (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy')).2
        exact corruptInv_partyStep E κ i inp s hs
      · cases (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy')).2; exact hs
    · have hy' : (y1, y2) ∈
          ((RealAEState.netStep E κ C nq s).eval.map fun r => (.inr r.1, r.2)).support :=
        Eq.mp (congrArg (fun μ => (y1, y2) ∈ μ.support)
          (closeEval_real_handle E C κ (.inr (.inr nq)) s)) hy
      obtain ⟨⟨_, s'⟩, hs', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'
      cases (Prod.mk.inj heq).2
      cases nq with
      | deliverSend => cases hp : s.pending0 with
        | none =>
          simp only [RealAEState.netStep, hp, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs'
          cases hs'; exact hs
        | some m =>
          simp only [RealAEState.netStep, hp, ProbComp.eval_map] at hs'
          obtain ⟨_, _, heq'⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
          cases (Prod.mk.inj heq').2; exact ⟨hs.1, fun _ h => by simp at h⟩
      | _ =>
        simp only [RealAEState.netStep, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs'
        cases hs'; exact hs
  · simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, aeSim,
      aeSimOf, aeProtocol, IdealFunctionality.toProtocol, faeFixedLen, fae, corruptRep,
      corruptAEState, hC, pmf_norm]; rfl
  · intro s hs
    simp only [corruptRouter, aeProtocol, ProbComp.eval_bind, ProbComp.eval_pure] at hs
    obtain ⟨k, hk, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp heq
    exact ⟨keyLenBound_ge E κ k hk, fun _ h => by simp at h⟩

/-! ### Honest case (`C = ∅`): closed-machine and lowered-program simulation bridges -/

private theorem closeEval_runFrom_eq_runWith {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) {α : Type} (p : ProbOracleComp E α) (s : M.State) :
    Machine.closeEval (M.runFrom p s) =
      ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) p s := by
  induction p generalizing s with
  | pure a => rfl
  | liftBind q k ih =>
    cases q with
    | inl n =>
      change Machine.closeEval (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun a =>
        M.runFrom (k a) s) =
        ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st))
          (ProbOracleComp.sample (ProbComp.unifFin n) >>= k) s
      simp only [Machine.closeEval_bind, Machine.closeEval_sample, runWith_norm, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun a _ => ih a s
    | inr q =>
      change Machine.closeEval (((M.handle q).run s) >>= fun r => M.runFrom (k r.1) r.2) =
        ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st))
          (ProbOracleComp.query q >>= k) s
      simp only [Machine.closeEval_bind, runWith_norm, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 r.2

private theorem eval_machine_run_eq_bind_runWith {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) {α : Type} (p : ProbOracleComp E α) :
    (M.run p).eval =
      M.init.eval.bind fun s =>
        (ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) p s).map
          Prod.fst := by
  change Machine.closeEval (M.link p) = _
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    closeEval_runFrom_eq_runWith]

private theorem runWith_lowerWith_simulation {ι : Type} {E : ι → Type} {State₁ State₂ α : Type}
    (I : WordInterface E) (limit : ℕ) (R : State₁ → State₂ → Prop)
    (hw : I.Channel × List Bool → StateT State₁ PMF (List Bool))
    (h : (q : ι) → StateT State₂ PMF (E q)) (p : ProbOracleComp E α)
    (hstep : ∀ q s₁ s₂, R s₁ s₂ →
      ∃ coupling : PMF (List Bool × State₁ × State₂),
        coupling.map (fun x => (x.1, x.2.1)) = hw (I.channel q, I.request q) s₁ ∧
        coupling.map (fun x => (I.decodeReply q (List.take limit x.1), x.2.2)) = h q s₂ ∧
        ∀ x ∈ coupling.support, R x.2.1 x.2.2)
    (s₁ : State₁) (s₂ : State₂) (hinit : R s₁ s₂) :
    (ProbOracleComp.runWith hw (ProbOracleComp.lowerWith I limit p) s₁).map Prod.fst =
      (ProbOracleComp.runWith h p s₂).map Prod.fst := by
  induction p generalizing s₁ s₂ with
  | pure x => simp [ProbOracleComp.lowerWith, runWith_norm, pmf_norm]
  | liftBind q k ih =>
    cases q with
    | inl n =>
      change (ProbOracleComp.runWith hw
        (ProbOracleComp.lowerWith I limit (ProbOracleComp.sample (ProbComp.unifFin n) >>= k))
        s₁).map Prod.fst =
        (ProbOracleComp.runWith h (ProbOracleComp.sample (ProbComp.unifFin n) >>= k) s₂).map
          Prod.fst
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x s₁ s₂ hinit
    | inr q =>
      change (ProbOracleComp.runWith hw
        (ProbOracleComp.lowerWith I limit (ProbOracleComp.query q >>= k)) s₁).map Prod.fst =
        (ProbOracleComp.runWith h (ProbOracleComp.query q >>= k) s₂).map Prod.fst
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_bind, PMF.bind_map]
      obtain ⟨coupling, hleft, hright, hrel⟩ := hstep q s₁ s₂ hinit
      rw [← hleft, ← hright, PMF.bind_map, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun x hx =>
        ih (I.decodeReply q (List.take limit x.1)) x.2.1 x.2.2 (hrel x hx)

private theorem pure_coupling {ι : Type} {E : ι → Type} {State₁ State₂ : Type}
    {I : WordInterface E} {limit : ℕ} {R : State₁ → State₂ → Prop}
    {hw : I.Channel × List Bool → StateT State₁ PMF (List Bool)}
    {h : (q : ι) → StateT State₂ PMF (E q)} {q : ι} {s₁ s₁' : State₁} {s₂ s₂' : State₂}
    (r : E q) (hfit : (I.reply q r).length ≤ limit)
    (h1 : hw (I.channel q, I.request q) s₁ = PMF.pure (I.reply q r, s₁'))
    (h2 : h q s₂ = PMF.pure (r, s₂')) (hR : R s₁' s₂') :
    ∃ coupling : PMF (List Bool × State₁ × State₂),
      coupling.map (fun x => (x.1, x.2.1)) = hw (I.channel q, I.request q) s₁ ∧
      coupling.map (fun x => (I.decodeReply q (List.take limit x.1), x.2.2)) = h q s₂ ∧
      ∀ x ∈ coupling.support, R x.2.1 x.2.2 :=
  ⟨PMF.pure (I.reply q r, s₁', s₂'), by simp [h1],
    by simp [h2, List.take_of_length_le hfit, I.decodeReply_reply],
    fun x hx => by rw [PMF.mem_support_pure_iff] at hx; subst hx; exact hR⟩

private theorem fit_party_none (ctBound : ℕ → ℕ) (κ : ℕ) (q : Fin 2 × AEInput) :
    (aeExecWire.reply (.inl q) none).length ≤ aeReplyCap ctBound κ := by
  change (encOption encAEOutput none).length ≤ ctBound κ + κ + 4; simp

private theorem fit_party_received (ctBound : ℕ → ℕ) (κ : ℕ) (q : Fin 2 × AEInput)
    (m? : Option (List Bool)) (hm : ∀ m, m? = some m → m.length = κ) :
    (aeExecWire.reply (.inl q) (some (.received m?))).length ≤ aeReplyCap ctBound κ := by
  change (encOption encAEOutput (some (.received m?))).length ≤ ctBound κ + κ + 4
  cases m? with
  | none => simp [encAEOutput, encOption]
  | some m => have := hm m rfl; simp [encAEOutput, encOption, this]; omega

private theorem fit_net_none (ctBound : ℕ → ℕ) (κ : ℕ) (q : RoutedNetQ 2 AEInput AENetQ)
    (r : RoutedNetR AEOutput AENetR) (hr : r = .inl none ∨ r = .inr none) :
    (aeExecWire.reply (.inr q) r).length ≤ aeReplyCap ctBound κ := by
  rcases hr with rfl | rfl <;>
  · change (aeRealNetPort.reply _).length ≤ ctBound κ + κ + 4
    simp only [aeRealNetPort, WordPort.sum, aePartyPort, WordPort.party, aeNetPort, encSum,
      encOption_none, Sum.elim_inl, Sum.elim_inr, Function.Embedding.coeFn_mk, List.length_cons,
      List.length_nil]; omega

private theorem fit_net_some (ctBound : ℕ → ℕ) (κ : ℕ) (c : List Bool) (hc : c.length ≤ ctBound κ) :
    (aeRealNetPort.reply (.inr (some c))).length ≤ aeReplyCap ctBound κ := by
  change (encSum (encOption encAEOutput) (encOption encBits) (.inr (some c))).length ≤ _
  simp [encSum, encOption, aeReplyCap]; omega

/-! ### Honest case (`C = ∅`): real-world endpoint equality -/

private def realRedRel (E : SymmetricCipher) (κ : ℕ) (k : List Bool) :
    AERedState × List (List Bool) → RealAEState → Prop
  | (st, qs), rs =>
    rs.key = k ∧ rs.pending0 = st.pending0 ∧ rs.ready1 = st.ready1 ∧
    (∀ m, st.pending0 = some m → m.length = κ) ∧
    (∀ c, qs.contains c = (st.table.lookup c).isSome) ∧
    (∀ c m, st.table.lookup c = some m → m.length = κ ∧ decryptChecked E κ k c = some m)

private noncomputable def realRedHw (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (k : List Bool) : aeExecWire.Channel × List Bool →
      StateT (AERedState × List (List Bool)) PMF (List Bool) :=
  fun q state =>
    (ProbOracleComp.runWith (fun o s => ProbComp.eval (E.aeRealOracle κ k o s))
      ((aeReductionHandler κ (ctBound κ) q).run state.1) state.2).map
      (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))

private theorem decryptChecked_length_eq (E : SymmetricCipher) (κ : ℕ) (k c m : List Bool)
    (hm : decryptChecked E κ k c = some m) : m.length = κ := by
  unfold decryptChecked at hm; cases hd : E.decrypt κ k c with
  | none => simp only [hd, Option.filter_none, reduceCtorEq] at hm
  | some m' =>
    simp only [hd, Option.filter_some, beq_iff_eq] at hm
    by_cases hlen : m'.length = κ
    · simp only [hlen, ↓reduceIte, Option.some.injEq] at hm; exact hm ▸ hlen
    · simp only [hlen, ↓reduceIte, reduceCtorEq] at hm

private theorem realRedStep_party0 (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ) (k : List Bool)
    (inp : AEInput) (st : AERedState) (qs : List (List Bool)) (rs : RealAEState)
    (hrel : realRedRel E κ k (st, qs) rs) :
    ∃ coupling : PMF (List Bool × (AERedState × List (List Bool)) × RealAEState),
      coupling.map (fun x => (x.1, x.2.1)) =
        realRedHw E ctBound κ k (aeExecWire.channel (.inl (0, inp)),
          aeExecWire.request (.inl (0, inp))) (st, qs) ∧
      coupling.map (fun x => (aeExecWire.decodeReply (.inl (0, inp))
        (List.take (aeReplyCap ctBound κ) x.1), x.2.2)) =
        Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle (.inl (0, inp))).run rs) ∧
      ∀ x ∈ coupling.support, realRedRel E κ k x.2.1 x.2.2 := by
  rcases hrel with ⟨hkey, hp0, hr1, hplen, hqs, htbl⟩; subst k
  have hreal : Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle
      (.inl (0, inp))).run rs) = PMF.pure (RealAEState.partyStep E κ 0 inp rs) := by
    exact (closeEval_real_handle E ∅ κ (.inl (0, inp)) rs).trans
      (by simp only [Finset.notMem_empty, ↓reduceIte]; rfl)
  have pc (s₁' : AERedState × List (List Bool)) (s₂' : RealAEState) (r : Option AEOutput)
      (hfit : (aeExecWire.reply (.inl (0, inp)) r).length ≤ aeReplyCap ctBound κ)
      (h1 : realRedHw E ctBound κ rs.key (aeExecWire.channel (.inl (0, inp)),
        aeExecWire.request (.inl (0, inp))) (st, qs) =
        PMF.pure (aeExecWire.reply (.inl (0, inp)) r, s₁'))
      (h2 : Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle
        (.inl (0, inp))).run rs) = PMF.pure (r, s₂'))
      (hR : realRedRel E κ rs.key s₁' s₂') :=
    pure_coupling (I := aeExecWire) (limit := aeReplyCap ctBound κ) (R := realRedRel E κ rs.key)
      (hw := realRedHw E ctBound κ rs.key) (h := fun q s => Machine.closeEval
        (((corruptRouter ∅ (aeProtocol E κ ∅)).handle q).run s))
      (q := .inl (0, inp)) (s₁ := (st, qs)) (s₂ := rs) r hfit h1 h2 hR
  cases inp with
  | send m =>
    by_cases hcond : (st.pending0.isNone && (m.length == κ)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact pc ({ st with pending0 := some m }, qs) { rs with pending0 := some m } none
        (fit_party_none ctBound κ _)
        (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
          Decoder.decode_enc, hcond, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          runWith_norm, pmf_norm])
        (by rw [hreal]; simp [RealAEState.partyStep, hp0, hcond]; rfl)
        ⟨rfl, rfl, hr1, fun m' hm' => by cases hm'; exact hcond.2, hqs, htbl⟩
    · exact pc (st, qs) rs none (fit_party_none ctBound κ _)
        (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
          Decoder.decode_enc, hcond, ↓reduceIte, Bool.false_eq_true, runWith_norm, pmf_norm])
        (by rw [hreal]; simp [RealAEState.partyStep, hp0, hcond]; rfl)
        ⟨rfl, hp0, hr1, hplen, hqs, htbl⟩
  | poll =>
    exact pc (st, qs) rs none (fit_party_none ctBound κ _)
      (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
        Decoder.decode_enc, ↓reduceIte, runWith_norm, pmf_norm])
      (by rw [hreal]; simp [RealAEState.partyStep]; rfl)
      ⟨rfl, hp0, hr1, hplen, hqs, htbl⟩

private theorem realRedStep_party1 (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ) (k : List Bool)
    {i : Fin 2} (hi0 : i ≠ 0) (inp : AEInput) (st : AERedState) (qs : List (List Bool))
    (rs : RealAEState) (hrel : realRedRel E κ k (st, qs) rs) :
    ∃ coupling : PMF (List Bool × (AERedState × List (List Bool)) × RealAEState),
      coupling.map (fun x => (x.1, x.2.1)) =
        realRedHw E ctBound κ k (aeExecWire.channel (.inl (i, inp)),
          aeExecWire.request (.inl (i, inp))) (st, qs) ∧
      coupling.map (fun x => (aeExecWire.decodeReply (.inl (i, inp))
        (List.take (aeReplyCap ctBound κ) x.1), x.2.2)) =
        Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle (.inl (i, inp))).run rs) ∧
      ∀ x ∈ coupling.support, realRedRel E κ k x.2.1 x.2.2 := by
  rcases hrel with ⟨hkey, hp0, hr1, hplen, hqs, htbl⟩; subst k
  have hreal : Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle
      (.inl (i, inp))).run rs) = PMF.pure (RealAEState.partyStep E κ i inp rs) := by
    exact (closeEval_real_handle E ∅ κ (.inl (i, inp)) rs).trans
      (by simp only [Finset.notMem_empty, ↓reduceIte]; rfl)
  have pc (s₁' : AERedState × List (List Bool)) (s₂' : RealAEState) (r : Option AEOutput)
      (hfit : (aeExecWire.reply (.inl (i, inp)) r).length ≤ aeReplyCap ctBound κ)
      (h1 : realRedHw E ctBound κ rs.key (aeExecWire.channel (.inl (i, inp)),
        aeExecWire.request (.inl (i, inp))) (st, qs) =
        PMF.pure (aeExecWire.reply (.inl (i, inp)) r, s₁'))
      (h2 : Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle
        (.inl (i, inp))).run rs) = PMF.pure (r, s₂'))
      (hR : realRedRel E κ rs.key s₁' s₂') :=
    pure_coupling (I := aeExecWire) (limit := aeReplyCap ctBound κ) (R := realRedRel E κ rs.key)
      (hw := realRedHw E ctBound κ rs.key) (h := fun q s => Machine.closeEval
        (((corruptRouter ∅ (aeProtocol E κ ∅)).handle q).run s))
      (q := .inl (i, inp)) (s₁ := (st, qs)) (s₂ := rs) r hfit h1 h2 hR
  cases inp with
  | send _ =>
    exact pc (st, qs) rs none (fit_party_none ctBound κ _)
      (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
        Decoder.decode_enc, hi0, ↓reduceIte, runWith_norm, pmf_norm])
      (by rw [hreal]; simp [RealAEState.partyStep, hi0]; rfl)
      ⟨rfl, hp0, hr1, hplen, hqs, htbl⟩
  | poll => cases hst1 : st.ready1 with
    | none =>
      exact pc (st, qs) rs none (fit_party_none ctBound κ _)
        (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
          Decoder.decode_enc, hi0, hst1, ↓reduceIte, runWith_norm, pmf_norm])
        (by rw [hreal]; simp [RealAEState.partyStep, hi0, hr1, hst1]; rfl)
        ⟨rfl, hp0, hr1, hplen, hqs, htbl⟩
    | some c => cases hlu : st.table.lookup c with
      | some m =>
        obtain ⟨hmlen, hdec⟩ := htbl c m hlu
        exact pc ({ st with ready1 := none }, qs) { rs with ready1 := none }
          (some (.received (some m)))
          (fit_party_received ctBound κ _ _ fun _ h => by cases h; exact hmlen)
          (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
            WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
            Decoder.decode_enc, hi0, hst1, hlu, ↓reduceIte, runWith_norm, pmf_norm])
          (by rw [hreal]; simp [RealAEState.partyStep, hi0, hr1, hst1, hdec]; rfl)
          ⟨rfl, hp0, rfl, hplen, hqs, htbl⟩
      | none =>
        have hnc : qs.contains c = false := by rw [hqs c, hlu]; rfl
        exact pc ({ st with ready1 := none }, qs) { rs with ready1 := none }
          (some (.received (decryptChecked E κ rs.key c)))
          (fit_party_received ctBound κ _ _ (decryptChecked_length_eq E κ rs.key c))
          (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
            WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
            Decoder.decode_enc, hi0, hst1, hlu, hnc, ↓reduceIte, SymmetricCipher.aeRealOracle,
            Bool.false_eq_true, runWith_norm, pmf_norm, decodeFixedLenOpt_take_encOption,
            decryptChecked])
          (by rw [hreal]; simp [RealAEState.partyStep, hi0, hr1, hst1]; rfl)
          ⟨rfl, hp0, rfl, hplen, hqs, htbl⟩

private theorem realRedStep_deliverSend (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (hct : E.CiphertextLengthLE κ (ctBound κ)) (k : List Bool) (hk : k ∈ (E.keyGen κ).eval.support)
    (st : AERedState) (qs : List (List Bool)) (rs : RealAEState)
    (hrel : realRedRel E κ k (st, qs) rs) :
    ∃ coupling : PMF (List Bool × (AERedState × List (List Bool)) × RealAEState),
      coupling.map (fun x => (x.1, x.2.1)) =
        realRedHw E ctBound κ k (aeExecWire.channel (.inr (.inr .deliverSend)),
          aeExecWire.request (.inr (.inr .deliverSend))) (st, qs) ∧
      coupling.map (fun x => (aeExecWire.decodeReply (.inr (.inr .deliverSend))
        (List.take (aeReplyCap ctBound κ) x.1), x.2.2)) =
        Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle
          (.inr (.inr .deliverSend))).run rs) ∧
      ∀ x ∈ coupling.support, realRedRel E κ k x.2.1 x.2.2 := by
  rcases hrel with ⟨hkey, hp0, hr1, hplen, hqs, htbl⟩; subst k
  cases hp : st.pending0 with
  | none =>
    exact pure_coupling (I := aeExecWire) (limit := aeReplyCap ctBound κ)
      (R := realRedRel E κ rs.key) (hw := realRedHw E ctBound κ rs.key)
      (h := fun q s => Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle q).run s))
      (q := .inr (.inr .deliverSend)) (s₁ := (st, qs)) (s₂ := rs) (s₁' := (st, qs)) (s₂' := rs)
      (.inr none) (fit_net_none ctBound κ _ _ (Or.inr rfl))
      (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler,
        Decoder.decode_enc, hp, runWith_norm, pmf_norm])
      ((closeEval_real_handle E ∅ κ (.inr (.inr .deliverSend)) rs).trans
        (by simp [RealAEState.netStep, hp0, hp, PMF.pure_map]; rfl))
      ⟨rfl, hp0, hr1, hplen, hqs, htbl⟩
  | some m =>
    have hmlen : m.length = κ := hplen m hp
    refine ⟨(E.encrypt κ rs.key m).eval.map (fun c =>
      (aeRealNetPort.reply (.inr (some c)),
        ({ st with pending0 := none, table := insertTableIfAbsent st.table c m }, c :: qs),
        { rs with pending0 := none })), ?_, ?_, ?_⟩
    · simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler, Decoder.decode_enc, hp, hmlen,
        beq_self_eq_true, ↓reduceIte, SymmetricCipher.aeRealOracle, Bool.false_eq_true,
        runWith_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      simp [List.take_of_length_le (hct rs.key hk m hmlen c hc)]
    · refine Eq.trans ?_ (closeEval_real_handle E ∅ κ (.inr (.inr .deliverSend)) rs).symm
      simp only [aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        RealAEState.netStep, hp0, hp, ProbComp.eval_map, PMF.map, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      have hfit := fit_net_some ctBound κ c (hct rs.key hk m hmlen c hc)
      simp only [List.take_of_length_le hfit, Decoder.decode_enc]; rfl
    · intro x hx; rw [PMF.mem_support_map_iff] at hx; rcases hx with ⟨c, hc, rfl⟩
      refine ⟨rfl, rfl, hr1, fun _ h => by simp at h,
        fun c' => by simp only [List.contains_cons, isSome_lookup_insertTableIfAbsent, hqs c'],
        fun c' m' hlu' => ?_⟩
      unfold insertTableIfAbsent at hlu'; split_ifs at hlu'
      · exact htbl c' m' hlu'
      · simp only [List.lookup_cons] at hlu'
        cases hcc : (c' == c) with
        | true =>
          simp only [hcc, Option.some.injEq] at hlu'; subst hlu'; rw [beq_iff_eq.mp hcc]
          exact ⟨hmlen, by
            simp [decryptChecked, E.decrypt_encrypt κ rs.key hk m hmlen c hc, hmlen]⟩
        | false => simp only [hcc] at hlu'; exact htbl c' m' hlu'

private theorem realRedStep_net (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (hct : E.CiphertextLengthLE κ (ctBound κ)) (k : List Bool) (hk : k ∈ (E.keyGen κ).eval.support)
    (rq : RoutedNetQ 2 AEInput AENetQ) (st : AERedState) (qs : List (List Bool)) (rs : RealAEState)
    (hrel : realRedRel E κ k (st, qs) rs) :
    ∃ coupling : PMF (List Bool × (AERedState × List (List Bool)) × RealAEState),
      coupling.map (fun x => (x.1, x.2.1)) =
        realRedHw E ctBound κ k (aeExecWire.channel (.inr rq),
          aeExecWire.request (.inr rq)) (st, qs) ∧
      coupling.map (fun x => (aeExecWire.decodeReply (.inr rq)
        (List.take (aeReplyCap ctBound κ) x.1), x.2.2)) =
        Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle (.inr rq)).run rs) ∧
      ∀ x ∈ coupling.support, realRedRel E κ k x.2.1 x.2.2 := by
  rcases hrel with ⟨hkey, hp0, hr1, hplen, hqs, htbl⟩; subst k
  have pc (s₁' : AERedState × List (List Bool)) (s₂' : RealAEState)
      (r : RoutedNetR AEOutput AENetR)
      (hfit : (aeExecWire.reply (.inr rq) r).length ≤ aeReplyCap ctBound κ)
      (h1 : realRedHw E ctBound κ rs.key (aeExecWire.channel (.inr rq),
        aeExecWire.request (.inr rq)) (st, qs) = PMF.pure (aeExecWire.reply (.inr rq) r, s₁'))
      (h2 : Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle (.inr rq)).run rs) =
        PMF.pure (r, s₂'))
      (hR : realRedRel E κ rs.key s₁' s₂') :=
    pure_coupling (I := aeExecWire) (limit := aeReplyCap ctBound κ) (R := realRedRel E κ rs.key)
      (hw := realRedHw E ctBound κ rs.key) (h := fun q s => Machine.closeEval
        (((corruptRouter ∅ (aeProtocol E κ ∅)).handle q).run s))
      (q := .inr rq) (s₁ := (st, qs)) (s₂ := rs) r hfit h1 h2 hR
  cases rq with
  | inl _ =>
    exact pc (st, qs) rs (.inl none) (fit_net_none ctBound κ _ _ (Or.inl rfl))
      (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler,
        Decoder.decode_enc, runWith_norm, pmf_norm])
      ((closeEval_real_handle E ∅ κ (.inr (.inl _)) rs).trans
        (by simp only [Finset.notMem_empty, ↓reduceIte]; rfl))
      ⟨rfl, hp0, hr1, hplen, hqs, htbl⟩
  | inr nq => cases nq with
    | deliverSend =>
      exact realRedStep_deliverSend E ctBound κ hct rs.key hk st qs rs
        ⟨rfl, hp0, hr1, hplen, hqs, htbl⟩
    | deliverRecv c =>
      exact pc ({ st with ready1 := some c }, qs) { rs with ready1 := some c } (.inr none)
        (fit_net_none ctBound κ _ _ (Or.inr rfl))
        (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler,
          Decoder.decode_enc, runWith_norm, pmf_norm])
        ((closeEval_real_handle E ∅ κ (.inr (.inr (.deliverRecv c))) rs).trans
          (by simp [RealAEState.netStep, PMF.pure_map]; rfl))
        ⟨rfl, hp0, rfl, hplen, hqs, htbl⟩
    | getKey =>
      exact pc (st, qs) rs (.inr none) (fit_net_none ctBound κ _ _ (Or.inr rfl))
        (by simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler,
          Decoder.decode_enc, runWith_norm, pmf_norm])
        ((closeEval_real_handle E ∅ κ (.inr (.inr .getKey)) rs).trans
          (by simp [RealAEState.netStep, PMF.pure_map]; rfl))
        ⟨rfl, hp0, hr1, hplen, hqs, htbl⟩

/-- Real-world endpoint equality: `E.aeRealGame (ucToAEAdversary ctBound A Z draw) κ` has the
exact same distribution as `Computational.sampled (exec (aeProtocol E) A ∅ Z) draw κ`. -/
theorem eval_aeRealGame_ucToAEAdversary {Q R : Type} (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) (κ : ℕ) :
    (E.aeRealGame (ucToAEAdversary ctBound A Z draw) κ).eval =
      Computational.sampled (exec (aeProtocol E) A ∅ Z) draw κ := by
  simp only [SymmetricCipher.aeRealGame, ucToAEAdversary, Computational.sampled,
    runWith_norm, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun z _ => ?_
  rw [exec_eq_exec_dummy, exec_dummyAdversary, eval_machine_run_eq_bind_runWith]
  let mkInit : List Bool → (corruptRouter ∅ (aeProtocol E κ ∅)).State :=
    fun k => ({ key := k } : RealAEState)
  have hinit : (corruptRouter ∅ (aeProtocol E κ ∅)).init.eval =
      PMF.map mkInit (E.keyGen κ).eval := by
    simp only [corruptRouter, aeProtocol, mkInit, pmf_norm, PMF.map]
  rw [hinit, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hsim := runWith_lowerWith_simulation aeExecWire (aeReplyCap ctBound κ) (realRedRel E κ k)
    (realRedHw E ctBound κ k)
    (fun q st => (Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle q).run st) :
      PMF (_ × RealAEState)))
    (absorbAdversary ∅ A Z κ z)
    (fun q ⟨st, qs⟩ rs hrel => by
      rcases q with ⟨i, inp⟩ | rq
      · by_cases hi0 : i = 0
        · subst hi0; exact realRedStep_party0 E ctBound κ k inp st qs rs hrel
        · exact realRedStep_party1 E ctBound κ k hi0 inp st qs rs hrel
      · exact realRedStep_net E ctBound κ (hct κ) k hk rq st qs rs hrel)
    ({}, []) { key := k }
    ⟨rfl, rfl, rfl, fun _ h => by simp at h, fun _ => by simp, fun _ _ h => by simp at h⟩
  dsimp only [mkInit]
  simp only [PMF.map, Function.comp_def, pmf_norm] at hsim ⊢
  exact hsim

/-! ### Honest case (`C = ∅`): ideal-world endpoint equality -/

private def idealRedRel (κ : ℕ) (k : List Bool) :
    AERedState × Unit → List Bool × AEState → Prop
  | (st, _), (ks, fs) =>
    ks = k ∧ fs.secParam = κ ∧ fs.anyCorrupt = false ∧
    fs.pending0 = st.pending0 ∧ fs.ready1 = st.ready1.map AEReady1.tableRef ∧
    fs.table = st.table ∧ (∀ m, st.pending0 = some m → m.length = κ) ∧
    (∀ c m, st.table.lookup c = some m → m.length = κ)

private noncomputable def idealRedHw (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (k : List Bool) : aeExecWire.Channel × List Bool →
      StateT (AERedState × Unit) PMF (List Bool) :=
  fun q state =>
    (ProbOracleComp.runWith (fun o s => ProbComp.eval (E.aeIdealOracle κ k o s))
      ((aeReductionHandler κ (ctBound κ) q).run state.1) state.2).map
      (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))

private theorem closeEval_ideal_handle_inl (E : SymmetricCipher) (κ : ℕ) (i : Fin 2) (inp : AEInput)
    (ks : List Bool) (fs : AEState) :
    Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
        (.inl (i, inp))).run (ks, fs)) =
      PMF.pure ((AEState.input (fun κ m => m.length == κ) i inp fs).1, ks,
        (AEState.input (fun κ m => m.length == κ) i inp fs).2) := by
  have h1 := execMachine_handle_inl_of_notMem faeFixedLen.toProtocol (aeSim E) κ ∅
    (Finset.notMem_empty i) inp
    ((ks, fs) : (execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).State)
  exact (congrArg Machine.closeEval h1).trans (by
    simp only [IdealFunctionality.toProtocol, faeFixedLen, fae, StateT.run]
    rw [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]; rfl)

private theorem closeEval_ideal_handle_inr (E : SymmetricCipher) (κ : ℕ)
    (rq : RoutedNetQ 2 AEInput AENetQ) (ks : List Bool) (fs : AEState) :
    Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
        (.inr rq)).run (ks, fs)) =
      (Machine.closeEval ((corruptRouter ∅ (faeFixedLen.toProtocol κ ∅)).runFrom
        (liftNet (((aeSim E κ ∅).handle rq).run ks)) fs)).map fun p => (p.1.1, p.1.2, p.2) := by
  have h1 := execMachine_handle_inr faeFixedLen.toProtocol (aeSim E) κ ∅ rq
    ((ks, fs) : (execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).State)
  exact (congrArg Machine.closeEval h1).trans (Machine.closeEval_map _ _)

private theorem idealRedStep_party0 (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ) (k : List Bool)
    (inp : AEInput) (st : AERedState) (u : Unit) (ks : List Bool) (fs : AEState)
    (hrel : idealRedRel κ k (st, u) (ks, fs)) :
    ∃ coupling : PMF (List Bool × (AERedState × Unit) × (List Bool × AEState)),
      coupling.map (fun x => (x.1, x.2.1)) =
        idealRedHw E ctBound κ k (aeExecWire.channel (.inl (0, inp)),
          aeExecWire.request (.inl (0, inp))) (st, u) ∧
      coupling.map (fun x => (aeExecWire.decodeReply (.inl (0, inp))
        (List.take (aeReplyCap ctBound κ) x.1), x.2.2)) =
        Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
          (.inl (0, inp))).run (ks, fs)) ∧
      ∀ x ∈ coupling.support, idealRedRel κ k x.2.1 x.2.2 := by
  rcases hrel with ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩; cases u
  have pc (s₁' : AERedState × Unit) (s₂' : List Bool × AEState) (r : Option AEOutput)
      (hfit : (aeExecWire.reply (.inl (0, inp)) r).length ≤ aeReplyCap ctBound κ)
      (h1 : idealRedHw E ctBound κ ks (aeExecWire.channel (.inl (0, inp)),
        aeExecWire.request (.inl (0, inp))) (st, ()) =
        PMF.pure (aeExecWire.reply (.inl (0, inp)) r, s₁'))
      (h2 : Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
        (.inl (0, inp))).run (ks, fs)) = PMF.pure (r, s₂'))
      (hR : idealRedRel κ ks s₁' s₂') :=
    pure_coupling (I := aeExecWire) (limit := aeReplyCap ctBound κ) (R := idealRedRel κ ks)
      (hw := idealRedHw E ctBound κ ks) (h := fun q s => Machine.closeEval
        (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle q).run s))
      (q := .inl (0, inp)) (s₁ := (st, ())) (s₂ := (ks, fs)) r hfit h1 h2 hR
  cases inp with
  | send m =>
    by_cases hcond : (st.pending0.isNone && (m.length == κ)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact pc ({ st with pending0 := some m }, ()) (ks, { fs with pending0 := some m }) none
        (fit_party_none ctBound κ _)
        (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
          Decoder.decode_enc, hcond, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          runWith_norm, pmf_norm])
        (by rw [closeEval_ideal_handle_inl]; simp [AEState.input, hsec, hp0, hcond]; rfl)
        ⟨rfl, hsec, hac, rfl, hr1, htblEq, fun m' hm' => by cases hm'; exact hcond.2, htblLen⟩
    · exact pc (st, ()) (ks, fs) none (fit_party_none ctBound κ _)
        (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
          Decoder.decode_enc, hcond, ↓reduceIte, Bool.false_eq_true, runWith_norm, pmf_norm])
        (by rw [closeEval_ideal_handle_inl]; simp [AEState.input, hsec, hp0, hcond]; rfl)
        ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩
  | poll =>
    exact pc (st, ()) (ks, fs) none (fit_party_none ctBound κ _)
      (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
        Decoder.decode_enc, ↓reduceIte, runWith_norm, pmf_norm])
      (by rw [closeEval_ideal_handle_inl]; simp [AEState.input]; rfl)
      ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩

private theorem idealRedStep_party1 (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ) (k : List Bool)
    {i : Fin 2} (hi0 : i ≠ 0) (inp : AEInput) (st : AERedState) (u : Unit) (ks : List Bool)
    (fs : AEState) (hrel : idealRedRel κ k (st, u) (ks, fs)) :
    ∃ coupling : PMF (List Bool × (AERedState × Unit) × (List Bool × AEState)),
      coupling.map (fun x => (x.1, x.2.1)) =
        idealRedHw E ctBound κ k (aeExecWire.channel (.inl (i, inp)),
          aeExecWire.request (.inl (i, inp))) (st, u) ∧
      coupling.map (fun x => (aeExecWire.decodeReply (.inl (i, inp))
        (List.take (aeReplyCap ctBound κ) x.1), x.2.2)) =
        Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
          (.inl (i, inp))).run (ks, fs)) ∧
      ∀ x ∈ coupling.support, idealRedRel κ k x.2.1 x.2.2 := by
  rcases hrel with ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩; cases u
  have pc (s₁' : AERedState × Unit) (s₂' : List Bool × AEState) (r : Option AEOutput)
      (hfit : (aeExecWire.reply (.inl (i, inp)) r).length ≤ aeReplyCap ctBound κ)
      (h1 : idealRedHw E ctBound κ ks (aeExecWire.channel (.inl (i, inp)),
        aeExecWire.request (.inl (i, inp))) (st, ()) =
        PMF.pure (aeExecWire.reply (.inl (i, inp)) r, s₁'))
      (h2 : Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
        (.inl (i, inp))).run (ks, fs)) = PMF.pure (r, s₂'))
      (hR : idealRedRel κ ks s₁' s₂') :=
    pure_coupling (I := aeExecWire) (limit := aeReplyCap ctBound κ) (R := idealRedRel κ ks)
      (hw := idealRedHw E ctBound κ ks) (h := fun q s => Machine.closeEval
        (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle q).run s))
      (q := .inl (i, inp)) (s₁ := (st, ())) (s₂ := (ks, fs)) r hfit h1 h2 hR
  cases inp with
  | send _ =>
    exact pc (st, ()) (ks, fs) none (fit_party_none ctBound κ _)
      (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
        Decoder.decode_enc, hi0, ↓reduceIte, runWith_norm, pmf_norm])
      (by rw [closeEval_ideal_handle_inl]; simp [AEState.input, hi0]; rfl)
      ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩
  | poll => cases hst1 : st.ready1 with
    | none =>
      exact pc (st, ()) (ks, fs) none (fit_party_none ctBound κ _)
        (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
          Decoder.decode_enc, hi0, hst1, ↓reduceIte, runWith_norm, pmf_norm])
        (by rw [closeEval_ideal_handle_inl]; simp [AEState.input, hi0, hr1, hst1]; rfl)
        ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩
    | some c => cases hlu : st.table.lookup c with
      | some m =>
        exact pc ({ st with ready1 := none }, ()) (ks, { fs with ready1 := none })
          (some (.received (some m)))
          (fit_party_received ctBound κ _ _ fun _ h => by cases h; exact htblLen c m hlu)
          (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
            WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
            Decoder.decode_enc, hi0, hst1, hlu, ↓reduceIte, runWith_norm, pmf_norm])
          (by rw [closeEval_ideal_handle_inl]
              simp [AEState.input, AEReady1.resolve, hi0, hr1, hst1, htblEq, hlu]; rfl)
          ⟨rfl, hsec, hac, hp0, rfl, htblEq, hplen, htblLen⟩
      | none =>
        exact pc ({ st with ready1 := none }, ()) (ks, { fs with ready1 := none })
          (some (.received none)) (fit_party_received ctBound κ _ _ fun _ h => by cases h)
          (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
            WordInterface.net, Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler,
            Decoder.decode_enc, hi0, hst1, hlu, ↓reduceIte, SymmetricCipher.aeIdealOracle,
            decodeFixedLenOpt, runWith_norm, pmf_norm, List.take_nil])
          (by rw [closeEval_ideal_handle_inl]
              simp [AEState.input, AEReady1.resolve, hi0, hr1, hst1, htblEq, hlu]; rfl)
          ⟨rfl, hsec, hac, hp0, rfl, htblEq, hplen, htblLen⟩

private theorem idealRedStep_deliverSend (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (hct : E.CiphertextLengthLE κ (ctBound κ)) (k : List Bool) (hk : k ∈ (E.keyGen κ).eval.support)
    (st : AERedState) (fs : AEState) (hrel : idealRedRel κ k (st, ()) (k, fs)) :
    ∃ coupling : PMF (List Bool × (AERedState × Unit) × (List Bool × AEState)),
      coupling.map (fun x => (x.1, x.2.1)) =
        idealRedHw E ctBound κ k (aeExecWire.channel (.inr (.inr .deliverSend)),
          aeExecWire.request (.inr (.inr .deliverSend))) (st, ()) ∧
      coupling.map (fun x => (aeExecWire.decodeReply (.inr (.inr .deliverSend))
        (List.take (aeReplyCap ctBound κ) x.1), x.2.2)) =
        Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
          (.inr (.inr .deliverSend))).run (k, fs)) ∧
      ∀ x ∈ coupling.support, idealRedRel κ k x.2.1 x.2.2 := by
  rcases hrel with ⟨_, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩
  have hk_len : k.length ≤ keyLenBound E κ := keyLenBound_ge E κ k hk
  cases hp : st.pending0 with
  | none =>
    exact pure_coupling (I := aeExecWire) (limit := aeReplyCap ctBound κ) (R := idealRedRel κ k)
      (hw := idealRedHw E ctBound κ k) (h := fun q s => Machine.closeEval
        (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle q).run s))
      (q := .inr (.inr .deliverSend)) (s₁ := (st, ())) (s₂ := (k, fs))
      (s₁' := (st, ())) (s₂' := (k, fs))
      (.inr none) (fit_net_none ctBound κ _ _ (Or.inr rfl))
      (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler,
        Decoder.decode_enc, hp, runWith_norm, pmf_norm])
      ((closeEval_ideal_handle_inr E κ (.inr .deliverSend) k fs).trans (by
        dsimp only [aeSim, aeSimOf, liftNet, StateT.run]; rw [closeEval_runFrom_ideal_query]
        simp only [AEState.backdoor, hp0, hp, Option.map_none, PMF.pure_bind,
          closeEval_runFrom_liftRight_pure]; exact map_assoc_pure _ _ _))
      ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩
  | some m =>
    have hmlen : m.length = κ := hplen m hp
    refine ⟨(E.encrypt κ k (List.replicate κ false)).eval.map (fun c =>
      (aeRealNetPort.reply (.inr (some c)),
        ({ st with pending0 := none, table := insertTableIfAbsent st.table c m }, ()),
        (k, { fs with pending0 := none, table := insertTableIfAbsent fs.table c m }))), ?_, ?_, ?_⟩
    · simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler, Decoder.decode_enc, hp, hmlen,
        beq_self_eq_true, ↓reduceIte, SymmetricCipher.aeIdealOracle, Bool.false_eq_true,
        runWith_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      simp [List.take_of_length_le (hct k hk (List.replicate κ false) List.length_replicate c hc)]
    · refine Eq.trans ?_ (closeEval_ideal_handle_inr E κ (.inr .deliverSend) k fs).symm
      dsimp only [aeSim, aeSimOf, liftNet, StateT.run]; rw [closeEval_runFrom_ideal_query]
      simp only [aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        AEState.backdoor, hp0, hp, hac, Bool.false_eq_true, ↓reduceIte, Option.map_some, hmlen,
        beq_self_eq_true, hk_len, PMF.pure_bind, closeEval_runFrom_liftRight_sample, PMF.map_bind,
        PMF.map_comp]
      rw [PMF.map]; refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      dsimp only [Function.comp_def]; rw [closeEval_runFrom_ideal_query]
      have hfit := fit_net_some ctBound κ c
        (hct k hk (List.replicate κ false) List.length_replicate c hc)
      simp only [AEState.backdoor, hp0, hp, hac, Bool.false_eq_true, ↓reduceIte,
        closeEval_runFrom_liftRight_pure, List.take_of_length_le hfit, Decoder.decode_enc]
      have h1 := map_assoc_bind_pure (α := RoutedNetR AEOutput AENetR)
        ((Sum.inr AEBackR.ack : RoutedNetR AEOutput AEBackR),
          { fs with pending0 := none, table := insertTableIfAbsent fs.table c m })
        (fun r => ((Sum.inr (some c), k), r.2))
      rw [hac] at h1; exact h1.symm
    · intro x hx; rw [PMF.mem_support_map_iff] at hx; rcases hx with ⟨c, _, rfl⟩
      refine ⟨rfl, hsec, hac, rfl, hr1, by simp [htblEq], fun _ h => by simp at h,
        fun c' m' hlu' => ?_⟩
      unfold insertTableIfAbsent at hlu'; split_ifs at hlu'
      · exact htblLen c' m' hlu'
      · simp only [List.lookup_cons] at hlu'; cases hcc : (c' == c) <;> simp only [hcc] at hlu'
        · exact htblLen c' m' hlu'
        · cases hlu'; exact hmlen

private theorem idealRedStep_net (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (hct : E.CiphertextLengthLE κ (ctBound κ)) (k : List Bool) (hk : k ∈ (E.keyGen κ).eval.support)
    (rq : RoutedNetQ 2 AEInput AENetQ) (st : AERedState) (u : Unit) (ks : List Bool) (fs : AEState)
    (hrel : idealRedRel κ k (st, u) (ks, fs)) :
    ∃ coupling : PMF (List Bool × (AERedState × Unit) × (List Bool × AEState)),
      coupling.map (fun x => (x.1, x.2.1)) =
        idealRedHw E ctBound κ k (aeExecWire.channel (.inr rq),
          aeExecWire.request (.inr rq)) (st, u) ∧
      coupling.map (fun x => (aeExecWire.decodeReply (.inr rq)
        (List.take (aeReplyCap ctBound κ) x.1), x.2.2)) =
        Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
          (.inr rq)).run (ks, fs)) ∧
      ∀ x ∈ coupling.support, idealRedRel κ k x.2.1 x.2.2 := by
  rcases hrel with ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩; cases u
  have pc (s₁' : AERedState × Unit) (s₂' : List Bool × AEState) (r : RoutedNetR AEOutput AENetR)
      (hfit : (aeExecWire.reply (.inr rq) r).length ≤ aeReplyCap ctBound κ)
      (h1 : idealRedHw E ctBound κ ks (aeExecWire.channel (.inr rq),
        aeExecWire.request (.inr rq)) (st, ()) = PMF.pure (aeExecWire.reply (.inr rq) r, s₁'))
      (h2 : Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
        (.inr rq)).run (ks, fs)) = PMF.pure (r, s₂'))
      (hR : idealRedRel κ ks s₁' s₂') :=
    pure_coupling (I := aeExecWire) (limit := aeReplyCap ctBound κ) (R := idealRedRel κ ks)
      (hw := idealRedHw E ctBound κ ks) (h := fun q s => Machine.closeEval
        (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle q).run s))
      (q := .inr rq) (s₁ := (st, ())) (s₂ := (ks, fs)) r hfit h1 h2 hR
  cases rq with
  | inl i_inp =>
    exact pc (st, ()) (ks, fs) (.inl none) (fit_net_none ctBound κ _ _ (Or.inl rfl))
      (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler,
        Decoder.decode_enc, runWith_norm, pmf_norm])
      ((closeEval_ideal_handle_inr E κ (.inl i_inp) ks fs).trans (by
        dsimp only [aeSim, aeSimOf, liftNet, StateT.run]
        rw [closeEval_runFrom_ideal_query]
        simp only [Finset.notMem_empty, ↓reduceIte, PMF.pure_bind,
          closeEval_runFrom_liftRight_pure]
        exact map_assoc_pure _ _ _))
      ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩
  | inr nq => cases nq with
    | deliverSend =>
      exact idealRedStep_deliverSend E ctBound κ hct ks hk st fs
        ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩
    | deliverRecv c =>
      exact pc ({ st with ready1 := some c }, ()) (ks, { fs with ready1 := some (.tableRef c) })
        (.inr none) (fit_net_none ctBound κ _ _ (Or.inr rfl))
        (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler,
          Decoder.decode_enc, runWith_norm, pmf_norm])
        ((closeEval_ideal_handle_inr E κ (.inr (.deliverRecv c)) ks fs).trans (by
          dsimp only [aeSim, aeSimOf, liftNet, StateT.run]
          rw [closeEval_runFrom_ideal_query]
          simp only [AEState.backdoor, hac, Bool.false_eq_true, ↓reduceIte,
            closeEval_runFrom_liftRight_pure]
          exact map_assoc_bind_pure _ _))
        ⟨rfl, hsec, hac, hp0, rfl, htblEq, hplen, htblLen⟩
    | getKey =>
      exact pc (st, ()) (ks, fs) (.inr none) (fit_net_none ctBound κ _ _ (Or.inr rfl))
        (by simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler,
          Decoder.decode_enc, runWith_norm, pmf_norm])
        ((closeEval_ideal_handle_inr E κ (.inr .getKey) ks fs).trans (by
          dsimp only [aeSim, aeSimOf, liftNet, StateT.run]
          rw [closeEval_runFrom_liftRight_pure]
          simp only [Finset.not_nonempty_empty, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
          exact map_assoc_pure _ _ _))
        ⟨rfl, hsec, hac, hp0, hr1, htblEq, hplen, htblLen⟩

/-- Ideal-world endpoint equality: `E.aeIdealGame (ucToAEAdversary ctBound A Z draw) κ` has the
exact same distribution as
`Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z) draw κ`. -/
theorem eval_aeIdealGame_ucToAEAdversary {Q R : Type} (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) (κ : ℕ) :
    (E.aeIdealGame (ucToAEAdversary ctBound A Z draw) κ).eval =
      Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z) draw κ := by
  simp only [SymmetricCipher.aeIdealGame, ucToAEAdversary, Computational.sampled,
    runWith_norm, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun z _ => ?_
  rw [exec_compSim]; unfold exec; rw [eval_machine_run_eq_bind_runWith]
  let mkInit : List Bool → (execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).State :=
    fun k => (k, ({ secParam := κ, anyCorrupt := false } : AEState))
  have hinit : (execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).init.eval =
      PMF.map mkInit (E.keyGen κ).eval := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      aeSim, aeSimOf, IdealFunctionality.toProtocol, faeFixedLen, fae, mkInit,
      Finset.not_nonempty_empty, decide_false, pmf_norm, PMF.map]
  rw [hinit, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hsim := runWith_lowerWith_simulation aeExecWire (aeReplyCap ctBound κ) (idealRedRel κ k)
    (idealRedHw E ctBound κ k)
    (fun q st => (Machine.closeEval
      (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle q).run st) :
      PMF (_ × (List Bool × AEState))))
    (absorbAdversary ∅ A Z κ z)
    (fun q ⟨st, u⟩ ⟨ks, fs⟩ hrel => by
      rcases q with ⟨i, inp⟩ | rq
      · by_cases hi0 : i = 0
        · subst hi0; exact idealRedStep_party0 E ctBound κ k inp st u ks fs hrel
        · exact idealRedStep_party1 E ctBound κ k hi0 inp st u ks fs hrel
      · exact idealRedStep_net E ctBound κ (hct κ) k hk rq st u ks fs hrel)
    ({}, ()) (k, { secParam := κ, anyCorrupt := false })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  dsimp only [mkInit]
  simp only [PMF.map, Function.comp_def, pmf_norm] at hsim ⊢
  exact hsim

/-! ### Main quantitative and computational UC theorems -/

/-- Tight, loss-free `1:1` quantitative advantage equality for `C = ∅`. -/
theorem advantage_uc_ae_eq_realIdealAE {Q R : Type} (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage (Computational.sampled (exec (aeProtocol E) A ∅ Z) draw κ)
        (Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z) draw κ) =
      Game.advantage
        (ProbComp.eval (E.aeRealGame (ucToAEAdversary ctBound A Z draw) κ))
        (ProbComp.eval (E.aeIdealGame (ucToAEAdversary ctBound A Z draw) κ)) := by
  rw [eval_aeRealGame_ucToAEAdversary E ctBound hct A Z draw κ,
    eval_aeIdealGame_ucToAEAdversary E ctBound hct A Z draw κ]

/-- Designated simulator witness in this library's static-corruption, single-session, pull-based,
uniform strict-PPT word-port UC model: `aeProtocol E` computationally UC-emulates
`faeFixedLen.toProtocol` via `compSim (aeSim E) A` whenever `E.RealIdealAE`. -/
theorem witness_aeProtocol {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (hAE : E.RealIdealAE)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : (aeSourceProfile control).Eligible control A) :
    Computational.Witness aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol E) faeFixedLen.toProtocol A (compSim (aeSim E) A) where
  eligible := ⟨compSim_aeSim_isPPT E control A hA.1, trivial⟩
  carry _ _ hZ := ⟨hZ.1, trivial⟩
  close C Z hZ := by
    by_cases hC : C.Nonempty
    · exact Computational.Close.of_eval_eq (eval_exec_aeProtocol_of_nonempty E A hC Z)
    · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      subst hCe
      obtain ⟨ctBound, hctPoly, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
      intro draw hdraw
      have hInd := hAE (ucToAEAdversary ctBound A Z draw)
        (isOraclePPT_ucToAEAdversary control ctBound hctPoly A hA.1 Z hZ.1 hZ.2 draw hdraw)
      simpa only [← advantage_uc_ae_eq_realIdealAE E ctBound hct A Z draw] using hInd

/-- Original computational UC realization theorem in this library's static-corruption,
single-session, pull-based, uniform strict-PPT word-port model (not [Canetti2020] ITM UC): any
`SymmetricCipher.RealIdealAE`-secure cipher (`[KatzLindell2020]`, §5.2.1, Definition 5.4) yields
`Computational.EmulatesOn` for `aeProtocol E` realizing `faeFixedLen` on `aeSourceProfile control`
to `aeTargetProfile Q R`. -/
theorem emulatesOn_aeProtocol {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (hAE : E.RealIdealAE) :
    Computational.EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol E) faeFixedLen.toProtocol :=
  fun A hA => ⟨compSim (aeSim E) A, witness_aeProtocol E control hAE A hA⟩

/-- Instantiation of `emulatesOn_aeProtocol` from `SymmetricCipher.AuthenticatedEncryption`
(`INDCPA ∧ CiphertextIntegrity`, [BonehShoup2023], Definition 9.2, p. 359) in this library's
static-corruption word-port UC model. -/
theorem emulatesOn_aeProtocol_of_authenticatedEncryption {Q R : Type}
    (E : SymmetricCipher) (control : WordPort Q R) (hAE : E.AuthenticatedEncryption) :
    Computational.EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol E) faeFixedLen.toProtocol :=
  emulatesOn_aeProtocol E control hAE.realIdealAE

/-- Instantiation of `emulatesOn_aeProtocol` from `INDCCA ∧ EncForge` ([KatzLindell2020],
Theorem 5.5) in this library's static-corruption word-port UC model. -/
theorem emulatesOn_aeProtocol_of_indcca_encForge {Q R : Type}
    (E : SymmetricCipher) (control : WordPort Q R) (hcca : E.INDCCA) (hef : E.EncForge) :
    Computational.EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol E) faeFixedLen.toProtocol :=
  emulatesOn_aeProtocol E control ((E.realIdealAE_iff_indcca_and_encForge).mpr ⟨hcca, hef⟩)

/-- Instantiation of `emulatesOn_aeProtocol` for generic Encrypt-then-MAC (`encryptThenMAC`,
[BonehShoup2023], Theorem 9.2): `E.INDCPA` and `M.SUFCMA` imply `aeProtocol (encryptThenMAC E M
hctLen)` computationally UC-emulates `faeFixedLen` in this library's word-port UC model. -/
theorem emulatesOn_encryptThenMAC {Q R : Type} (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (control : WordPort Q R)
    (hcpa : E.INDCPA) (hmac : M.SUFCMA) :
    Computational.EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol (encryptThenMAC E M hctLen)) faeFixedLen.toProtocol :=
  emulatesOn_aeProtocol_of_authenticatedEncryption _ control
    (authenticatedEncryption_encryptThenMAC E M hctLen hcpa hmac)

/-- End-to-end non-vacuous PRF instantiation of `emulatesOn_aeProtocol` ([BonehShoup2023],
Theorem 9.2): any uniform `PseudorandomFunction family` yields a concrete protocol
`aeProtocol (prfEncryptThenMAC ...)` computationally UC-emulating `faeFixedLen` in this library's
word-port UC model. -/
theorem emulatesOn_prfEncryptThenMAC {Q R : Type}
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (control : WordPort Q R) :
    Computational.EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol (prfEncryptThenMAC family hprf.polyTime hprf.length_eq))
      faeFixedLen.toProtocol :=
  emulatesOn_aeProtocol_of_authenticatedEncryption _ control
    hprf.authenticatedEncryption_prfEncryptThenMAC

end Cslib.Crypto.Protocols.UC
