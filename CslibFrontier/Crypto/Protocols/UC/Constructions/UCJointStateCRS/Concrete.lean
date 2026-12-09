/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.SimCore
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.HidingSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Simulation
import CslibFrontier.Crypto.Protocols.UC.JointState
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Corrupted-Committer UC Security and Honest-Committer Separation for `UCJointStateCRS`

This module studies `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol F d m` (sharing one
ideal `fcrs 2 (crsSample F d)` instance across `m` commitment sessions of committer `0` and
receiver `1`) against `(fcom.multiSession (Fin m)).toProtocol` (and
`fcom.multiSessionProtocol (Fin m)`) with simulator
`Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSim F d m`, in the statistical concrete
`Game.IndistinguishableWithin` model under `ucWithinCalls` (#4088, #11047, #8377).

## Main contents

1. **Concrete simulator call budget (`jucCRSSimBound`, `jucCRSSim_isBounded`,
   `jucCRSSim_polyBounded`)**: every initialization and activation of `jucCRSSim F d m κ C` makes
   at most `3 * (κ + |encNat (F.order (d κ))|) + 2` calls, independent of session count `m`.
2. **Unconditional corrupted-committer bounds**: exact `0` advantage when both parties are
   corrupted (`jucCRS_corruptBoth_indistinguishableWithin`) and
   `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` when only committer `0` is corrupted
   (`jucCRS_corruptCommitter_indistinguishableWithin`), independent of `m` and the environment's
   call budget.
3. **Concrete composition for a corrupted committer**: the same unconditional error transfers to
   every adversary through `compSim` (`jucCRS_corruptCommitter_compSim_indistinguishableWithin`)
   and, with factor `1`, to every outer multi-hybrid protocol `ρ` through joint-state composition
   (`jucCRS_corruptCommitter_compose_toJoint_indistinguishableWithin`).
4. **Statistical separation for an honest committer**: when committer `0` is honest, a `1`-call
   environment that reads the shared CRS and decides (without efficiency bounds) whether it is a
   Diffie–Hellman triple separates the real and ideal executions with advantage at least
   `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)` (`jucCRS_honestCommitter_advantage_ge`), so `jucCRSSim`
   satisfies no `ucWithinCalls` bound with constant error below `1 / 2` for any prime-order group
   family (`jucCRS_not_indistinguishableWithin`, `jucCRS_not_indistinguishableWithin_const`).

## Model boundary

Static corruption (`C : Finset (Fin 2)` shared across all `m` sessions), single committer `0`,
single receiver `1`, pull-based party/network ports, selected-slot authenticated commitment channel,
approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`), and call-bounded
`ucWithinCalls` resource tracking (#11047, #8377). Because `ucWithinCalls` charges oracle calls and
coin flips but not local computation, the honest-committer case is statistically impossible for
`jucCRSSim`; its computational realization from the DDH assumption needs word-level runtime
`IsPPT` / `IsOraclePPT` environments and is left to follow-up work (#5293, #8377, #11047).

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  and $\mathcal{F}_{\mathrm{com}}$.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC CRSCommitmentInternal JointStateCRSInternal
open scoped ENNReal NNReal

/-! ### Simulator call budgets -/

/-- Per-activation call-budget bound of `jucCRSSim F d m` at security parameter `κ`, independent
of session count `m` (up to `3` `sampleExp` draws at `init`, or `1` `sampleExp` draw plus `2`
network queries per `handle` activation). -/
@[expose] def jucCRSSimBound (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) : ℕ :=
  3 * (κ + (Turing.MultiTapeTM.encNat (F.order (d κ))).length) + 2

private theorem jucCRSSim_queryNet_isBounded {m : ℕ} (q : JucIdealNetQ m) :
    OracleComp.IsQueryBounded (queryNet (NetR := JucIdealNetR) q) 1 := by
  dsimp only [queryNet, ProbOracleComp.query]
  exact OracleComp.IsCostBounded.query _

private theorem jucCRSSim_sample_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := netSpec (JucIdealNetQ m) JucIdealNetR)
        (F.sampleExp κ (d κ)))
      (κ + (Turing.MultiTapeTM.encNat (F.order (d κ))).length) :=
  Machine.isQueryBounded_sample (F.sampleExp_isQueryBounded κ (d κ))

private theorem jucCRSSim_deliverCommit_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (j : Fin m) (stRaw : JucCRSSimState m)
    (c : CRSCommitMsg) :
    OracleComp.IsQueryBounded
      (((jucCRSSim F d m κ C).handle (.inr (.inl ⟨j, .deliverCommit c⟩))).run stRaw)
      (jucCRSSimBound F d κ) := by
  let desc := d κ
  let w := κ + (Turing.MultiTapeTM.encNat (F.order desc)).length
  have hq := fun q : JucIdealNetQ m => jucCRSSim_queryNet_isBounded q
  have hsm := jucCRSSim_sample_isBounded F d m κ
  have hb_le : w + 2 ≤ jucCRSSimBound F d κ := by
    dsimp only [jucCRSSimBound, desc, w]
    omega
  dsimp only [jucCRSSim, jucCRSSimWith, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
  · exact OracleComp.IsCostBounded.pure _ _
  · cases ((sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc) stRaw).slots
        j).recState with
    | waiting =>
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
      · exact ((hq _).bind fun _ => (hq _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      · cases ((sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc) stRaw).slots
            j).simCommit with
        | none =>
          refine ((hq _).bind (m := w + 1) fun res => ?_).mono (by omega)
          rcases res with _ | _ | _
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le (w + 1))
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le (w + 1))
          · refine hsm.bind fun _ => ?_
            split_ifs
            · exact (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
            · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
        | some sc =>
          dsimp only
          split_ifs
          · exact ((hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact OracleComp.IsCostBounded.pure _ _
    | committed _ | opened => exact OracleComp.IsCostBounded.pure _ _

private theorem jucCRSSim_deliverOpen_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (j : Fin m) (stRaw : JucCRSSimState m) (o : CRSOpenMsg) :
    OracleComp.IsQueryBounded
      (((jucCRSSim F d m κ C).handle (.inr (.inl ⟨j, .deliverOpen o⟩))).run stRaw)
      (jucCRSSimBound F d κ) := by
  let desc := d κ
  have hq := fun q : JucIdealNetQ m => jucCRSSim_queryNet_isBounded q
  have hb_le : 2 ≤ jucCRSSimBound F d κ := by
    dsimp only [jucCRSSimBound]
    omega
  dsimp only [jucCRSSim, jucCRSSimWith, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
  · exact OracleComp.IsCostBounded.pure _ _
  · cases ((sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc) stRaw).slots
        j).recState with
    | waiting | opened => exact OracleComp.IsCostBounded.pure _ _
    | committed c? =>
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
      · cases c? with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some c =>
          dsimp only
          split_ifs
          · exact ((hq _).bind fun _ => (hq _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono hb_le
          · exact OracleComp.IsCostBounded.pure _ _
      · cases ((sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc) stRaw).slots
            j).simCommit with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some sc =>
          refine ((hq _).bind (m := 1) fun res => ?_).mono hb_le
          rcases res with _ | _ | (_ | b)
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
          · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
              first
              | exact (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
              | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

private theorem jucCRSSim_read_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (j : Fin m) (stRaw : JucCRSSimState m)
    {qj : CRSCommitNetQ} (hqj : qj = .readCommit ∨ qj = .readOpen) :
    OracleComp.IsQueryBounded
      (((jucCRSSim F d m κ C).handle (.inr (.inl ⟨j, qj⟩))).run stRaw)
      (jucCRSSimBound F d κ) := by
  let desc := d κ
  let w := κ + (Turing.MultiTapeTM.encNat (F.order desc)).length
  have hq := fun q : JucIdealNetQ m => jucCRSSim_queryNet_isBounded q
  have hsm := jucCRSSim_sample_isBounded F d m κ
  have hb_le : w + 1 ≤ jucCRSSimBound F d κ := by
    dsimp only [jucCRSSimBound, desc, w]
    omega
  dsimp only [jucCRSSim, jucCRSSimWith, StateT.run]
  rcases hqj with rfl | rfl <;> (by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte])
  · exact OracleComp.IsCostBounded.pure _ _
  · cases ((sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc) stRaw).slots
        j).simCommit with
    | none =>
      refine ((hq (.inr ⟨j, .query⟩)).bind (m := w) fun res => ?_).mono (by omega)
      rcases res with _ | _ | _
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le w)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le w)
      · exact hsm.bind fun _ => OracleComp.IsCostBounded.pure _ 0
    | some _ => exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · refine ((hq (.inr ⟨j, .query⟩)).bind (m := w) fun res => ?_).mono (by omega)
    rcases res with _ | _ | (_ | _)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le w)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le w)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le w)
    · cases ((sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc) stRaw).slots
          j).simCommit with
      | none => exact hsm.bind fun _ => OracleComp.IsCostBounded.pure _ 0
      | some _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le w)

/-- Every initialization and activation of `jucCRSSim F d m κ C` makes at most
`jucCRSSimBound F d κ` oracle calls and coin flips, independent of session count `m`. -/
theorem jucCRSSim_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    (C : Finset (Fin 2)) :
    (jucCRSSim F d m κ C).IsBounded (jucCRSSimBound F d κ) := by
  let desc := d κ
  let w := κ + (Turing.MultiTapeTM.encNat (F.order desc)).length
  have hS : (F.sampleExp κ desc).IsQueryBounded w := F.sampleExp_isQueryBounded κ desc
  refine ⟨?_, fun q stRaw => ?_⟩
  · dsimp only [jucCRSSim, jucCRSSimWith]
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · exact (hS.bind fun _ => hS.bind fun _ => hS.bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by dsimp only [jucCRSSimBound, desc, w]; omega)
    · exact (hS.bind fun _ => hS.bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by dsimp only [jucCRSSimBound, desc, w]; omega)
  · rcases q with ⟨i, req⟩ | ⟨j, qj⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · cases qj with
      | readCommit => exact jucCRSSim_read_isBounded F d m κ C j stRaw (.inl rfl)
      | readOpen => exact jucCRSSim_read_isBounded F d m κ C j stRaw (.inr rfl)
      | deliverCommit c => exact jucCRSSim_deliverCommit_isBounded F d m κ C j stRaw c
      | deliverOpen o => exact jucCRSSim_deliverOpen_isBounded F d m κ C j stRaw o
    · dsimp only [jucCRSSim, jucCRSSimWith, StateT.run]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _

/-- Polynomial call-budget corollary for `jucCRSSim F d m` whenever the bit length of
`F.order (d κ)` is polynomially bounded by `pOrd`. -/
theorem jucCRSSim_polyBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    (pOrd : Polynomial ℕ)
    (hOrd : ∀ κ, (Turing.MultiTapeTM.encNat (F.order (d κ))).length ≤ pOrd.eval κ) :
    (jucCRSSim F d m).PolyBounded (3 * (Polynomial.X + pOrd) + 2) := by
  intro κ C
  refine (jucCRSSim_isBounded F d m κ C).mono ?_
  have hk := hOrd κ
  simp only [jucCRSSimBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  omega

/-! ### Unconditional concrete bounds for a corrupted committer -/

/-- Exact `0`-advantage concrete dummy-adversary emulation when both committer and receiver are
corrupted (`0 ∈ C ∧ 1 ∈ C`, i.e., `C = {0, 1}`). -/
theorem jucCRS_corruptBoth_indistinguishableWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (jucCRSProtocol F d m))
      (ucGame (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m))
      (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted ∧
        ucWithinCalls κ qZ test)
      (fun _ _ => 0) := by
  intro κ qZ test ⟨h0, h1, _⟩
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_jucCRS_corruptBoth F d m h0 h1 test.env κ test.aux, Game.advantage_self]

/-- Unconditional concrete dummy-adversary emulation when only committer `0` is corrupted
(`0 ∈ C ∧ 1 ∉ C`, i.e., `C = {0}`): error `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`, independent of `m`
and environment call budget `qZ`. -/
theorem jucCRS_corruptCommitter_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (jucCRSProtocol F d m))
      (ucGame (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m))
      (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∉ test.corrupted ∧
        ucWithinCalls κ qZ test)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ qZ test ⟨h0, h1, _⟩
  exact advantage_jucCRS_corruptCommitter_le F d m h0 h1 test.env κ test.aux

/-- Pointwise dummy-adversary bound for every corruption set containing committer `0`, for every
environment (with or without a call budget). -/
private theorem advantage_jucCRS_committerCorrupt_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (κ : ℕ) (z : List Bool) :
    advantage (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol
        (dummyAdversary 2 _ _) (jucCRSSim F d m) C Z κ z ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [advantage, eval_exec_jucCRS_corruptBoth F d m h0 h1 Z κ z, Game.advantage_self]
    positivity
  · exact advantage_jucCRS_corruptCommitter_le F d m h0 h1 Z κ z

/-! ### Concrete composition for a corrupted committer -/

/-- Black-box `compSim` transfer for a corrupted committer (`0 ∈ C`, i.e., `C = {0}` or
`C = {0, 1}`): for every adversary `A`, simulator `compSim (jucCRSSim F d m) A` keeps the
unconditional error `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`, with no call budget required of `A`. -/
theorem jucCRS_corruptCommitter_compSim_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR) :
    Game.IndistinguishableWithin
      (ucGame (jucCRSProtocol F d m) A)
      (ucGame (fcom.multiSession (Fin m)).toProtocol (compSim (jucCRSSim F d m) A))
      (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ ucWithinCalls κ qZ test)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ qZ test ⟨h0, _⟩
  exact (le_of_eq (advantage_compSim (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol
    (jucCRSSim F d m) A test.corrupted test.env κ test.aux)).trans
    (advantage_jucCRS_committerCorrupt_le F d m h0 _ κ test.aux)

/-- Factor-`1` concrete joint-state composition for a corrupted committer (`0 ∈ C`): for every
outer multi-hybrid protocol `ρ` over `m` commitment sessions, replacing `fcom` by the shared-CRS
`jucCRSProtocol F d m` keeps the unconditional error `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` under
simulator `jointDemux (hybridSim (jucCRSSim F d m))`, with no call budget required of `ρ`. -/
theorem jucCRS_corruptCommitter_compose_toJoint_indistinguishableWithin
    (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ) {In Out NetQ NetR : Type}
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR CommitmentInput CommitmentOutput) :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ.toJoint (jucCRSProtocol F d m)))
      (ucGame (UC.composeMulti ρ fcom.toProtocol) (jointDemux (hybridSim (jucCRSSim F d m))))
      (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ ucWithinCalls κ qZ test)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ qZ test ⟨h0, _⟩
  dsimp only [ucDummyGame, ucGame]
  rw [← exec_compose_toJoint_multiSessionProtocol ρ fcom (hybridSim (jucCRSSim F d m))]
  refine (le_of_eq (advantage_compose ρ.toJoint (jucCRSProtocol F d m)
    (fcom.multiSessionProtocol (Fin m)) (jucCRSSim F d m) test.corrupted test.env κ
    test.aux)).trans ?_
  rw [advantage, exec_multiSessionProtocol_eq]
  exact advantage_jucCRS_committerCorrupt_le F d m h0 _ κ test.aux

/-! ### Statistical separation for an honest committer -/

open Classical in
/-- `1`-call environment that reads the shared CRS from the adversary port and outputs whether it
is a Diffie–Hellman triple `(x • g, s • g, (x * s) • g)`, decided classically. -/
private noncomputable def jucCRSDDHTestEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ) :
    Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR := fun κ _ => do
  let rCRS ← queryAdv (.inr (.inr (.inr ())))
  match rCRS with
  | .inr (.inr (.inr crs)) =>
    return decide (∃ x s : ZMod (F.order (d κ)), crs = crsOfExponents F (d κ) x s (x * s))
  | _ => return false

private theorem jucCRSDDHTestEnv_withinCalls (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    ucWithinCalls κ 1 ⟨C, jucCRSDDHTestEnv F d m, z⟩ := by
  dsimp only [ucWithinCalls, jucCRSDDHTestEnv, queryAdv, ProbOracleComp.query]
  have hq : OracleComp.IsQueryBounded
      (OracleComp.query (spec := probOracleSpec (JucCRSExecSpec m))
        (Sum.inr (.inr (.inr (.inr (.inr ())))))) 1 :=
    OracleComp.IsCostBounded.query _
  have hb : OracleComp.IsQueryBounded (jucCRSDDHTestEnv F d m κ z) (1 + 0) :=
    hq.bind fun r => by
      rcases r with _ | _ | _ | _ <;> exact OracleComp.IsCostBounded.pure _ 0
  exact hb.mono le_rfl

private theorem isDDH_crsOfExponents_iff {F : PrimeOrderGroupFamily} {desc : F.Desc}
    (x s t : ZMod (F.order desc)) :
    (∃ x' s' : ZMod (F.order desc),
        crsOfExponents F desc x s t = crsOfExponents F desc x' s' (x' * s')) ↔ t = x * s := by
  refine ⟨fun ⟨x', s', h⟩ => ?_, fun ht => ⟨x, s, ht ▸ rfl⟩⟩
  have hx := F.smul_generator_injective desc (F.encode_injective desc (congrArg CRSTriple.h h))
  have hs := F.smul_generator_injective desc (F.encode_injective desc (congrArg CRSTriple.u h))
  have ht := F.smul_generator_injective desc (F.encode_injective desc (congrArg CRSTriple.v h))
  rw [ht, hx, hs]

private theorem sanitize_jucSimInitHonest (F : PrimeOrderGroupFamily) (desc : F.Desc) (m : ℕ)
    (x s : ZMod (F.order desc)) :
    sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc) (jucSimInitHonest F desc m x s) =
      jucSimInitHonest F desc m x s := by
  have hslots : (fun _ : Fin m => sanitizeJucCRSSimSlot (elemLenBound F desc) (F.order desc) {}) =
      fun _ => ({} : JucCRSSimSlot) := funext fun _ => rfl
  simp only [sanitizeJucCRSSimState, jucSimInitHonest, crsOfExponents,
    Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt s.val_lt,
    clampWord_of_le (length_encode_le_elemLenBound F desc _),
    clampWord_of_le (by simp : ([] : List Bool).length ≤ elemLenBound F desc), hslots]

/-- With an honest committer, `jucCRSSim` publishes a Diffie–Hellman CRS, so the test environment
outputs `true` with probability `1` in the ideal execution. -/
private theorem eval_exec_jucCRS_ideal_ddhTestEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool) :
    ucGame (fcom.multiSessionProtocol (Fin m)) (jucCRSSim F d m)
      ⟨C, jucCRSDDHTestEnv F d m, z⟩ κ = PMF.pure true := by
  dsimp only [ucGame]
  rw [exec_multiSessionProtocol_eq]
  dsimp only [exec]
  let M := execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C
  let fSt0 : MultiSessionState 2 (Fin m) CommitmentState :=
    { secParam := κ, corrupted := C, sessions := fun _ => none }
  let step : ∀ q, JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState →
      PMF (JucCRSExecSpec m q ×
        (JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState)) :=
    fun q st => Machine.closeEval ((M.handle q).run st)
  rw [SSP.eval_run_eq_runWith, execIdeal_juc_init_honest F d m κ h0]
  erw [PMF.bind_bind]
  drop_uniform with x
  erw [PMF.bind_bind]
  drop_uniform with s
  erw [PMF.pure_bind]
  let x' : ZMod (F.order (d κ)) := x
  let s' : ZMod (F.order (d κ)) := s
  change (ProbOracleComp.runWith step (jucCRSDDHTestEnv F d m κ z)
      (jucSimInitHonest F (d κ) m x' s', fSt0)).map Prod.fst = PMF.pure true
  dsimp only [jucCRSDDHTestEnv, queryAdv]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  have hstep : step (.inr (.inr (.inr (.inr ())))) (jucSimInitHonest F (d κ) m x' s', fSt0) =
      PMF.pure (.inr (.inr (.inr (crsOfExponents F (d κ) x' s' (x' * s')))),
        (jucSimInitHonest F (d κ) m x' s', fSt0)) := by
    dsimp only [step, M, fSt0]
    erw [closeEval_execIdeal_eq_jucIdealSimStepWithPMFs F d m κ h0]
    simp only [jucIdealSimStepWithPMFs]
    let stSan := sanitizeJucCRSSimState (elemLenBound F (d κ)) (F.order (d κ))
      (jucSimInitHonest F (d κ) m x' s')
    change PMF.pure (Sum.inr (Sum.inr (Sum.inr
        ({ h := stSan.wh, u := stSan.wu, v := stSan.wv } : CRSTriple))), stSan, fSt0) = _
    have hSan : stSan = jucSimInitHonest F (d κ) m x' s' := sanitize_jucSimInitHonest F (d κ) m _ _
    rw [hSan]
    rfl
  rw [hstep, PMF.map_bind, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  exact congrArg PMF.pure (decide_eq_true ((isDDH_crsOfExponents_iff _ _ _).mpr rfl))

/-- In the real execution, the shared CRS `(x • g, s • g, t • g)` uses three independent
approximate exponent draws, so the test environment outputs `true` with probability at most
`(F.order (d κ))⁻¹ + 1 / 2 ^ κ`. -/
private theorem advantage_jucCRS_real_ddhTestEnv_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    Game.advantage (ucDummyGame (jucCRSProtocol F d m) ⟨C, jucCRSDDHTestEnv F d m, z⟩ κ)
      (PMF.pure false) ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  dsimp only [ucDummyGame, ucGame]
  have hconst : (PMF.pure false : Game) = (F.sampleExp κ (d κ)).eval.bind fun _ =>
      (F.sampleExp κ (d κ)).eval.bind fun _ => (F.sampleExp κ (d κ)).eval.bind fun _ =>
        PMF.pure false := by
    simp only [PMF.bind_const]
  rw [exec_dummyAdversary, eval_exec_jucCRSProtocol_eq_bind_exponents, hconst]
  peel_binds x s
  refine F.advantage_bind_sampleExp_of_eq_of_ne κ (d κ) ((x : ZMod (F.order (d κ))) * s)
    (fun t => ((jucFixedCRSMachine F (d κ) m (crsOfExponents F (d κ) x s t) κ C).run
      (jucCRSDDHTestEnv F d m κ z)).eval) (fun _ => PMF.pure false) fun t ht => ?_
  let crs₀ := crsOfExponents F (d κ) x s t
  let step : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
    fun q st =>
      Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ C).handle q).run st)
  have hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀ :=
    clampCRS_crsOfExponents F (d κ) _ _ _
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (JucCRSState.empty m) (ProbComp.eval_pure _)]
  change (ProbOracleComp.runWith step (jucCRSDDHTestEnv F d m κ z) (JucCRSState.empty m)).map
    Prod.fst = _
  dsimp only [jucCRSDDHTestEnv, queryAdv]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  have hstep : step (.inr (.inr (.inr (.inr ())))) (JucCRSState.empty m) =
      PMF.pure (.inr (.inr (.inr crs₀)), JucCRSState.empty m) := by
    simp only [step, jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
      hclamp, Machine.closeEval_pure]
  rw [hstep, PMF.map_bind, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  exact congrArg PMF.pure (decide_eq_false fun h => ht ((isDDH_crsOfExponents_iff _ _ _).mp h))

/-- **Honest-committer separation:** for every prime-order group family, session count `m`, and
corruption set `C` with honest committer `0 ∉ C` (`C = ∅` or `C = {1}`), one `1`-call
environment `Z` separates `jucCRSProtocol F d m` from `fcom.multiSessionProtocol (Fin m)` with
simulator `jucCRSSim F d m` with advantage at least `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)` at
every security parameter `κ`. -/
theorem jucCRS_honestCommitter_advantage_ge (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) :
    ∃ Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        (JucCRSRoutedQ m) JucCRSRoutedR,
      ∀ κ z, ucWithinCalls κ 1 ⟨C, Z, z⟩ ∧
        1 ≤ Game.advantage (ucDummyGame (jucCRSProtocol F d m) ⟨C, Z, z⟩ κ)
            (ucGame (fcom.multiSessionProtocol (Fin m)) (jucCRSSim F d m) ⟨C, Z, z⟩ κ) +
          ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  refine ⟨jucCRSDDHTestEnv F d m, fun κ z => ⟨jucCRSDDHTestEnv_withinCalls F d m κ C z, ?_⟩⟩
  have hs := advantage_jucCRS_real_ddhTestEnv_le F d m κ C z
  rw [Game.advantage_pure_false] at hs
  have hone := Game.succProbability_add_failProbability
    (ucDummyGame (jucCRSProtocol F d m) ⟨C, jucCRSDDHTestEnv F d m, z⟩ κ)
  rw [eval_exec_jucCRS_ideal_ddhTestEnv F d m κ h0 z, Game.advantage_pure_true]
  exact (hone.symm.trans (add_comm _ _)).trans_le ((add_le_add_iff_left _).mpr hs)

/-- `jucCRSSim F d m` satisfies no `ucWithinCalls` bound whose error at some `(κ, 1)` stays below
`1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)`. -/
theorem jucCRS_not_indistinguishableWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hε : ε κ 1 + ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) < 1) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (jucCRSProtocol F d m))
        (ucGame (fcom.multiSessionProtocol (Fin m)) (jucCRSSim F d m))
        ucWithinCalls ε := by
  obtain ⟨Z, hZ⟩ := jucCRS_honestCommitter_advantage_ge F d m (C := ∅) (by decide)
  obtain ⟨hw, hge⟩ := hZ κ []
  exact Game.IndistinguishableWithin.not_of_lt κ 1 ⟨∅, Z, []⟩ hw
    (lt_of_add_lt_add_right (hε.trans_le hge))

/-- For every prime-order group family, `jucCRSSim F d m` satisfies no `ucWithinCalls` bound with
constant error `c < 1 / 2`. -/
theorem jucCRS_not_indistinguishableWithin_const (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) {c : ℝ≥0} (hc : c < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (jucCRSProtocol F d m))
        (ucGame (fcom.multiSessionProtocol (Fin m)) (jucCRSSim F d m))
        ucWithinCalls (fun _ _ => c) := by
  obtain ⟨κ, hκ⟩ := exists_pow_lt_of_lt_one (tsub_pos_of_lt hc) (by norm_num : (1 / 2 : ℝ≥0) < 1)
  refine jucCRS_not_indistinguishableWithin F d m κ ?_
  have hord : (F.order (d κ) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast (F.prime_order (d κ)).two_le)
  calc c + ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ)
      < c + (1 / 2 + (1 / 2 - c)) := by
        rw [← one_div_pow]
        exact (add_lt_add_iff_left c).mpr (add_lt_add_of_le_of_lt hord hκ)
    _ = 1 := by
        rw [add_left_comm, add_tsub_cancel_of_le hc.le]
        norm_num

end Cslib.Crypto.Protocols.UC.JointStateCRS
