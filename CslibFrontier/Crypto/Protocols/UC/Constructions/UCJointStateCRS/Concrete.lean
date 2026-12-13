/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.SimCore
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.HidingSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Simulation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Corrupted-Committer UC Security and Honest-Committer Separation for `UCJointStateCRS`

This module studies `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol F d m` (sharing one
ideal `fcrs 2 (crsSample F d)` instance across `m` commitment sessions of committer `0` and
receiver `1`) against `(fcom.multiSession (Fin m)).toProtocol` (and
`fcom.multiSessionProtocol (Fin m)`) with simulator
`Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSim F d m` in the statistical concrete
`Game.IndistinguishableWithin` model (#4088, #11047, #8377).

## Main contents

1. **Concrete simulator call budget (`jucCRSSimBound`, `jucCRSSim_isBounded`,
   `jucCRSSim_polyBounded`)**: every initialization and activation of `jucCRSSim F d m κ C` makes
   at most `3 * (κ + |encNat (F.order (d κ))|) + 2` calls, independent of session count `m`.
2. **Unconditional corrupted-committer bounds**: exact `0` advantage over arbitrary `{Within}`
   when both parties are corrupted (`jucCRS_corruptBoth_indistinguishableWithin`, `C = {0, 1}`) and
   `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` over arbitrary `{Within}` whenever committer `0` is corrupted
   (`jucCRS_corruptCommitter_indistinguishableWithin`, covering `{0}` and `{0, 1}`), independent of
   `m` and any environment call budget.
3. **Concrete composition for a corrupted committer**: the same unconditional error transfers over
   arbitrary `{Within}` to every adversary through `compSim`
   (`jucCRS_corruptCommitter_compSim_indistinguishableWithin`) and, with factor `1`, to every outer
   multi-hybrid protocol `ρ` through joint-state composition
   (`jucCRS_corruptCommitter_compose_toJoint_indistinguishableWithin`).
4. **Statistical separation for an honest committer**: when committer `0` is honest (`0 ∉ C`), one
   `1`-call environment that reads the shared CRS and decides (without efficiency bounds) whether it
   is a Diffie–Hellman triple separates the real and ideal executions with advantage at least
   `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)` (`jucCRS_honestCommitter_advantage_ge`). Callers combine
   this with `Game.IndistinguishableWithin.not_of_lt` (and `PrimeOrderGroupFamily.prime_order` for
   `(F.order (d κ))⁻¹ ≤ 1 / 2`) to rule out any `ucWithinCalls` bound below
   `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)` or any constant bound `< 1 / 2` across all prime-order
   group families.

## Model boundary

Static corruption (`C : Finset (Fin 2)` shared across all `m` sessions), single committer `0`,
single receiver `1`, pull-based party/network ports, selected-slot authenticated commitment channel,
approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`), and call-bounded
`ucWithinCalls` resource tracking (#11047, #8377). Because `ucWithinCalls` charges oracle calls and
coin flips but not local computation, the honest-committer case is statistically impossible for
`jucCRSSim`; its computational realization from the DDH assumption needs word-level runtime
`IsPPT` / `IsOraclePPT` environments and is left to follow-up work (#8377, #11047).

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

private theorem jucCRSSim_pure_isBounded {m : ℕ} (k : ℕ) {α : Type} (a : α) :
    OracleComp.IsQueryBounded
      (spec := probOracleSpec (netSpec (JucIdealNetQ m) JucIdealNetR)) (pure a) k :=
  (OracleComp.IsCostBounded.pure a 0).mono (Nat.zero_le k)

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
  have hb_le : 1 + (w + 1) ≤ jucCRSSimBound F d κ := by
    dsimp only [jucCRSSimBound, desc, w]
    omega
  dsimp only [jucCRSSim, jucCRSSimWith, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
  · exact jucCRSSim_pure_isBounded _ _
  · cases ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots
        j).recState with
    | waiting =>
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
      · exact ((hq _).bind fun _ => (hq _).bind fun _ =>
          jucCRSSim_pure_isBounded 0 _).mono (by dsimp only [jucCRSSimBound]; omega)
      · cases ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots
            j).simCommit with
        | none =>
          refine ((hq _).bind (m := w + 1) fun res => ?_).mono hb_le
          rcases res with _ | _ | _
          · exact jucCRSSim_pure_isBounded _ _
          · exact jucCRSSim_pure_isBounded _ _
          · refine hsm.bind fun _ => ?_
            split_ifs
            · exact (hq _).bind fun _ => jucCRSSim_pure_isBounded 0 _
            · exact jucCRSSim_pure_isBounded 1 _
        | some sc =>
          dsimp only
          split_ifs
          · exact ((hq _).bind fun _ => jucCRSSim_pure_isBounded 0 _).mono
              (by dsimp only [jucCRSSimBound]; omega)
          · exact jucCRSSim_pure_isBounded _ _
    | committed _ | opened => exact jucCRSSim_pure_isBounded _ _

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
  · exact jucCRSSim_pure_isBounded _ _
  · cases ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots
        j).recState with
    | waiting | opened => exact jucCRSSim_pure_isBounded _ _
    | committed c? =>
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
      · cases c? with
        | none => exact jucCRSSim_pure_isBounded _ _
        | some c =>
          dsimp only
          split_ifs
          · exact ((hq _).bind fun _ => (hq _).bind fun _ =>
              jucCRSSim_pure_isBounded 0 _).mono (by dsimp only [jucCRSSimBound]; omega)
          · exact jucCRSSim_pure_isBounded _ _
      · cases ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots
            j).simCommit with
        | none => exact jucCRSSim_pure_isBounded _ _
        | some sc =>
          refine ((hq _).bind (m := 1) fun res => ?_).mono hb_le
          rcases res with _ | _ | (_ | b)
          · exact jucCRSSim_pure_isBounded _ _
          · exact jucCRSSim_pure_isBounded _ _
          · exact jucCRSSim_pure_isBounded _ _
          · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
              first | exact (hq _).bind fun _ => jucCRSSim_pure_isBounded 0 _
                    | exact jucCRSSim_pure_isBounded 1 _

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
  have hb_le : 1 + w ≤ jucCRSSimBound F d κ := by
    dsimp only [jucCRSSimBound, desc, w]
    omega
  dsimp only [jucCRSSim, jucCRSSimWith, StateT.run]
  rcases hqj with rfl | rfl <;> (by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte])
  · exact jucCRSSim_pure_isBounded _ _
  · cases ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots
        j).simCommit with
    | none =>
      refine ((hq (.inr ⟨j, .query⟩)).bind (m := w) fun res => ?_).mono hb_le
      rcases res with _ | _ | _ <;>
        first
        | exact jucCRSSim_pure_isBounded _ _
        | exact hsm.bind fun _ => jucCRSSim_pure_isBounded 0 _
    | some _ => exact jucCRSSim_pure_isBounded _ _
  · exact jucCRSSim_pure_isBounded _ _
  · refine ((hq (.inr ⟨j, .query⟩)).bind (m := w) fun res => ?_).mono hb_le
    rcases res with _ | _ | (_ | _)
    · exact jucCRSSim_pure_isBounded _ _
    · exact jucCRSSim_pure_isBounded _ _
    · exact jucCRSSim_pure_isBounded _ _
    · cases ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots
          j).simCommit with
      | none => exact hsm.bind fun _ => jucCRSSim_pure_isBounded 0 _
      | some _ => exact jucCRSSim_pure_isBounded _ _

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
    (m : ℕ) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (jucCRSProtocol F d m))
      (ucGame (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted ∧
        Within κ r test)
      (fun _ _ => 0) := by
  intro κ _ test ⟨h0, h1, _⟩
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_jucCRS_corruptBoth F d m h0 h1 test.env κ test.aux, Game.advantage_self]

/-- Unconditional concrete dummy-adversary emulation whenever committer `0` is corrupted (`0 ∈ C`,
covering `C = {0}` and `C = {0, 1}`): error `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` over any resource
predicate `Within`, independent of `m` and any environment call budget. -/
theorem jucCRS_corruptCommitter_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : ℕ) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (jucCRSProtocol F d m))
      (ucGame (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ Within κ r test)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ _ test ⟨h0, _⟩
  by_cases h1 : (1 : Fin 2) ∈ test.corrupted
  · dsimp only [ucDummyGame, ucGame]
    rw [eval_exec_jucCRS_corruptBoth F d m h0 h1 test.env κ test.aux, Game.advantage_self]
    positivity
  · exact advantage_jucCRS_corruptCommitter_le F d m h0 h1 test.env κ test.aux

/-- Pointwise dummy-adversary bound for every corruption set containing committer `0`, for every
environment (with or without a call budget). -/
private theorem advantage_jucCRS_committerCorrupt_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (κ : ℕ) (z : List Bool) :
    advantage (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol
        (dummyAdversary 2 _ _) (jucCRSSim F d m) C Z κ z ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ :=
  jucCRS_corruptCommitter_indistinguishableWithin F d m (Within := fun _ _ _ => True) κ ()
    ⟨C, Z, z⟩ ⟨h0, trivial⟩

/-! ### Concrete composition for a corrupted committer -/

/-- Black-box `compSim` transfer for a corrupted committer (`0 ∈ C`, i.e., `C = {0}` or
`C = {0, 1}`): for every adversary `A`, simulator `compSim (jucCRSSim F d m) A` keeps the
unconditional error `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` over any resource predicate `Within`, with no
call budget required of `A`. -/
theorem jucCRS_corruptCommitter_compSim_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      AdvQ AdvR → Prop} :
    Game.IndistinguishableWithin
      (ucGame (jucCRSProtocol F d m) A)
      (ucGame (fcom.multiSession (Fin m)).toProtocol (compSim (jucCRSSim F d m) A))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ Within κ r test)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ _ test ⟨h0, _⟩
  exact (le_of_eq (advantage_compSim (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol
    (jucCRSSim F d m) A test.corrupted test.env κ test.aux)).trans
    (advantage_jucCRS_committerCorrupt_le F d m h0 _ κ test.aux)

/-- Factor-`1` concrete joint-state composition for a corrupted committer (`0 ∈ C`): for every
outer multi-hybrid protocol `ρ` over `m` commitment sessions, replacing `fcom` by the shared-CRS
`jucCRSProtocol F d m` keeps the unconditional error `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` over any
resource predicate `Within` under simulator `jointDemux (hybridSim (jucCRSSim F d m))`, with no
call budget required of `ρ`. -/
theorem jucCRS_corruptCommitter_compose_toJoint_indistinguishableWithin
    (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ) {In Out NetQ NetR : Type}
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR CommitmentInput CommitmentOutput)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 (SubSessionInput (Fin m) CommitmentInput)
        (JucCRSFullNetQ m)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ.toJoint (jucCRSProtocol F d m)))
      (ucGame (UC.composeMulti ρ fcom.toProtocol) (jointDemux (hybridSim (jucCRSSim F d m))))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ Within κ r test)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ _ test ⟨h0, _⟩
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
    sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) (jucSimInitHonest F desc m x s) =
      jucSimInitHonest F desc m x s := by
  have hslots : (fun _ : Fin m => sanitizeJucCRSSimSlot (F.elemLenBound desc) (F.order desc) {}) =
      fun _ => ({} : JucCRSSimSlot) := funext fun _ => rfl
  simp only [sanitizeJucCRSSimState, jucSimInitHonest, crsOfExponents,
    Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt s.val_lt,
    clampWord_of_le (F.length_encode_le_elemLenBound desc _),
    clampWord_of_le (by simp : ([] : List Bool).length ≤ F.elemLenBound desc), hslots]

/-- With an honest committer, `jucCRSSim` publishes a Diffie–Hellman CRS, so the test environment
outputs `true` with probability `1` in the ideal execution. -/
private theorem eval_exec_jucCRS_ideal_ddhTestEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool) :
    ucGame (fcom.multiSessionProtocol (Fin m)) (jucCRSSim F d m)
      ⟨C, jucCRSDDHTestEnv F d m, z⟩ κ = PMF.pure true := by
  let fSt0 : MultiSessionState 2 (Fin m) CommitmentState :=
    { secParam := κ, corrupted := C, sessions := fun _ => none }
  let step : ∀ q, JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState →
      PMF (JucCRSExecSpec m q × JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState) :=
    fun q st => Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
      (jucCRSSim F d m) κ C).handle q).run st)
  dsimp only [ucGame]
  rw [exec_multiSessionProtocol_eq]
  dsimp only [exec]
  rw [SSP.eval_run_eq_runWith]
  uc_norm [execIdeal_juc_init_honest F d m κ h0]
  drop_uniform with x
  drop_uniform with s
  change (ProbOracleComp.runWith step (jucCRSDDHTestEnv F d m κ z)
      (jucSimInitHonest F (d κ) m x s, fSt0)).map Prod.fst = PMF.pure true
  dsimp only [jucCRSDDHTestEnv, queryAdv]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  have hstep : step (.inr (.inr (.inr (.inr ())))) (jucSimInitHonest F (d κ) m x s, fSt0) =
      PMF.pure (.inr (.inr (.inr (crsOfExponents F (d κ) x s (x * s)))),
        (jucSimInitHonest F (d κ) m x s, fSt0)) := by
    dsimp only [step, fSt0]
    refine (closeEval_execIdeal_eq_jucIdealSimStepWithPMFs F d m κ h0 _ _).trans ?_
    simp only [jucIdealSimStepWithPMFs, sanitize_jucSimInitHonest]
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
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (JucCRSState.empty m) (ProbComp.eval_pure _)]
  uc_norm [jucCRSDDHTestEnv, queryAdv, runWith_norm, jucFixedCRSMachine, jucFixedCRSMachineWith,
    fixedCRSMachineWith, StateT.run, clampCRS_crsOfExponents F (d κ)]
  exact congrArg PMF.pure (decide_eq_false fun h => ht ((isDDH_crsOfExponents_iff _ _ _).mp h))

/-- **Honest-committer separation:** for every prime-order group family, session count `m`, and
corruption set `C` with honest committer `0 ∉ C` (`C = ∅` or `C = {1}`), one `1`-call
environment `Z` separates `jucCRSProtocol F d m` from `fcom.multiSessionProtocol (Fin m)` with
simulator `jucCRSSim F d m` with advantage at least `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)` at
every security parameter `κ`. Callers apply `Game.IndistinguishableWithin.not_of_lt` (with
`PrimeOrderGroupFamily.prime_order` for constant thresholds `< 1 / 2`). -/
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

end Cslib.Crypto.Protocols.UC.JointStateCRS
