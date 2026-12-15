/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCallProfile
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Converse
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerComparison
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.SimulatorCert
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete UC security, non-necessity of untagged `EUFCMA`, and separations for
`jucSigPlainProtocol`

Concrete corrupted-signer security, child EUF-CMA call-budgeted and reply-cut reductions,
non-necessity of untagged `EUFCMA` against honest verifiers, and parameterizable `< 1` and `= 1`
UC separations for the plain-model composed joint-state signature protocol
`jucSigPlainProtocol m S = UC.compose (jucSigHybrid m) (sigProtocol S)`
against `fsig.multiSession (Fin m)`.

The session-tagged EUF-CMA converse (`tagForger`, `jucPlainForgerEnv`,
`eufCmaOnTagged_of_jucSigPlain_emulatesOn`) lives in
`CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Converse`
(re-exported publicly here).

## Main results

### 1. Unconditional `0`-error corrupted-signer security (`(0 : Fin 2) ∈ C`)
* `Cslib.Crypto.Protocols.UC.eval_exec_jucSigPlain_of_mem`,
  `Cslib.Crypto.Protocols.UC.eval_exec_jucSigPlain_dummy_of_mem`: exact PMF equality between
  `jucSigPlainProtocol m S` and `fsig.multiSession (Fin m)` with `jucSigPlainDummySim m S` whenever
  signer `0` is statically corrupted, with no efficiency, `ReplyCap`, or `S.EUFCMA` hypotheses.
* `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_indistinguishableWithin`: `0`-error
  `Game.IndistinguishableWithin` over arbitrary `{Resource}` admission predicates `Within`.
* `Cslib.Crypto.Protocols.UC.jucSigPlainCorruptSource`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_concreteWitness_ppt`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_concreteEmulates_ppt`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_concreteEmulates_runtime`: unconditional `0`-error
  `PPTEnvBudget` and `RuntimeBudget` realizations on `jucSigPlainCorruptSource m control`.

### 2. Honest-signer concrete child reduction and query/cut-forger bounds (`0 ∉ C`)
* `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_eq_sigProtocol`: exact identity relating the
  composed advantage of `jucSigPlainProtocol m S` against `jucSigPlainDummySim m S` to the single-
  session signature protocol `sigProtocol S` tested by `Computational.innerTester (jucSigHybrid m)`.
* `Cslib.Crypto.Protocols.UC.jucSigHybrid_isBounded`: `jucSigHybrid m` makes at most `3` child UC
  queries per activation.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_ucForger_innerTester`,
  `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_withinCalls_le`: concrete EUF-CMA advantage and
  signing-query-count bounds `ucAbsorbBound (ucAbsorbBound qZ qA) 3` without asymptotic quantifiers.
* `Cslib.Crypto.Protocols.UC.isOraclePPT_jucPlainCutForger`,
  `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_le_sigCutForger`: strict-PPT `sigCutForger`
  advantage bound on `jucSigPlainSource m S control`.

### 3. Non-necessity of untagged `EUFCMA`
* `Cslib.Crypto.Protocols.UC.untaggedBypassSig`,
  `Cslib.Crypto.Protocols.UC.not_eufCma_untaggedBypassSig`,
  `Cslib.Crypto.Protocols.UC.eval_exec_jucSigPlain_untaggedBypassSig_eq`,
  `Cslib.Crypto.Protocols.UC.jucSigPlainHonestVerifierSource`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_honestVerifier_emulatesOn_untaggedBypassSig`:
  `untaggedBypassSig m S` breaks unrestricted `EUFCMA` with probability `1` via `fixedPairForger`
  yet preserves all honest-verifier (`1 ∉ C`) UC executions identically and still realizes
  `fsig.multiSession (Fin m)` whenever `S.EUFCMA` holds.

### 4. Parameterizable `< 1` and `= 1` UC separations (`dyadicBrokenSig`)
* `Cslib.Crypto.Protocols.UC.dyadicBrokenSig`,
  `Cslib.Crypto.Protocols.UC.succProbability_eufCmaGame_dyadicBrokenSig`,
  `Cslib.Crypto.Protocols.UC.succProbability_eufCmaGame_tagForger_dyadicBrokenSig`:
  explicit `WordSignatureScheme` family whose `0`-query EUF-CMA success probability is exact
  dyadic `(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)` (`< 1` for `0 < num < 2 ^ b`, `= 1` at
  `num = 2 ^ b`).
* `Cslib.Crypto.Protocols.UC.not_jucSigPlain_indistinguishableWithin_dyadic`,
  `Cslib.Crypto.Protocols.UC.not_jucSigPlain_concreteWitness_ppt_dyadic`,
  `Cslib.Crypto.Protocols.UC.not_jucSigPlain_concreteEmulates_ppt_dyadic`,
  `Cslib.Crypto.Protocols.UC.not_jucSigPlain_concreteEmulates_runtime_dyadic`,
  `Cslib.Crypto.Protocols.UC.not_jucSigPlain_emulatesOn_dyadic`: refutations of
  `Game.IndistinguishableWithin`, `ConcreteWitness`, `ConcreteEmulates` (`PPTEnvBudget` and
  `RuntimeBudget`), and `Computational.EmulatesOn` for every simulator.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Unconditional `0`-error corrupted-signer security (`(0 : Fin 2) ∈ C`) -/

/-- Whenever signer `0` is corrupted, `jucSigPlainProtocol m S` with any adversary `A` has the
exact same output PMF as `fsig.multiSession (Fin m)` with simulator
`compSim (jucSigPlainDummySim m S) A`, with no efficiency, `ReplyCap`, or `S.EUFCMA` assumptions.
-/
theorem eval_exec_jucSigPlain_of_mem (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol m S) A C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, jucSigPlainProtocol, exec_compose_dummy]
  rw [eval_exec_sigProtocol_of_mem S (dummyAdversary 2 _ _) h0
    (absorbHybrid C (jucSigHybrid m) (absorbAdversary C A Z)) κ z]
  rw [exec_compSim, absorbAdversary_dummy, ← eval_exec_compose_hybridSim]
  change (exec (jucSigProtocol m) (hybridSim (sigSim S)) C (absorbAdversary C A Z) κ z).eval = _
  rw [← exec_compSim (φ := jucSigProtocol m)]
  rw [exec_eq_exec_dummy (jucSigProtocol m), eval_exec_jucSig_eq, ← exec_compSim]
  exact (JucPlainInternal.eval_exec_compSim_plainDummySim_eq m S A C Z κ z).symm

/-- Dummy-adversary specialization of `eval_exec_jucSigPlain_of_mem`: when `0 ∈ C`,
`jucSigPlainProtocol m S` with `dummyAdversary` matches `fsig.multiSession (Fin m)` with
`jucSigPlainDummySim m S` identically at the PMF level. -/
theorem eval_exec_jucSigPlain_dummy_of_mem (m : ℕ) (S : WordSignatureScheme)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR) (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S) C Z κ z).eval := by
  rw [eval_exec_jucSigPlain_of_mem m S (dummyAdversary 2 _ _) h0 Z κ z, exec_compSim,
    absorbAdversary_dummy]

/-- Unconditional `0`-error dummy-adversary `Game.IndistinguishableWithin` over any `{Resource}`
admission predicate `Within` enforcing `(0 : Fin 2) ∈ test.corrupted`. -/
theorem jucSigPlain_corrupt_dummy_indistinguishableWithin (m : ℕ) (S : WordSignatureScheme)
    {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR →
      Prop)
    (hWithin : ∀ κ r test, Within κ r test → (0 : Fin 2) ∈ test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (jucSigPlainProtocol m S))
      (ucGame (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S)) Within 0 := by
  intro κ r test ht
  simp only [ucDummyGame, ucGame, Pi.zero_apply,
    eval_exec_jucSigPlain_dummy_of_mem m S (hWithin κ r test ht), Game.advantage_self, le_rfl]

/-- Unconditional `0`-error arbitrary-adversary `Game.IndistinguishableWithin` over any
`{Resource}` admission predicate `Within` enforcing `(0 : Fin 2) ∈ test.corrupted`. -/
theorem jucSigPlain_corrupt_indistinguishableWithin (m : ℕ) (S : WordSignatureScheme)
    {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (Within : ℕ → Resource →
      UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R → Prop)
    (hWithin : ∀ κ r test, Within κ r test → (0 : Fin 2) ∈ test.corrupted) :
    Game.IndistinguishableWithin
      (ucGame (jucSigPlainProtocol m S) A)
      (ucGame (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigPlainDummySim m S) A))
      Within 0 := by
  intro κ r test ht
  simp only [ucGame, Pi.zero_apply,
    eval_exec_jucSigPlain_of_mem m S A (hWithin κ r test ht), Game.advantage_self, le_rfl]

/-- Corrupted-signer computational profile for `jucSigPlainProtocol m S` over control port
`control`: admits `SteadyAdversaryAdmissible` adversaries and tests with `(0 : Fin 2) ∈ C`, with no
`ReplyCap` or `EUFCMA` requirement on honest execution. -/
@[expose] def jucSigPlainCorruptSource (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R where
  network := jucSigPlainNetPort m
  adversary A := SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A
  tester _ C _ := (0 : Fin 2) ∈ C

/-- Zero-error `PPTEnvBudget`-indexed `ConcreteWitness` for `jucSigPlainProtocol m S` against any
`SteadyAdversaryAdmissible` adversary when signer `0` is corrupted, requiring no `S.EUFCMA`. -/
theorem jucSigPlain_corrupt_concreteWitness_ppt (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (hA : (jucSigPlainCorruptSource m control).Eligible control A) :
    ConcreteWitness
      (ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigPlainCorruptSource m control) minCap₁)
      (ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigTarget m Q R) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      A (compSim (jucSigPlainDummySim m S) A) (fun _ b => b) (fun _ _ => 0) := by
  refine ⟨⟨JucPlainInternal.isPPT_compSim_plainDummySim m S hA.2, trivial⟩,
    fun κ b C Z draw h => ⟨trivial, (hmin κ).trans h.2.1, h.2.2⟩,
    fun κ b C Z draw h => ?_⟩
  have hs : sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ =
      sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ := by
    unfold sampled; congr 1; funext z
    exact eval_exec_jucSigPlain_of_mem m S A h.1 Z κ z
  rw [hs, Game.advantage_self]

/-- Zero-error `PPTEnvBudget`-indexed `ConcreteEmulates` for `jucSigPlainProtocol m S` on
`jucSigPlainCorruptSource m control`, requiring no `S.EUFCMA`. -/
theorem jucSigPlain_corrupt_concreteEmulates_ppt (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    ConcreteEmulates
      (ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigPlainCorruptSource m control) minCap₁)
      (ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigTarget m Q R) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨_, jucSigPlain_corrupt_concreteWitness_ppt m S control minCap₁ minCap₂ hmin A hA⟩

/-- Zero-error `RuntimeBudget`-indexed `ConcreteEmulates` for `jucSigPlainProtocol m S` on
`jucSigPlainCorruptSource m control`, obtained via `ConcreteEmulates.of_pptBudget_runtime` with no
`S.EUFCMA` assumption. -/
theorem jucSigPlain_corrupt_concreteEmulates_runtime (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    ConcreteEmulates
      (ConcreteProfile.ofRuntime (jucPartyPort m) control
        (jucSigPlainCorruptSource m control) minCap₁)
      (ConcreteProfile.ofRuntime (jucPartyPort m) control
        (jucSigTarget m Q R) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (fun _ b => b) (fun _ _ => 0) := by
  obtain ⟨_, _, _, _, h⟩ :=
    (jucSigPlain_corrupt_concreteEmulates_ppt m S control minCap₁ minCap₂ hmin).of_pptBudget_runtime
      hmin
  exact h

/-! ### 2. Honest-signer concrete child reduction and query/cut-forger bounds (`0 ∉ C`) -/

/-- Exact child-reduction identity: for every `(m, S, A, C, Z, draw, κ)`, the sampled
distinguishing advantage of `jucSigPlainProtocol m S` with `A` against `fsig.multiSession (Fin m)`
with `compSim (jucSigPlainDummySim m S) A` equals that of `sigProtocol S` with `dummyAdversary`
against `fsig.toProtocol` with `sigSim S` on `Computational.innerTester (jucSigHybrid m) C A Z`.
-/
theorem advantage_jucSigPlain_eq_sigProtocol (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (draw : Sampler) (κ : ℕ) :
    Game.advantage
      (sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ) =
      Game.advantage
        (sampled (exec (sigProtocol S) (dummyAdversary 2 _ _) C
          (innerTester (jucSigHybrid m) C A Z)) draw κ)
        (sampled (exec fsig.toProtocol (sigSim S) C
          (innerTester (jucSigHybrid m) C A Z)) draw κ) := by
  have hreal : sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ =
      sampled (exec (sigProtocol S) (dummyAdversary 2 _ _) C
        (innerTester (jucSigHybrid m) C A Z)) draw κ := by
    unfold sampled; congr 1; funext z
    rw [exec_eq_exec_dummy, jucSigPlainProtocol, exec_compose_dummy]
  have hideal : sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ =
      sampled (exec fsig.toProtocol (sigSim S) C
        (innerTester (jucSigHybrid m) C A Z)) draw κ := by
    unfold sampled; congr 1; funext z
    rw [JucPlainInternal.eval_exec_compSim_plainDummySim_eq m S A C Z κ z]
    rw [exec_compSim (φ := (fsig.multiSession (Fin m)).toProtocol), ← eval_exec_jucSig_eq,
      ← exec_eq_exec_dummy (jucSigProtocol m)]
    change (exec (compose (jucSigHybrid m) fsig.toProtocol)
      (compSim (hybridSim (sigSim S)) A) C Z κ z).eval = _
    rw [exec_compSim, eval_exec_compose_hybridSim]
  rw [hreal, hideal]

/-- `jucSigHybrid m` makes at most `3` child UC queries (`sigPoll 0`, `keyGen`, `pollKey` in
`.key j`) and zero private samples per activation. -/
theorem jucSigHybrid_isBounded (m κ : ℕ) (C : Finset (Fin 2)) :
    (jucSigHybrid m κ C).IsBounded 3 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 3, fun q s => ?_⟩
  rcases q with ⟨i, req⟩ | (j | ⟨i, j⟩)
  · refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr ((i, sigPoll i) : Fin 2 × SigInput))).bind fun _ =>
      (OracleComp.IsCostBounded.pure _ 0 : OracleComp.IsCostBounded _ _ 0)).mono (by decide)
  · refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr (((0 : Fin 2), sigPoll 0) : Fin 2 × SigInput))).bind fun r =>
      (?_ : OracleComp.IsCostBounded _ _ 2)).mono (by decide)
    dsimp only; split_ifs
    · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
          (Sum.inr (((0 : Fin 2), SigInput.keyGen) : Fin 2 × SigInput))).bind fun _ =>
        ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
          (Sum.inr (((0 : Fin 2), SigInput.pollKey) : Fin 2 × SigInput))).bind fun _ =>
          (OracleComp.IsCostBounded.pure _ 0 : OracleComp.IsCostBounded _ _ 0))).mono (by decide)
    · exact OracleComp.IsCostBounded.pure _ 2
  · refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr ((i, sigPoll i) : Fin 2 × SigInput))).bind fun r =>
      (?_ : OracleComp.IsCostBounded _ _ 2)).mono (by decide)
    dsimp only
    cases ((s.side i).collect r).next i j
    · exact OracleComp.IsCostBounded.pure _ 2
    · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
          (Sum.inr ((i, _) : Fin 2 × SigInput))).bind fun _ =>
        (OracleComp.IsCostBounded.pure _ 1 : OracleComp.IsCostBounded _ _ 1)).mono (by decide)

/-- Concrete signing-query upper bound `ucAbsorbBound (ucAbsorbBound qZ qA) 3` for the extracted
child forger `ucForger S C (innerTester (jucSigHybrid m) C A Z) draw` when `A` has call bound
`qA` and `Z` satisfies `ucWithinCalls κ qZ ⟨C, Z, z⟩` on the support of `draw κ`. -/
theorem isQueryBounded_ucForger_innerTester (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (C : Finset (Fin 2))
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (draw : Sampler) (κ qA qZ : ℕ) (pk : List Bool)
    (hA : (A κ C).IsBounded qA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ucWithinCalls κ qZ ⟨C, Z, z⟩) :
    (ucForger S C (innerTester (jucSigHybrid m) C A Z) draw κ pk).IsQueryBounded
      (ucAbsorbBound (ucAbsorbBound qZ qA) 3) := by
  refine isQueryBounded_ucForger S C (innerTester (jucSigHybrid m) C A Z) draw κ
    (ucAbsorbBound (ucAbsorbBound qZ qA) 3) pk fun z hz => ?_
  have h1 : ucWithinCalls κ (ucAbsorbBound qZ qA) (ucAbsorbTest A ⟨C, Z, z⟩) :=
    ucWithinCalls_ucAbsorbTest hA (hZ z hz)
  have h2 : ucWithinCalls κ (ucAbsorbBound (ucAbsorbBound qZ qA) 3)
      (ucAbsorbHybridTest (jucSigHybrid m) (ucAbsorbTest A ⟨C, Z, z⟩)) :=
    ucWithinCalls_ucAbsorbHybridTest (jucSigHybrid_isBounded m κ C) h1
  dsimp only [ucWithinCalls, ucAbsorbHybridTest, ucAbsorbTest] at h2
  have h3 := h2.mul_of_le (c := 1) (cost' := Sum.elim (fun _ => 0) (fun _ => 1))
    (fun x => by cases x <;> simp)
  simpa only [Nat.mul_one] using h3

/-- Honest-signer concrete EUF-CMA reduction: for `(0 : Fin 2) ∉ C`, the sampled distinguishing
advantage of `jucSigPlainProtocol m S` against `compSim (jucSigPlainDummySim m S) A` is at most
the EUF-CMA success probability of `ucForger S C (innerTester (jucSigHybrid m) C A Z) draw`. -/
theorem advantage_jucSigPlain_le_eufCma (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (draw : Sampler) (κ : ℕ) :
    Game.advantage
      (sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ) ≤
      Game.succProbability
        (ProbComp.eval
          (S.eufCmaGame (ucForger S C (innerTester (jucSigHybrid m) C A Z) draw) κ)) := by
  rw [advantage_jucSigPlain_eq_sigProtocol]
  have hle := advantage_sigProtocol_le_eufCma S (dummyAdversary 2 _ _) h0
    (innerTester (jucSigHybrid m) C A Z) draw κ
  unfold sampled at hle ⊢
  simp_rw [exec_compSim, absorbAdversary_dummy] at hle
  exact hle

/-- Concrete `ucWithinCalls` EUF-CMA bound bundling the call-budgeted advantage inequality with
the explicit `ucAbsorbBound (ucAbsorbBound qZ qA) 3` signing-query upper bound on `ucForger`. -/
theorem advantage_jucSigPlain_withinCalls_le (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (test : UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (h0 : (0 : Fin 2) ∉ test.corrupted) {κ qA qZ : ℕ}
    (hA : (A κ test.corrupted).IsBounded qA) (hZ : ucWithinCalls κ qZ test) :
    let forger := ucForger S test.corrupted
      (innerTester (jucSigHybrid m) test.corrupted A test.env) (fun _ => pure test.aux)
    (∀ pk, (forger κ pk).IsQueryBounded (ucAbsorbBound (ucAbsorbBound qZ qA) 3)) ∧
      Game.advantage
        (ucGame (jucSigPlainProtocol m S) A test κ)
        (ucGame (fsig.multiSession (Fin m)).toProtocol
          (compSim (jucSigPlainDummySim m S) A) test κ) ≤
        Game.succProbability (ProbComp.eval (S.eufCmaGame forger κ)) := by
  refine ⟨fun pk => isQueryBounded_ucForger_innerTester m S test.corrupted A test.env
    (fun _ => pure test.aux) κ qA qZ pk hA fun z hz => ?_, ?_⟩
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hZ
  · simpa only [ucGame, sampled, ProbComp.eval_pure, PMF.pure_bind] using
      advantage_jucSigPlain_le_eufCma m S A h0 test.env (fun _ => pure test.aux) κ

/-- When `A` is admitted by `jucSigPlainSource m S control`, `Z` is strict-PPT, and `draw` is
strict-PPT, the reply-cut child forger `sigCutForger S C (innerTester (jucSigHybrid m) C A Z) draw`
at any polynomial reply-cap cut `cap` is uniform strict oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_jucPlainCutForger (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (hA : (jucSigPlainSource m S control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hcapA : AdversaryCap (jucPartyPort m) (jucSigPlainNetPort m) control A C Z)
    (draw : Sampler) (hdraw : IsPPTOn encUnary encBits draw)
    (cut cap : EnvParam → ℕ) (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (sigCutForger S C (innerTester (jucSigHybrid m) C A Z) draw cut cap) := by
  have hinner : (innerTester (jucSigHybrid m) C A Z).IsPPT sigPartyPort sigRealNetPort :=
    innerTester_ppt_of_cuts (jucSigHybrid_isPPT m)
      (WordPort.computable_partyIndex (n := 2) (jucIOPort m)) hA.1 hZ hcapA
      (jucSigHybrid_parentCap m A C Z)
  exact isOraclePPT_sigCutForger S C hinner hdraw hcut hcap

/-- Honest-signer concrete `sigCutForger` advantage bound: under `0 ∉ C` and any child
reply-fit certificate `fit` with cut `cap` for `innerTester (jucSigHybrid m) C A Z`, the
distinguishing advantage is bounded by `S.eufCmaGame` against `sigCutForger`. -/
theorem advantage_jucSigPlain_le_sigCutForger (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (draw : Sampler) (cap : EnvParam → ℕ)
    (fit : ∀ (e : EnvParam) (State : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (corruptRouter C (sigProtocol S e.secParam C)).State),
      s0 ∈ (corruptRouter C (sigProtocol S e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (sigProtocol S e.secParam C))
        WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
        e.replyBound (cap e) o (innerTester (jucSigHybrid m) C A Z e.secParam e.aux) s0 sO)
    (κ : ℕ) :
    Game.advantage
      (sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ) ≤
      Game.succProbability
        (ProbComp.eval
          (S.eufCmaGame
            (sigCutForger S C (innerTester (jucSigHybrid m) C A Z) draw cap cap) κ)) := by
  refine (advantage_jucSigPlain_le_eufCma m S A h0 Z draw κ).trans ?_
  rw [eval_eufCmaGame_sigCutForger S C _ draw cap fit κ]

/-! ### 3. Non-necessity of untagged `EUFCMA` -/

section UntaggedBypass

private def hasTagPrefix : ℕ → List Bool → Bool
  | 0, _ => false
  | k + 1, w => (w[k]? == some false) || hasTagPrefix k w

private theorem hasTagPrefix_nil (m : ℕ) : hasTagPrefix m [] = false := by
  induction m with | zero => rfl | succ k ih => simp [hasTagPrefix, ih]

private theorem hasTagPrefix_cons_false (k : ℕ) (w : List Bool) :
    hasTagPrefix (k + 1) (false :: w) = true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hasTagPrefix, ih, Bool.or_true]

private theorem hasTagPrefix_cons_true (k : ℕ) (w : List Bool) :
    hasTagPrefix (k + 1) (true :: w) = hasTagPrefix k w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hasTagPrefix, List.getElem?_cons_succ, ih]; rfl

private theorem hasTagPrefix_eq_isSome (m : ℕ) (w : List Bool) :
    hasTagPrefix m w = (untagSession (m := m) w).isSome := by
  induction m generalizing w with
  | zero => simp [hasTagPrefix, untagSession]
  | succ k ih =>
    cases w with
    | nil => simp [hasTagPrefix_nil, untagSession, splitSessionTag]
    | cons b w' =>
      cases b with
      | false => simp [hasTagPrefix_cons_false, untagSession, splitSessionTag]
      | true =>
        simp only [hasTagPrefix_cons_true, ih w', untagSession, splitSessionTag]
        cases splitSessionTag w' with
        | none => rfl
        | some p =>
          dsimp only [Option.bind_some, Option.map_some]
          by_cases h : p.1 < k
          · simp [h, Nat.succ_lt_succ h]
          · simp [h, show ¬ p.1 + 1 < k + 1 from fun hlt => h (Nat.lt_of_succ_lt_succ hlt)]

private theorem computable_hasTagPrefix (m : ℕ) :
    ComputableInPolyTime (hasTagPrefix m) encBits encBool := by
  induction m with
  | zero => exact ComputableInPolyTime.const false
  | succ k ih =>
    have hidx : ComputableInPolyTime (fun w : List Bool => w[k]?) encBits
        (encSilentOption encBool) :=
      ComputableInPolyTime.bitsGetElem? ComputableInPolyTime.id' (ComputableInPolyTime.const k)
    change ComputableInPolyTime (fun w => (w[k]? == some false) || hasTagPrefix k w)
      encBits encBool
    realize_ppt

end UntaggedBypass

/-- Scheme modifying `S` so that verification accepts every word lacking a valid session tag
(`(untagSession (m := m) msg).isNone`), while behaving identically to `S` on every tagged
word `tagSession j msg`. -/
@[expose] def untaggedBypassSig (m : ℕ) (S : WordSignatureScheme) : WordSignatureScheme where
  keyGen := S.keyGen
  sign := S.sign
  verify pk msg sig := (untagSession (m := m) msg).isNone || S.verify pk msg sig
  keyGen_ppt := S.keyGen_ppt
  sign_ppt := S.sign_ppt
  verify_polyTime := by
    have _ := computable_hasTagPrefix m
    have _ := S.verify_polyTime
    have hfn : (fun p : List Bool × List Bool × List Bool =>
        (untagSession (m := m) p.2.1).isNone || S.verify p.1 p.2.1 p.2.2) =
        fun p : List Bool × List Bool × List Bool =>
          !hasTagPrefix m p.2.1 || S.verify p.1 p.2.1 p.2.2 := by
      funext ⟨pk, msg, sig⟩; simp [hasTagPrefix_eq_isSome m msg]
    rw [hfn]; realize_ppt
  verify_sign n pk sk hkeys msg sig hsig := by
    rw [S.verify_sign n pk sk hkeys msg sig hsig, Bool.or_true]

/-- `untaggedBypassSig m S` fails unrestricted `EUFCMA`: `fixedPairForger` succeeds with probability
`1` (`[]` has no session tag, so `verify pk [] [] = true`). -/
theorem not_eufCma_untaggedBypassSig (m : ℕ) (S : WordSignatureScheme) :
    ¬ (untaggedBypassSig m S).EUFCMA := by
  intro h
  have hneg := h.negligible fixedPairForger isOraclePPT_fixedPairForger
  have hsucc : ∀ κ,
      Game.succProbability (ProbComp.eval ((untaggedBypassSig m S).eufCmaGame fixedPairForger κ)) =
        1 := fun κ => by
    have hev : ProbComp.eval ((untaggedBypassSig m S).eufCmaGame fixedPairForger κ) =
        PMF.pure true := by
      calc
        ProbComp.eval ((untaggedBypassSig m S).eufCmaGame fixedPairForger κ)
            = PMF.map (fun _ => true) (S.keyGen κ).eval := by
              simp [WordSignatureScheme.eufCmaGame, fixedPairForger, untaggedBypassSig,
                untagSession, splitSessionTag]
        _ = PMF.pure true := by erw [PMF.map_const]
    simp [Game.succProbability, hev]
  exact Cslib.Crypto.not_negligible_const one_ne_zero (by simpa only [hsucc] using hneg)

section UntaggedEq

private abbrev PlainRealStateEq (m : ℕ) : Type :=
  JucState m × SigSlots × (List Bool × List Bool) × Bool

private def TaggedVerifyStateInv (m : ℕ) : PlainRealStateEq m → Prop
  | (_, sl, _) => ∀ pk w sig, sl.pendingVerify = some (pk, w, sig) →
      (untagSession (m := m) w).isSome = true

private theorem sigSlots_onSigner_pendingVerify (reg : Option (List Bool)) (sl : SigSlots)
    (inp : SigInput) : (sl.onSigner reg inp).2.pendingVerify = sl.pendingVerify := by
  cases inp <;> simp [SigSlots.onSigner] <;> split_ifs <;> rfl

private theorem sigSlots_onInput_preserves_tv {m : ℕ} (sl : SigSlots) (reg : Option (List Bool))
    (i : Fin 2) (inp : SigInput)
    (hcur : ∀ pk w sig, sl.pendingVerify = some (pk, w, sig) →
      (untagSession (m := m) w).isSome = true)
    (hin : i = 1 → ∀ pk w sig, inp = .verify pk w sig → (untagSession (m := m) w).isSome = true) :
    ∀ pk w sig, (sl.onInput reg i inp).2.pendingVerify = some (pk, w, sig) →
      (untagSession (m := m) w).isSome = true := by
  intro pk w sig he
  by_cases hi : i = 0
  · subst hi; simp only [SigSlots.onInput, ↓reduceIte] at he
    exact hcur pk w sig (sigSlots_onSigner_pendingVerify reg sl inp ▸ he)
  · have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1; simp only [SigSlots.onInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at he
    rcases inp with _ | _ | _ | _ | ⟨pk', w', sig'⟩ | _
    · exact hcur pk w sig he
    · exact hcur pk w sig he
    · exact hcur pk w sig he
    · exact hcur pk w sig he
    · simp only [SigSlots.onVerifier] at he; split_ifs at he
      · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj he; exact hin rfl pk w sig rfl
      · exact hcur pk w sig he
    · exact hcur pk w sig he

private abbrev SigChildSpecC :=
  protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)

private theorem sigStepC_party {κ : ℕ} (S : WordSignatureScheme) (C : Finset (Fin 2))
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) (i : Fin 2) (inp : SigInput) :
    ((corruptRouter C (sigProtocol S κ C)).handle (.inl (i, inp))).run (sl, keys, reg) =
      if i ∈ C then pure (none, (sl, keys, reg))
      else
        let r := sl.onInput (if reg then some keys.1 else none) i inp
        pure (r.1, (r.2, keys, reg)) := by
  by_cases hc : i ∈ C
  · simp only [corruptRouter, sigProtocol, hc, ↓reduceIte]; erw [StateT.run_pure]; rfl
  · simp [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      sigHybrid, sigResource, Machine.comp, hc, Machine.runFrom_query, Equiv.prodAssoc,
      StateT.run]; rfl

private theorem sigStepC_corruptParty {κ : ℕ} (S : WordSignatureScheme) (C : Finset (Fin 2))
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) (i : Fin 2) (inp : SigInput) :
    ((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inl (i, inp)))).run (sl, keys, reg) =
      if i ∈ C then
        let r := sl.onInput (if reg then some keys.1 else none) i inp
        pure (.inl r.1, (r.2, keys, reg))
      else pure (.inl none, (sl, keys, reg)) := by
  by_cases hc : i ∈ C
  · simp [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
      HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, hc,
      Machine.runFrom_query, Equiv.prodAssoc, StateT.run]; rfl
  · simp only [corruptRouter, routeNet, hc, ↓reduceIte]; erw [StateT.run_pure]; rfl

private theorem sigStepC_tickKeyGen {κ : ℕ} (S : WordSignatureScheme) (C : Finset (Fin 2))
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    ((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inr .tickKeyGen))).run (sl, keys, reg) =
      if sl.keyGenPending then
        pure (.inr (), (if reg then sl else { sl with keyGenPending := false }, keys, true))
      else pure (.inr (), (sl, keys, reg)) := by
  simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run_map]
  dsimp only [StateT.run]
  cases hk : sl.keyGenPending <;> cases hr : reg <;>
    simp [Machine.runFrom_map, Machine.runFrom_query, Machine.runFrom_pure,
      Equiv.prodAssoc, StateT.run] <;> rfl

private theorem sigStepC_tickVerify {κ : ℕ} (S : WordSignatureScheme) (C : Finset (Fin 2))
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    ((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inr .tickVerify))).run (sl, keys, reg) =
      match sl.pendingVerify with
      | some (pk', m', s') =>
          pure (.inr (),
            ({ sl with pendingVerify := none, verifyOut := some (S.verify pk' m' s') },
              keys, reg))
      | none => pure (.inr (), (sl, keys, reg)) := by
  simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run_map]
  dsimp only [StateT.run]
  cases hpv : sl.pendingVerify <;>
    simp [Machine.runFrom_map, Machine.runFrom_query, Machine.runFrom_pure,
      Equiv.prodAssoc, StateT.run] <;> rfl

private theorem sigStepC_tickSign {κ : ℕ} (S : WordSignatureScheme) (C : Finset (Fin 2))
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    ((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inr .tickSign))).run (sl, keys, reg) =
      match sl.pendingSign with
      | some msg =>
          if reg then
            ProbOracleComp.sample (S.sign keys.2 msg) >>= fun sig =>
              pure (.inr (), ({ sl with pendingSign := none, sigOut := some sig }, keys, true))
          else pure (.inr (), (sl, keys, false))
      | none => pure (.inr (), (sl, keys, reg)) := by
  simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run_map]
  dsimp only [StateT.run]
  cases hps : sl.pendingSign <;> cases hr : reg
  · simp [Machine.runFrom_pure, Equiv.prodAssoc]; rfl
  · simp [Machine.runFrom_pure, Equiv.prodAssoc]; rfl
  · simp [Machine.runFrom_map, Machine.runFrom_query, Equiv.prodAssoc, StateT.run]; rfl
  · simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, Equiv.prodAssoc,
      StateT.run, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def]; rfl

private theorem jucHybridC_handle_party {m κ : ℕ} (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) (s : JucState m) (hi : i ∉ C) :
    ((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
        ((.inl (i, req)) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpecC) (.inl (i, sigPoll i)) >>= fun r =>
        pure (s.onParty r i req) := by
  simp [routeCorrupt, hi, hybridWrap, jucSigHybrid, liftParty, StateT.run]

private theorem jucHybridC_handle_corruptParty {m κ : ℕ} (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) (s : JucState m) (hi : i ∈ C) :
    ((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
        ((.inr (.inl (i, req))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpecC) (.inl (i, sigPoll i)) >>= fun r =>
        let res := s.onParty r i req
        pure ((.inl res.1 : JucPlainRoutedR), res.2) := by
  simp only [routeCorrupt, routeNet, hi, ↓reduceIte, hybridWrap, jucSigHybrid, liftParty,
    StateT.run_map]
  simp only [StateT.run, map_eq_bind_pure_comp, Function.comp_def]
  rfl

private theorem jucHybridC_handle_key {m κ : ℕ} (C : Finset (Fin 2)) (j : Fin m) (s : JucState m) :
    ((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
        ((.inr (.inr (.inl (.key j)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpecC) (.inl (0, sigPoll 0)) >>= fun r =>
        if (((s.side 0).collect r).slots j).keyGenPending then
          ProbOracleComp.query (.inl (0, .keyGen)) >>= fun _ =>
          ProbOracleComp.query (.inl (0, .pollKey)) >>= fun k =>
          pure ((.inr (.inl ()) : JucPlainRoutedR), s.fetchKey r j (sigKeyOf k))
        else
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := Function.update s.side 0 ((s.side 0).collect r) }) := by
  simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, liftParty, StateT.run_map]
  simp only [StateT.run, map_eq_bind_pure_comp, queryParty, OracleComp.interpret_bind, bind_assoc]
  refine bind_congr fun r => ?_
  split_ifs <;> simp [OracleComp.interpret_bind, OracleComp.interpret_pure]

private theorem jucHybridC_handle_submit {m κ : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    (s : JucState m) :
    ((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
        ((.inr (.inr (.inl (.submit i j)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpecC) (.inl (i, sigPoll i)) >>= fun r =>
        match ((s.side i).collect r).next i j with
        | some x =>
          ProbOracleComp.query (.inl (i, x)) >>= fun _ =>
          let sd' := { (s.side i).collect r with active := some j }
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := Function.update s.side i sd' })
        | none =>
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := Function.update s.side i ((s.side i).collect r) }) := by
  simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, liftParty, StateT.run_map]
  simp only [StateT.run, map_eq_bind_pure_comp, queryParty, OracleComp.interpret_bind, bind_assoc]
  refine bind_congr fun r => ?_
  rcases h : ((s.side i).collect r).next i j with _ | x <;>
    simp [OracleComp.interpret_pure]

private theorem jucHybridC_handle_subParty {m κ : ℕ} (C : Finset (Fin 2)) (i : Fin 2)
    (sreq : SigInput) (s : JucState m) :
    ((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
        ((.inr (.inr (.inr (.inl (i, sreq))))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpecC) (.inr (.inl (i, sreq))) >>= fun r =>
        pure ((.inr (.inr r) : JucPlainRoutedR), s) := by
  simp [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, queryAdv,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind]

private theorem jucHybridC_handle_tick {m κ : ℕ} (C : Finset (Fin 2)) (tk : SigNetQ)
    (s : JucState m) :
    ((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
        ((.inr (.inr (.inr (.inr tk)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpecC) (.inr (.inr tk)) >>= fun r =>
        pure ((.inr (.inr r) : JucPlainRoutedR), s) := by
  simp [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, queryAdv,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind]

private theorem jucStepC_unfold (m : ℕ) (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)
    (js : JucState m) (cs : SigSlots × (List Bool × List Bool) × Bool) :
    (Machine.closeEval
        (((corruptRouter C (jucSigPlainProtocol m S κ C)).handle q).run (js, cs)) :
        PMF (_ × PlainRealStateEq m)) =
      match q with
      | .inl (i, req) =>
          if i ∈ C then PMF.pure (none, (js, cs))
          else
            (Machine.closeEval ((corruptRouter C (sigProtocol S κ C)).runFrom
              ((((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
                (.inl (i, req))).run js :
                  ProbOracleComp SigChildSpecC (_ × JucState m))) cs)).map
              (Equiv.prodAssoc _ (JucState m) (SigSlots × (List Bool × List Bool) × Bool))
      | .inr (.inl (i, req)) =>
          if i ∈ C then
            (Machine.closeEval ((corruptRouter C (sigProtocol S κ C)).runFrom
              ((((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
                (.inr (.inl (i, req)))).run js :
                  ProbOracleComp SigChildSpecC (_ × JucState m))) cs)).map
              (Equiv.prodAssoc _ (JucState m) (SigSlots × (List Bool × List Bool) × Bool))
          else PMF.pure (.inl none, (js, cs))
      | .inr (.inr qn) =>
          (Machine.closeEval ((corruptRouter C (sigProtocol S κ C)).runFrom
            ((((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle
              (.inr (.inr qn))).run js :
                ProbOracleComp SigChildSpecC (_ × JucState m))) cs)).map
            (Equiv.prodAssoc _ (JucState m) (SigSlots × (List Bool × List Bool) × Bool)) := by
  have finish : ∀ {NQ NR S₁ : Type}
      (M : Machine OracleSpec.empty SigChildSpecC) (f : NQ → NR)
      (p : ProbOracleComp SigChildSpecC (NQ × S₁)) (cs : M.State),
      Machine.closeEval (Prod.map f id <$> (Equiv.prodAssoc _ _ _ <$> M.runFrom p cs)) =
      PMF.map (Equiv.prodAssoc _ _ _) (Machine.closeEval (M.runFrom (Prod.map f id <$> p) cs)) := by
    intro NQ NR S₁ M f p cs
    erw [Machine.runFrom_map, Machine.closeEval_map, Machine.closeEval_map,
      Machine.closeEval_map]
    simp only [PMF.map_comp]; rfl
  rcases q with ⟨i, req⟩ | qn
  · by_cases hc : i ∈ C
    · simp only [corruptRouter, hc, ↓reduceIte]
      erw [StateT.run_pure, Machine.closeEval_pure]; rfl
    · simp only [corruptRouter, jucSigPlainProtocol, compose, hc, ↓reduceIte, Machine.comp,
        routeCorrupt]
      dsimp only [StateT.run]; erw [Machine.closeEval_map]; rfl
  · cases qn with
    | inl p =>
      rcases p with ⟨i, req⟩
      by_cases hc : i ∈ C
      · simp only [corruptRouter, routeNet, jucSigPlainProtocol, compose, hc, ↓reduceIte,
          Machine.comp, routeCorrupt]
        erw [StateT.run_map, StateT.run_map]
        dsimp only [StateT.run]
        exact finish (corruptRouter C (sigProtocol S κ C)) Sum.inl _ cs
      · simp only [corruptRouter, routeNet, jucSigPlainProtocol, compose, hc, ↓reduceIte]
        erw [StateT.run_pure, Machine.closeEval_pure]; rfl
    | inr qs =>
      rcases qs with jn | (ij | tk) <;>
        (simp only [corruptRouter, routeNet, jucSigPlainProtocol, compose, Machine.comp,
           routeCorrupt]
         erw [StateT.run_map, StateT.run_map]
         dsimp only [StateT.run]
         exact finish (corruptRouter C (sigProtocol S κ C)) Sum.inr _ cs)

private theorem jucStepC_party (m : ℕ) (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) (js : JucState m)
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    (Machine.closeEval (((corruptRouter C (jucSigPlainProtocol m S κ C)).handle
        (.inl (i, req))).run (js, sl, keys, reg)) :
        PMF (_ × PlainRealStateEq m)) =
      if i ∈ C then PMF.pure (none, (js, sl, keys, reg))
      else
        let r0 := sl.onInput (if reg then some keys.1 else none) i (sigPoll i)
        let p1 := js.onParty r0.1 i req
        PMF.pure (p1.1, (p1.2, r0.2, keys, reg)) := by
  erw [jucStepC_unfold]; dsimp only
  by_cases hc : i ∈ C
  · simp only [hc, ↓reduceIte]; rfl
  · simp only [hc, ↓reduceIte]
    erw [jucHybridC_handle_party C i req js hc, Machine.runFrom_bind, Machine.runFrom_query,
      sigStepC_party]
    simp only [hc, ↓reduceIte]
    erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem jucStepC_corruptParty (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) (js : JucState m)
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    (Machine.closeEval (((corruptRouter C (jucSigPlainProtocol m S κ C)).handle
        (.inr (.inl (i, req)))).run (js, sl, keys, reg)) :
        PMF (_ × PlainRealStateEq m)) =
      if i ∈ C then
        let p1 := js.onParty none i req
        PMF.pure (.inl p1.1, (p1.2, sl, keys, reg))
      else PMF.pure (.inl none, (js, sl, keys, reg)) := by
  erw [jucStepC_unfold]; dsimp only
  by_cases hc : i ∈ C
  · simp only [hc, ↓reduceIte]
    erw [jucHybridC_handle_corruptParty C i req js hc, Machine.runFrom_bind,
      Machine.runFrom_query, sigStepC_party]
    simp only [hc, ↓reduceIte]
    erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  · simp only [hc, ↓reduceIte]; rfl

private theorem jucStepC_key (m : ℕ) (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin m) (js : JucState m) (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    (Machine.closeEval (((corruptRouter C (jucSigPlainProtocol m S κ C)).handle
        (.inr (.inr (.inl (.key j))))).run (js, sl, keys, reg)) :
        PMF (_ × PlainRealStateEq m)) =
      let r0 := if (0 : Fin 2) ∈ C then (none, sl)
        else sl.onInput (if reg then some keys.1 else none) 0 (sigPoll 0)
      if ((js.side 0).collect r0.1).slots j |>.keyGenPending then
        let r1 := if (0 : Fin 2) ∈ C then (none, r0.2)
          else r0.2.onInput (if reg then some keys.1 else none) 0 .keyGen
        let r2 := if (0 : Fin 2) ∈ C then (none, r1.2)
          else r1.2.onInput (if reg then some keys.1 else none) 0 .pollKey
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          (js.fetchKey r0.1 j (sigKeyOf r2.1), r2.2, keys, reg))
      else
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side 0 ((js.side 0).collect r0.1) },
            r0.2, keys, reg)) := by
  erw [jucStepC_unfold]; dsimp only
  erw [jucHybridC_handle_key, Machine.runFrom_bind, Machine.runFrom_query, sigStepC_party]
  by_cases hc0 : (0 : Fin 2) ∈ C <;> simp only [hc0, ↓reduceIte] <;> erw [pure_bind]
  · by_cases hkg : (((js.side 0).collect none).slots j).keyGenPending = true <;>
      simp only [hkg, ↓reduceIte, Bool.false_eq_true]
    · erw [Machine.runFrom_bind, Machine.runFrom_query, sigStepC_party]
      simp only [hc0, ↓reduceIte]
      erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query, sigStepC_party]
      simp only [hc0, ↓reduceIte]
      erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  · by_cases hkg : (((js.side 0).collect
        (sl.onInput (if reg then some keys.1 else none) 0 (sigPoll 0)).1).slots j).keyGenPending
        = true <;> simp only [hkg, ↓reduceIte, Bool.false_eq_true]
    · erw [Machine.runFrom_bind, Machine.runFrom_query, sigStepC_party]
      simp only [hc0, ↓reduceIte]
      erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query, sigStepC_party]
      simp only [hc0, ↓reduceIte]
      erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem jucStepC_submit (m : ℕ) (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (j : Fin m) (js : JucState m) (sl : SigSlots)
    (keys : List Bool × List Bool) (reg : Bool) :
    (Machine.closeEval (((corruptRouter C (jucSigPlainProtocol m S κ C)).handle
        (.inr (.inr (.inl (.submit i j))))).run (js, sl, keys, reg)) :
        PMF (_ × PlainRealStateEq m)) =
      let r0 := if i ∈ C then (none, sl)
        else sl.onInput (if reg then some keys.1 else none) i (sigPoll i)
      match ((js.side i).collect r0.1).next i j with
      | some x =>
        let r1 := if i ∈ C then (none, r0.2)
          else r0.2.onInput (if reg then some keys.1 else none) i x
        let sd' := { (js.side i).collect r0.1 with active := some j }
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side i sd' }, r1.2, keys, reg))
      | none =>
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side i ((js.side i).collect r0.1) },
            r0.2, keys, reg)) := by
  erw [jucStepC_unfold]; dsimp only
  erw [jucHybridC_handle_submit, Machine.runFrom_bind, Machine.runFrom_query, sigStepC_party]
  by_cases hc : i ∈ C <;> simp only [hc, ↓reduceIte] <;> erw [pure_bind]
  · rcases hnxt : ((js.side i).collect none).next i j with _ | x
    · erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [Machine.runFrom_bind, Machine.runFrom_query, sigStepC_party]
      simp only [hc, ↓reduceIte]
      erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  · rcases hnxt : ((js.side i).collect
      (sl.onInput (if reg then some keys.1 else none) i (sigPoll i)).1).next i j with _ | x
    · erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [Machine.runFrom_bind, Machine.runFrom_query, sigStepC_party]
      simp only [hc, ↓reduceIte]
      erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem jucStepC_subParty (m : ℕ) (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (sreq : SigInput) (js : JucState m) (sl : SigSlots)
    (keys : List Bool × List Bool) (reg : Bool) :
    (Machine.closeEval (((corruptRouter C (jucSigPlainProtocol m S κ C)).handle
        (.inr (.inr (.inr (.inl (i, sreq)))))).run (js, sl, keys, reg)) :
        PMF (_ × PlainRealStateEq m)) =
      if i ∈ C then
        let r := sl.onInput (if reg then some keys.1 else none) i sreq
        PMF.pure ((.inr (.inr (.inl r.1)) : JucPlainRoutedR), (js, r.2, keys, reg))
      else PMF.pure ((.inr (.inr (.inl none)) : JucPlainRoutedR), (js, sl, keys, reg)) := by
  erw [jucStepC_unfold]; dsimp only
  erw [jucHybridC_handle_subParty, Machine.runFrom_bind, Machine.runFrom_query,
    sigStepC_corruptParty]
  by_cases hc : i ∈ C <;> simp only [hc, ↓reduceIte] <;>
    erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] <;> rfl

private theorem jucStepC_tick (m : ℕ) (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (tk : SigNetQ) (js : JucState m) (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    (Machine.closeEval (((corruptRouter C (jucSigPlainProtocol m S κ C)).handle
        (.inr (.inr (.inr (.inr tk))))).run (js, sl, keys, reg)) :
        PMF (_ × PlainRealStateEq m)) =
      match tk with
      | .tickKeyGen =>
          if sl.keyGenPending then
            PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR),
              (js, if reg then sl else { sl with keyGenPending := false }, keys, true))
          else PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR), (js, sl, keys, reg))
      | .tickSign =>
          match sl.pendingSign with
          | some msg =>
              if reg then
                (S.sign keys.2 msg).eval.map fun sig =>
                  ((.inr (.inr (.inr ())) : JucPlainRoutedR),
                    (js, { sl with pendingSign := none, sigOut := some sig }, keys, true))
              else PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR), (js, sl, keys, false))
          | none => PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR), (js, sl, keys, reg))
      | .tickVerify =>
          match sl.pendingVerify with
          | some (pk', m', s') =>
              PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR),
                (js, { sl with pendingVerify := none, verifyOut := some (S.verify pk' m' s') },
                  keys, reg))
          | none => PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR), (js, sl, keys, reg)) := by
  erw [jucStepC_unfold]; dsimp only
  erw [jucHybridC_handle_tick, Machine.runFrom_bind, Machine.runFrom_query]
  cases tk
  · erw [sigStepC_tickKeyGen]
    split_ifs <;>
      erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] <;> rfl
  · erw [sigStepC_tickSign]
    cases hps : sl.pendingSign <;> cases hr : reg <;> simp only [↓reduceIte]
    · erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [Machine.closeEval_bind, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind,
        PMF.bind_bind]
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.bind _) (funext fun sig => ?_)
      erw [Machine.closeEval_pure, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map]; rfl
  · erw [sigStepC_tickVerify]
    cases hpv : sl.pendingVerify <;>
      erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] <;> rfl

private theorem taggedVerifyStateInv_pres_tick {m κ : ℕ} (S : WordSignatureScheme)
    (C : Finset (Fin 2)) (js : JucState m) (sl : SigSlots)
    (keys : List Bool × List Bool) (reg : Bool) (tk : SigNetQ)
    (hinv : TaggedVerifyStateInv m (js, sl, keys, reg))
    {a : JucPlainRoutedR} {st' : PlainRealStateEq m}
    (hmem : (a, st') ∈ (Machine.closeEval (((corruptRouter C
      (jucSigPlainProtocol m (untaggedBypassSig m S) κ C)).handle
      (.inr (.inr (.inr (.inr tk))))).run (js, sl, keys, reg)) :
        PMF (_ × PlainRealStateEq m)).support) :
    TaggedVerifyStateInv m st' := by
  rcases st' with ⟨js', sl', keys', reg'⟩
  erw [jucStepC_tick] at hmem
  cases tk
  · split_ifs at hmem <;> rw [PMF.mem_support_pure_iff] at hmem <;>
      cases Prod.mk.inj hmem |>.2 <;> exact hinv
  · cases hps : sl.pendingSign <;> simp only [hps] at hmem
    · rw [PMF.mem_support_pure_iff] at hmem; cases Prod.mk.inj hmem |>.2; exact hinv
    · split_ifs at hmem <;>
        [ (rw [PMF.mem_support_map_iff] at hmem; rcases hmem with ⟨_, -, hr⟩
           cases Prod.mk.inj hr |>.2; exact hinv);
          (rw [PMF.mem_support_pure_iff] at hmem; cases Prod.mk.inj hmem |>.2; exact hinv) ]
  · cases hpv : sl.pendingVerify <;> simp only [hpv] at hmem <;>
      rw [PMF.mem_support_pure_iff] at hmem <;> cases Prod.mk.inj hmem |>.2
    · exact hinv
    · simp [TaggedVerifyStateInv]

private theorem taggedVerifyStateInv_pres {m κ : ℕ} (S : WordSignatureScheme)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) :
    let step := fun (T : WordSignatureScheme) q (st : PlainRealStateEq m) =>
      (Machine.closeEval (((corruptRouter C (jucSigPlainProtocol m T κ C)).handle q).run st) :
        PMF (_ × PlainRealStateEq m))
    ∀ q (st : PlainRealStateEq m), TaggedVerifyStateInv m st →
      ∀ a (st' : PlainRealStateEq m), (a, st') ∈ (step (untaggedBypassSig m S) q st).support →
        TaggedVerifyStateInv m st' := by
  rintro step q ⟨js, sl, keys, reg⟩ hinv a ⟨js', sl', keys', reg'⟩ hmem
  rcases q with ⟨i, req⟩ | (⟨i, req⟩ | ((⟨j⟩ | ⟨i, j⟩) | (⟨i, sreq⟩ | tk)))
  · dsimp only [step] at hmem; erw [jucStepC_party] at hmem
    by_cases hc : i ∈ C <;> simp only [hc, ↓reduceIte, PMF.mem_support_pure_iff] at hmem <;>
      cases Prod.mk.inj hmem |>.2
    · exact hinv
    · exact sigSlots_onInput_preserves_tv sl _ i (sigPoll i) hinv
        fun hi => by subst hi; intro _ _ _ h; cases h
  · dsimp only [step] at hmem; erw [jucStepC_corruptParty] at hmem
    by_cases hc : i ∈ C <;> simp only [hc, ↓reduceIte, PMF.mem_support_pure_iff] at hmem <;>
      cases Prod.mk.inj hmem |>.2 <;> exact hinv
  · dsimp only [step] at hmem; erw [jucStepC_key] at hmem
    by_cases hc0 : (0 : Fin 2) ∈ C <;> simp only [hc0, ↓reduceIte] at hmem
    · split_ifs at hmem <;> rw [PMF.mem_support_pure_iff] at hmem <;>
        cases Prod.mk.inj hmem |>.2 <;> exact hinv
    · cases hr : reg <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hmem
      · have h0 := sigSlots_onInput_preserves_tv sl none 0 (sigPoll 0) hinv
          (fun h => absurd h (by decide))
        split_ifs at hmem <;> rw [PMF.mem_support_pure_iff] at hmem <;>
          cases Prod.mk.inj hmem |>.2
        · exact sigSlots_onInput_preserves_tv _ _ 0 .pollKey
            (sigSlots_onInput_preserves_tv _ _ 0 .keyGen h0 (fun h => absurd h (by decide)))
            (fun h => absurd h (by decide))
        · exact h0
      · have h0 := sigSlots_onInput_preserves_tv sl (some keys.1) 0 (sigPoll 0) hinv
          (fun h => absurd h (by decide))
        split_ifs at hmem <;> rw [PMF.mem_support_pure_iff] at hmem <;>
          cases Prod.mk.inj hmem |>.2
        · exact sigSlots_onInput_preserves_tv _ _ 0 .pollKey
            (sigSlots_onInput_preserves_tv _ _ 0 .keyGen h0 (fun h => absurd h (by decide)))
            (fun h => absurd h (by decide))
        · exact h0
  · dsimp only [step] at hmem; erw [jucStepC_submit] at hmem
    by_cases hc : i ∈ C <;> simp only [hc, ↓reduceIte] at hmem
    · split at hmem <;>
        rw [PMF.mem_support_pure_iff] at hmem <;> cases Prod.mk.inj hmem |>.2 <;> exact hinv
    · have h0 := sigSlots_onInput_preserves_tv sl (if reg then some keys.1 else none) i (sigPoll i)
        hinv (fun hi => by subst hi; intro _ _ _ h; cases h)
      cases hnxt : ((js.side i).collect
          (sl.onInput (if reg then some keys.1 else none) i (sigPoll i)).1).next i j with
      | none =>
        rw [hnxt] at hmem; rw [PMF.mem_support_pure_iff] at hmem
        cases Prod.mk.inj hmem |>.2; exact h0
      | some x =>
        rw [hnxt] at hmem; rw [PMF.mem_support_pure_iff] at hmem; cases Prod.mk.inj hmem |>.2
        refine sigSlots_onInput_preserves_tv _ _ i x h0 fun hi => ?_
        subst hi
        cases hpv : (((js.side 1).collect
            (sl.onInput (if reg then some keys.1 else none) 1 (sigPoll 1)).1).slots
              j).pendingVerify with
        | none => simp [JucSide.next, SigSlots.unanswered, hpv] at hnxt
        | some v =>
          rcases v with ⟨pk0, m0, s0⟩
          have hx :
              ((js.side 1).collect
                  (sl.onInput (if reg then some keys.1 else none) 1 (sigPoll 1)).1).active =
                none ∧
                tagInput j (.verify pk0 m0 s0) = x := by
            simpa [JucSide.next, SigSlots.unanswered, hpv] using hnxt
          obtain ⟨_, rfl⟩ := hx; intro _ _ _ he; cases he; simp [untagSession_tagSession]
  · dsimp only [step] at hmem; erw [jucStepC_subParty] at hmem
    by_cases hc : i ∈ C <;> simp only [hc, ↓reduceIte, PMF.mem_support_pure_iff] at hmem <;>
      cases Prod.mk.inj hmem |>.2
    · have hi0 : i = 0 := by have hne : i ≠ 1 := fun h => h1 (h ▸ hc); fin_cases i <;> simp_all
      subst hi0
      exact sigSlots_onInput_preserves_tv sl _ 0 sreq hinv (fun h => absurd h (by decide))
    · exact hinv
  · exact taggedVerifyStateInv_pres_tick S C js sl keys reg tk hinv hmem

private theorem taggedVerifyStateInv_step_eq {m κ : ℕ} (S : WordSignatureScheme)
    (C : Finset (Fin 2)) :
    let step := fun (T : WordSignatureScheme) q (st : PlainRealStateEq m) =>
      (Machine.closeEval (((corruptRouter C (jucSigPlainProtocol m T κ C)).handle q).run st) :
        PMF (_ × PlainRealStateEq m))
    ∀ q (st : PlainRealStateEq m), TaggedVerifyStateInv m st →
      step (untaggedBypassSig m S) q st = step S q st := by
  rintro step q ⟨js, sl, keys, reg⟩ hinv
  dsimp only [step]
  rcases q with ⟨i, req⟩ | (⟨i, req⟩ | ((⟨j⟩ | ⟨i, j⟩) | (⟨i, sreq⟩ | tk)))
  · erw [jucStepC_party]
  · erw [jucStepC_corruptParty]
  · erw [jucStepC_key, jucStepC_key]
  · erw [jucStepC_submit, jucStepC_submit]
  · erw [jucStepC_subParty]
  · erw [jucStepC_tick, jucStepC_tick]
    cases tk with
    | tickKeyGen | tickSign => rfl
    | tickVerify =>
      cases hpv : sl.pendingVerify with
      | none => rfl
      | some t =>
        rcases t with ⟨pk', w', sig'⟩
        have hisSome := hinv pk' w' sig' hpv
        have hisNone : (untagSession (m := m) w').isNone = false := by
          cases h : untagSession (m := m) w' <;> simp_all
        simp [untaggedBypassSig, hisNone]

end UntaggedEq

/-- Exact execution identity for `untaggedBypassSig m S`: whenever the verifier party `1` is honest
(`(1 : Fin 2) ∉ C`), `jucSigHybrid m` only ever passes session-tagged messages (`tagSession j msg`)
to `sigProtocol`, so `jucSigPlainProtocol m (untaggedBypassSig m S)` has the **exact same output
PMF** as `jucSigPlainProtocol m S` on every `(A, Z, κ, z)`. -/
theorem eval_exec_jucSigPlain_untaggedBypassSig_eq (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol m (untaggedBypassSig m S)) A C Z κ z).eval =
      (exec (jucSigPlainProtocol m S) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (jucSigPlainProtocol m (untaggedBypassSig m S)),
    exec_eq_exec_dummy (jucSigPlainProtocol m S),
    exec_dummyAdversary, exec_dummyAdversary,
    SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
  let stepU : ∀ q, PlainRealStateEq m → PMF (_ × PlainRealStateEq m) := fun q st =>
    Machine.closeEval
      (((corruptRouter C (jucSigPlainProtocol m (untaggedBypassSig m S) κ C)).handle q).run st)
  let stepS : ∀ q, PlainRealStateEq m → PMF (_ × PlainRealStateEq m) := fun q st =>
    Machine.closeEval
      (((corruptRouter C (jucSigPlainProtocol m S κ C)).handle q).run st)
  have hpres := taggedVerifyStateInv_pres (m := m) (κ := κ) S C h1
  have hstepEq := taggedVerifyStateInv_step_eq (m := m) (κ := κ) S C
  have hinit : ((corruptRouter C (jucSigPlainProtocol m (untaggedBypassSig m S) κ C)).init.eval :
        PMF (PlainRealStateEq m)) =
      ((corruptRouter C (jucSigPlainProtocol m S κ C)).init.eval : PMF (PlainRealStateEq m)) := rfl
  have hinitInv : ∀ st ∈
      ((corruptRouter C (jucSigPlainProtocol m (untaggedBypassSig m S) κ C)).init.eval :
        PMF (PlainRealStateEq m)).support, TaggedVerifyStateInv m st := by
    intro st hst
    simp only [corruptRouter, jucSigPlainProtocol, compose, hybridWrap, jucSigHybrid, sigProtocol,
      HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid, sigResource,
      Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] at hst
    supp_cases hst with ⟨⟨pk, sk⟩, -, rfl⟩
    intro _ _ _ h; cases h
  rw [hinit]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (st : PlainRealStateEq m) hst => ?_
  have hpure : ∀ (α : Type) (p : PMF (α × PlainRealStateEq m)),
      (p.bind fun x => PMF.map (fun x_1 => (x.1, x_1)) (PMF.pure x.2)) = p := by
    intro α p
    have hfun : (fun x : α × PlainRealStateEq m =>
        PMF.map (fun x_1 => (x.1, x_1)) (PMF.pure x.2)) = PMF.pure := by
      funext ⟨_, _⟩; exact PMF.pure_map _ _
    rw [hfun, PMF.bind_pure]
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant stepU stepS PMF.pure
    (TaggedVerifyStateInv m) hpres (fun q (s : PlainRealStateEq m) hs => by
      dsimp only [stepU, stepS]
      rw [hpure _ _, PMF.pure_bind]
      exact hstepEq q s hs)
    (absorbAdversary C A Z κ z) st (hinitInv st hst)
  erw [PMF.pure_bind] at hsim
  exact hsim

/-- Honest-verifier computational profile (`(1 : Fin 2) ∉ C`) for `jucSigPlainProtocol m S`. -/
@[expose] def jucSigPlainHonestVerifierSource (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R where
  network := jucSigPlainNetPort m
  adversary A := SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A
  tester A C Z := (jucSigPlainSource m S control).tester A C Z ∧ (1 : Fin 2) ∉ C

/-- Non-necessity of unrestricted `EUFCMA`: whenever `S.EUFCMA` holds, `jucSigPlainProtocol m
(untaggedBypassSig m S)` still realizes `(fsig.multiSession (Fin m)).toProtocol` for all
honest-verifier tests (`jucSigPlainHonestVerifierSource m S control`), even though
`untaggedBypassSig m S` fails `EUFCMA` with probability `1` (`not_eufCma_untaggedBypassSig`). -/
theorem jucSigPlain_honestVerifier_emulatesOn_untaggedBypassSig (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control
      (jucSigPlainHonestVerifierSource m S control) (jucSigTarget m Q R)
      (jucSigPlainProtocol m (untaggedBypassSig m S)) (fsig.multiSession (Fin m)).toProtocol := by
  intro A hA
  obtain ⟨sim, hw⟩ := jucSigPlain_emulatesOn_admissible_of_eufcma m S hS control A hA
  refine ⟨sim, hw.eligible, fun C Z hZ => hw.carry C Z ⟨hZ.1, hZ.2.1⟩, fun C Z hZ => ?_⟩
  refine Game.Indistinguishable.trans (Close.of_eval_eq ?_) (hw.close C Z ⟨hZ.1, hZ.2.1⟩)
  intro κ z; exact eval_exec_jucSigPlain_untaggedBypassSig_eq m S A hZ.2.2 Z κ z

/-! ### 4. Parameterizable `< 1` and `= 1` UC separations (`dyadicBrokenSig`) -/

section DyadicPPT

private theorem computable_dyadicAccept (num : ℕ) :
    ComputableInPolyTime
      (fun xs : List Bool => decide (BitString.boundedBinaryValue num xs < num))
      encBits encBool := by
  have _ : ComputableInPolyTime (fun xs : List Bool => BitString.boundedBinaryValue num xs)
      encBits encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput (ComputableInPolyTime.const num)
      ComputableInPolyTime.id'
  realize_ppt

end DyadicPPT

/-- Exact dyadic-probability broken signature scheme `dyadicBrokenSig b num`: samples `b` fair
coins via `BitString.sampleList b` and breaks whenever the `b`-bit word decodes to `< num`, giving
exact `0`-query EUF-CMA success probability `(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)` (`< 1` for
any `0 < num < 2 ^ b`, `= 1` for `num = 2 ^ b`). -/
@[expose] noncomputable def dyadicBrokenSig (b num : ℕ) : WordSignatureScheme where
  keyGen _ := do
    let xs ← BitString.sampleList b
    let fl := decide (BitString.boundedBinaryValue num xs < num)
    return ([fl], [fl])
  sign sk _ := if sk == [true] then pure [] else pure [true]
  verify pk _ sig := if pk == [true] then true else decide (sig == [true])
  keyGen_ppt := by
    have _ : IsPPTOn encUnary encBits (fun _ : ℕ => BitString.sampleList b) :=
      isPPTOn_sampleList.preprocess (ComputableInPolyTime.const b)
    have _ := computable_dyadicAccept num
    realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign _ pk sk hkeys _ sig hsig := by
    supp_cases hkeys [BitString.sampleList] with ⟨xs, -, hpk⟩
    obtain ⟨hpk1, hsk1⟩ := hpk
    rw [hsk1] at hsig
    rw [hpk1]
    cases hfl : decide (BitString.boundedBinaryValue num xs < num)
    · simp only [hfl] at hsig ⊢
      change sig ∈ (if ([false] : List Bool) == [true] then (pure [] : ProbComp (List Bool)) else
        pure [true]).eval.support at hsig
      simp only [beq_iff_eq, List.cons.injEq, Bool.false_eq_true, and_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
      exact beq_iff_eq.mpr hsig
    · rfl

/-- Exact `0`-query EUF-CMA success probability of `dyadicBrokenSig b num` against
`fixedPairForger`: `((dyadicBrokenSig b num).eufCmaGame fixedPairForger κ).eval true` equals
`(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)`. -/
theorem succProbability_eufCmaGame_dyadicBrokenSig (b num κ : ℕ) :
    Game.succProbability (ProbComp.eval ((dyadicBrokenSig b num).eufCmaGame fixedPairForger κ)) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by
  have hev : ProbComp.eval ((dyadicBrokenSig b num).eufCmaGame fixedPairForger κ) =
      (BitString.uniformList b).map
        (fun xs => decide (BitString.boundedBinaryValue num xs < num)) := by
    simp [WordSignatureScheme.eufCmaGame, dyadicBrokenSig, fixedPairForger,
      BitString.eval_sampleList, PMF.map, Function.comp_def]
  have htrue : ((BitString.uniformList b).map
      (fun xs => decide (BitString.boundedBinaryValue num xs < num))) true =
      ((min (2 ^ b) num : ℕ) : ENNReal) / (2 ^ b : ℕ) := by
    have hcomp : (BitString.uniformList b).map
          (fun xs => decide (BitString.boundedBinaryValue num xs < num)) =
        ((BitString.uniformList b).map (BitString.boundedBinaryValue num)).map
          (fun v => decide (v < num)) := by rw [PMF.map_comp]; rfl
    rw [hcomp, BitString.uniformList_boundedBinaryValue num b, PMF.map_comp]
    have heq : ((fun v => decide (v < num)) ∘ fun i : Fin (2 ^ b) => min num i.val) =
        fun i : Fin (2 ^ b) => decide (i.val < num) := by funext i; simp [min_lt_iff]
    rw [heq]; exact uniformFin_decide_lt (2 ^ b) num
  simp [Game.succProbability, hev, htrue, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast,
    ENNReal.toNNReal_ofNat]

/-- Exact `0`-query EUF-CMA success probability of `dyadicBrokenSig b num` against
`tagForger j fixedPairForger`. -/
theorem succProbability_eufCmaGame_tagForger_dyadicBrokenSig {m : ℕ} (j : Fin m)
    (b num κ : ℕ) :
    Game.succProbability
        (ProbComp.eval ((dyadicBrokenSig b num).eufCmaGame (tagForger j fixedPairForger) κ)) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by
  have hsame : ProbComp.eval ((dyadicBrokenSig b num).eufCmaGame (tagForger j fixedPairForger) κ) =
      ProbComp.eval ((dyadicBrokenSig b num).eufCmaGame fixedPairForger κ) := by
    simp [WordSignatureScheme.eufCmaGame, dyadicBrokenSig, tagForger, fixedPairForger]
  rw [hsame, succProbability_eufCmaGame_dyadicBrokenSig]

/-- **Parameterizable `< 1` and `= 1` separation against arbitrary `Within`:** for any dyadic
broken scheme `dyadicBrokenSig b num` and any `Within` admitting
`⟨∅, jucPlainForgerEnv m j fixedPairForger, []⟩` at `(κ, r)`, every simulator `sim` fails
`Game.IndistinguishableWithin` whenever `ε κ r < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)`.
In particular, choosing `0 < num < 2 ^ b` yields strict `< 1` advantage separation. -/
theorem not_jucSigPlain_indistinguishableWithin_dyadic {m b num κ : ℕ} (j : Fin m)
    {Resource : Type*}
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (Within : ℕ → Resource →
      UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR →
      Prop)
    {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hadmit : Within κ r ⟨∅, jucPlainForgerEnv m j fixedPairForger, []⟩)
    (hlt : ε κ r < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (jucSigPlainProtocol m (dyadicBrokenSig b num)))
        (ucGame (fsig.multiSession (Fin m)).toProtocol sim) Within ε := by
  intro hind
  have hle := hind κ r ⟨∅, jucPlainForgerEnv m j fixedPairForger, []⟩ hadmit
  have heq := advantage_jucSigPlain_jucPlainForgerEnv m j (dyadicBrokenSig b num) sim
    fixedPairForger κ []
  rw [heq, succProbability_eufCmaGame_tagForger_dyadicBrokenSig] at hle
  exact not_lt_of_ge hle hlt

private theorem dyadic_dummy_eligible_and_fit (m : ℕ) [NeZero m] (j : Fin m) (b num : ℕ) :
    (jucSigPlainSource m (dyadicBrokenSig b num) (jucSigPlainNetPort m)).Eligible
      (jucSigPlainNetPort m) (dummyAdversary 2 _ _) ∧
      (jucSigPlainSource m (dyadicBrokenSig b num) (jucSigPlainNetPort m)).tester
        (dummyAdversary 2 _ _) ∅ (jucPlainForgerEnv m j fixedPairForger) := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary 2 (jucSigPlainNetPort m),
    steadyAdversaryAdmissible_dummy 2 (jucSigPlainNetPort m)⟩, ?_,
    jucPlainForgerEnv_protocolCap m j (dyadicBrokenSig b num) isOraclePPT_fixedPairForger⟩
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    (Machine.isReplyBounded_id (n := 2)
      (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)))

/-- Exact computational `PPTEnvBudget` separation for `dyadicBrokenSig b num` against a concrete
designated simulator (`ConcreteWitness` refutation), for any `b, num, κ, budget` admitting
`jucPlainForgerEnv m j fixedPairForger` with `ε κ budget < (min (2 ^ b) num : ℝ≥0) / 2 ^ b`. -/
theorem not_jucSigPlain_concreteWitness_ppt_dyadic (m : ℕ) [NeZero m] (j : Fin m)
    (b num κ : ℕ) (minCap₁ minCap₂ : ℕ → ℕ)
    (S : WordSignatureScheme)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (Φ : ℕ → PPTEnvBudget → PPTEnvBudget) (ε : ℕ → PPTEnvBudget → ℝ≥0)
    (budget : PPTEnvBudget)
    (hWithin : WithinPPTEnv (jucPartyPort m) (jucSigPlainNetPort m) κ budget
      (jucPlainForgerEnv m j fixedPairForger) (fun _ => pure []))
    (hmin : minCap₁ κ ≤ budget.replyCap)
    (hfit : (jucSigPlainSource m (dyadicBrokenSig b num) (jucSigPlainNetPort m)).tester
      (dummyAdversary 2 _ _) ∅ (jucPlainForgerEnv m j fixedPairForger))
    (hlt : ε κ budget < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0))
    (heqS : S = dyadicBrokenSig b num) :
    ¬ ConcreteWitness
        (ConcreteProfile.ofPPTBudget (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigPlainSource m S (jucSigPlainNetPort m)) minCap₁)
        (ConcreteProfile.ofPPTBudget (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigTarget m _ _) minCap₂)
        (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
        (dummyAdversary 2 _ _) sim Φ ε := by
  subst heqS; intro w
  have hle := w.bound κ budget ∅ (jucPlainForgerEnv m j fixedPairForger) (fun _ => pure [])
    ⟨hfit, hmin, hWithin⟩
  have hadv : Game.advantage
      (sampled (exec (jucSigPlainProtocol m (dyadicBrokenSig b num))
        (dummyAdversary 2 _ _) ∅ (jucPlainForgerEnv m j fixedPairForger)) (fun _ => pure []) κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
        (jucPlainForgerEnv m j fixedPairForger)) (fun _ => pure []) κ) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by
    simpa only [ucDummyGame, ucGame, sampled, ProbComp.eval_pure, PMF.pure_bind,
      succProbability_eufCmaGame_tagForger_dyadicBrokenSig] using
      advantage_jucSigPlain_jucPlainForgerEnv m j (dyadicBrokenSig b num) sim
        fixedPairForger κ []
  rw [hadv] at hle; exact not_lt_of_ge hle hlt

/-- **Parameterizable `< 1` and `= 1` computational `PPTEnvBudget` separation
(`ConcreteEmulates`):** no simulator achieves error `< (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)`
at `κ` against `jucSigPlainProtocol m (dyadicBrokenSig b num)` whenever `replyCap` accommodates
`jucPlainForgerEnv` (`minCap₁ κ ≤ replyCap` and `env`'s `WithinPPTEnv` holds at `queries ≥ 9`).
-/
theorem not_jucSigPlain_concreteEmulates_ppt_dyadic (m : ℕ) [NeZero m] (j : Fin m)
    (b num κ : ℕ) (minCap₁ minCap₂ : ℕ → ℕ)
    (Φ : ℕ → PPTEnvBudget → PPTEnvBudget) (ε : ℕ → PPTEnvBudget → ℝ≥0)
    (budget : PPTEnvBudget)
    (hWithin : WithinPPTEnv (jucPartyPort m) (jucSigPlainNetPort m) κ budget
      (jucPlainForgerEnv m j fixedPairForger) (fun _ => pure []))
    (hmin : minCap₁ κ ≤ budget.replyCap)
    (hlt : ε κ budget < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) :
    ¬ ConcreteEmulates
        (ConcreteProfile.ofPPTBudget (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigPlainSource m (dyadicBrokenSig b num) (jucSigPlainNetPort m)) minCap₁)
        (ConcreteProfile.ofPPTBudget (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigTarget m _ _) minCap₂)
        (jucSigPlainProtocol m (dyadicBrokenSig b num)) (fsig.multiSession (Fin m)).toProtocol
        Φ ε := by
  intro hemu
  obtain ⟨hel, hfit⟩ := dyadic_dummy_eligible_and_fit m j b num
  obtain ⟨sim, hw⟩ := hemu (dummyAdversary 2 _ _) hel
  exact not_jucSigPlain_concreteWitness_ppt_dyadic m j b num κ minCap₁ minCap₂
    (dyadicBrokenSig b num) sim Φ ε budget hWithin hmin hfit hlt rfl hw

/-- **Parameterizable `< 1` and `= 1` computational `RuntimeBudget` separation:** no simulator
achieves error `< (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)` at `(κ, budget)` against
`jucSigPlainProtocol m (dyadicBrokenSig b num)`. -/
theorem not_jucSigPlain_concreteEmulates_runtime_dyadic (m : ℕ) [NeZero m] (j : Fin m)
    (b num κ : ℕ) (minCap₁ minCap₂ : ℕ → ℕ)
    (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0)
    (budget : RuntimeBudget)
    (hWithin : WithinRuntime (jucPartyPort m) (jucSigPlainNetPort m) κ budget
      (jucPlainForgerEnv m j fixedPairForger) (fun _ => pure []))
    (hmin : minCap₁ κ ≤ budget.replyCap)
    (hlt : ε κ budget < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) :
    ¬ ConcreteEmulates
        (ConcreteProfile.ofRuntime (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigPlainSource m (dyadicBrokenSig b num) (jucSigPlainNetPort m)) minCap₁)
        (ConcreteProfile.ofRuntime (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigTarget m _ _) minCap₂)
        (jucSigPlainProtocol m (dyadicBrokenSig b num)) (fsig.multiSession (Fin m)).toProtocol
        Φ ε := by
  intro hemu
  obtain ⟨hel, hfit⟩ := dyadic_dummy_eligible_and_fit m j b num
  obtain ⟨sim, hw⟩ := hemu (dummyAdversary 2 _ _) hel
  have hle := hw.bound κ budget ∅ (jucPlainForgerEnv m j fixedPairForger) (fun _ => pure [])
    ⟨hfit, hmin, hWithin⟩
  have hadv : Game.advantage
      (sampled (exec (jucSigPlainProtocol m (dyadicBrokenSig b num))
        (dummyAdversary 2 _ _) ∅ (jucPlainForgerEnv m j fixedPairForger)) (fun _ => pure []) κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
        (jucPlainForgerEnv m j fixedPairForger)) (fun _ => pure []) κ) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by
    simpa only [ucDummyGame, ucGame, sampled, ProbComp.eval_pure, PMF.pure_bind,
      succProbability_eufCmaGame_tagForger_dyadicBrokenSig] using
      advantage_jucSigPlain_jucPlainForgerEnv m j (dyadicBrokenSig b num) sim
        fixedPairForger κ []
  rw [hadv] at hle; exact not_lt_of_ge hle hlt

/-- **Asymptotic UC separation:** for every `b` and every `0 < num`, `jucSigPlainProtocol m
(dyadicBrokenSig b num)` fails `Computational.EmulatesOn` against
`(fsig.multiSession (Fin m)).toProtocol` (since constant positive success probability
`(min (2 ^ b) num : ℝ≥0) / 2 ^ b > 0` is not negligible). -/
theorem not_jucSigPlain_emulatesOn_dyadic (m b num : ℕ) [NeZero m] (hpos : 0 < num) :
    ¬ Computational.EmulatesOn (jucPartyPort m) (jucSigPlainNetPort m)
        (jucSigPlainSource m (dyadicBrokenSig b num) (jucSigPlainNetPort m))
        (jucSigTarget m _ _)
        (jucSigPlainProtocol m (dyadicBrokenSig b num))
        (fsig.multiSession (Fin m)).toProtocol := by
  intro hemu
  have hneg := eufCmaOnTagged_of_jucSigPlain_emulatesOn m (dyadicBrokenSig b num) hemu
    0 fixedPairForger isOraclePPT_fixedPairForger
  have hc : ∀ κ, Game.succProbability (ProbComp.eval
      ((dyadicBrokenSig b num).eufCmaGame (tagForger (0 : Fin m) fixedPairForger) κ)) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) :=
    succProbability_eufCmaGame_tagForger_dyadicBrokenSig 0 b num
  have hconst : Negligible (fun _ : ℕ => (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) := by
    simpa only [hc] using hneg
  have hgt : 0 < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by positivity
  exact Cslib.Crypto.not_negligible_const (ne_of_gt hgt) hconst

end Cslib.Crypto.Protocols.UC
