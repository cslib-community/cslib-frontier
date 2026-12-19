/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM
public import CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS

import Mathlib.Data.List.GetD

/-!
# Spartan+Spark Fiat–Shamir NIZK in the Two-Channel BCS Random-Oracle Model

This module compiles plain-model public-coin interactive proofs (`Cslib.Interactive`) into the
two-channel Ben-Sasson–Chiesa–Spooner (BCS) random-oracle framework
(`CslibFrontier.Crypto.Protocols.BCS.ROM`) and instantiates the compiler on PCS-compiled sparse
affine Spartan+Spark (`CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS`), motivated by Setty
([Setty2020], CRYPTO 2020; original formalization, no locally audited PDF theorem/section locators
are claimed — see `https://github.com/cslib-community/cslib-frontier/issues/13571`).

1. **Generic `Interactive.Spec` to `BCS.PublicCoinIOP` compiler**:
   * `RoundSym`, `SpecSym`, `unTagSym`, `ChallengeProj`, `ChallengeProjValid`, `PerChallengeLe`,
     `decodeTranscript`, `specToBCS`: embeds any public-coin `Interactive.Reduction` whose verifier
     samplers are uniform marginals of a finite challenge type `Chal` into a depth-`0`
     `BCS.PublicCoinIOP` (`s.length` rounds, one symbol per round).
   * `specToBCS_complete`, `specToBCS_rom_complete`: lifts `0`-error plain-model completeness
     (including randomized provers via support selection) to `BCS.IOPCompleteness` and exact
     `BCS.bcsHonestROMGame ... = PMF.pure true`.
   * `specToBCS_rbrKnowledgeSound`, `specToBCS_rom_knowledgeSound`,
     `specToBCS_rom_knowledgeSound_of_depthZero`, `specToBCS_rom_sound`: lifts
     `Interactive.Verifier.RbrKnowledgeSound` directly into
     `BCS.IOPDeterministicRoundByRoundKnowledgeSoundness`, inheriting adaptive straight-line
     zero-rewinding ROM knowledge soundness
     (`BCS.bcsROMKnowledgeSoundness_bound_of_prover_verifier`) and adaptive ROM soundness
     (`BCS.bcsROMSoundness_bound_of_prover_verifier`).
2. **PCS-compiled Spartan+Spark Fiat–Shamir NIZK in the two-channel BCS ROM**:
   * `spartanNIZKChal`, `spartanNIZKProj`, `spartanNIZKPerRoundError`, `spartanNIZKIOP`,
     `spartanNIZKExtract`: instantiates `specToBCS` on `spartanSparkPCS k addrEnc PCS randSampler`
     with uniform challenge space `Fin (max (s + 1) 3) → F`, exact round count
     `4 * s + 6 * k + 16`, and uniform per-round escape bound
     `2 * (2 ^ (s + 1) + 2 ^ k) / |F|`.
   * `spartanNIZK_complete_rom`, `spartanNIZK_knowledgeSound_rom`,
     `spartanNIZK_knowledgeSound_rom_of_depthZero`, `spartanNIZK_sound_rom`: end-to-end two-channel
     ROM completeness, straight-line knowledge soundness, and language soundness for sparse affine
     R1CS satisfiability.

## Scope and model boundary

* Straight-line ROM knowledge soundness (`spartanNIZK_knowledgeSound_rom`) and language soundness
  (`spartanNIZK_sound_rom`) hold for `spartanNIZKIOP` under `PCS.MultilinearExtractable extract`
  and `2 ^ k < ringChar F` with any injective symbol encoding
  (`Function.LeftInverse decSym encSym`).
* Because `PolyCommitScheme.MultilinearExtractable` implies `commitmentBinding_on_mle` and is
  mutually exclusive with `PolyCommitScheme.PerfectHiding` / non-trivial
  `PolyCommitScheme.StatHiding` (`δ < 1`) over any field `F`, `spartanNIZKIOP` proves ROM
  completeness and knowledge soundness rather than zero knowledge.
* ZK-blinded Spartan core HVZK and adaptive multi-theorem programmable-ROM zero knowledge live in
  `CslibFrontier.Crypto.Protocols.Spartan.ZKNIZK`; combining computational hiding with
  computational extractability and succinct hiding PCS evaluation openings into a single
  simultaneously sound and zero-knowledge NIZK, full multi-round BCS salt-based zero knowledge
  (`#6042`), and asymptotic PPT runtime certificates (`#5293`) remain follow-up work on `#13571`.

## Main definitions

* `Cslib.Crypto.Protocols.Spartan.RoundSym`, `.SpecSym`, `.unTagSym`, `.ChallengeProj`,
  `.ChallengeProjValid`, `.PerChallengeLe`, `.decodeTranscript`, `.specToBCS`.
* `Cslib.Crypto.Protocols.Spartan.spartanNIZKChal`, `.spartanNIZKProj`,
  `.spartanNIZKPerRoundError`, `.spartanNIZKIOP`, `.spartanNIZKExtract`.

## Main results

* `Cslib.Crypto.Protocols.Spartan.specToBCS_queries`, `.iopVerify_specToBCS`,
  `.specToBCS_complete`, `.specToBCS_rom_complete`, `.specToBCS_rbrKnowledgeSound`,
  `.specToBCS_rom_knowledgeSound`, `.specToBCS_rom_knowledgeSound_of_depthZero`,
  `.specToBCS_rom_sound`.
* `Cslib.Crypto.Protocols.Spartan.length_spartanSparkPCSSpec`, `.spartanNIZKProj_valid`,
  `.spartanNIZKPerRoundError_le`, `.spartanNIZK_complete_rom`,
  `.spartanNIZK_knowledgeSound_rom`, `.spartanNIZK_knowledgeSound_rom_of_depthZero`,
  `.spartanNIZK_sound_rom`.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
* E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*
  ([BenSassonChiesaSpooner2016]).
* A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems* ([FiatShamir1986]).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.BCS
open Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Generic `Interactive.Spec` to `BCS.PublicCoinIOP` Compiler -/

section SpecToBCS

/-- Prover payload carried in a single round of a compiled `Spec`: the prover's message in a
`.prover` round, or `Unit` in a `.verifier` round. -/
@[expose] def RoundSym : Round → Type
  | .prover M _ => M
  | .verifier _ => Unit

/-- Tagged oracle symbol alphabet for compiling a `Spec` to a depth-`0` `BCS.PublicCoinIOP`:
`some ⟨i, v⟩` carries round `i`'s payload `v : RoundSym (s.get i)`, and `none` serves as a
canonical default symbol without requiring `Inhabited` on round message types. -/
abbrev SpecSym (s : Spec) : Type :=
  Option (Σ i : Fin s.length, RoundSym (s.get i))

/-- Extract the round-`i` payload from a `SpecSym s`, returning `none` if untagged or mistagged. -/
@[expose] def unTagSym {s : Spec} (i : Fin s.length) : SpecSym s → Option (RoundSym (s.get i))
  | none => none
  | some ⟨j, v⟩ => if h : j = i then some (h ▸ v) else none

/-- Decoding a well-tagged symbol at its own round returns its payload. -/
@[simp, scoped grind =]
theorem unTagSym_some_self {s : Spec} (i : Fin s.length) (v : RoundSym (s.get i)) :
    unTagSym i (some ⟨i, v⟩) = some v := by
  simp [unTagSym]

/-- Decoding the default symbol `none` yields `none`. -/
@[simp, scoped grind =]
theorem unTagSym_none {s : Spec} (i : Fin s.length) :
    unTagSym i (none : SpecSym s) = none :=
  rfl

/-- Per-challenge projection maps from a uniform BCS challenge alphabet `Chal` into each verifier
round's challenge type in `s`. -/
abbrev ChallengeProj (Chal : Type) (s : Spec) : Type :=
  PerChallenge (fun C => Chal → C) s

/-- Every verifier round's sampler in `smp` equals the pushforward of `PMF.uniformOfFintype Chal`
along the corresponding projection in `proj`. -/
@[expose] def ChallengeProjValid (Chal : Type) [Fintype Chal] [Nonempty Chal] :
    (s : Spec) → PerChallenge ProbComp s → ChallengeProj Chal s → Prop
  | [], _, _ => True
  | .prover _ _ :: s, smp, proj => ChallengeProjValid Chal s smp proj
  | .verifier _ :: s, smp, proj =>
      ProbComp.eval smp.1 = (PMF.uniformOfFintype Chal).map proj.1 ∧
        ChallengeProjValid Chal s smp.2 proj.2

/-- `ChallengeProjValid` composes under `PerChallenge.append`. -/
theorem ChallengeProjValid.append {Chal : Type} [Fintype Chal] [Nonempty Chal]
    {s₁ s₂ : Spec} {smp₁ : PerChallenge ProbComp s₁} {smp₂ : PerChallenge ProbComp s₂}
    {proj₁ : ChallengeProj Chal s₁} {proj₂ : ChallengeProj Chal s₂}
    (h₁ : ChallengeProjValid Chal s₁ smp₁ proj₁)
    (h₂ : ChallengeProjValid Chal s₂ smp₂ proj₂) :
    ChallengeProjValid Chal (s₁ ++ s₂)
      (PerChallenge.append s₁ s₂ smp₁ smp₂) (PerChallenge.append s₁ s₂ proj₁ proj₂) := by
  induction s₁ with
  | nil => exact h₂
  | cons r s₁ ih =>
    cases r with
    | prover M I => exact ih h₁
    | verifier C => exact ⟨h₁.1, ih h₁.2⟩

/-- Every verifier round's per-round error in `ε` is at most `εMax`. -/
@[expose] def PerChallengeLe (εMax : ℝ≥0∞) :
    (s : Spec) → PerChallenge (fun _ => ℝ≥0∞) s → Prop
  | [], _ => True
  | .prover _ _ :: s, ε => PerChallengeLe εMax s ε
  | .verifier _ :: s, ε => ε.1 ≤ εMax ∧ PerChallengeLe εMax s ε.2

/-- `PerChallengeLe` composes under `PerChallenge.append`. -/
theorem PerChallengeLe.append {εMax : ℝ≥0∞} {s₁ s₂ : Spec}
    {ε₁ : PerChallenge (fun _ => ℝ≥0∞) s₁} {ε₂ : PerChallenge (fun _ => ℝ≥0∞) s₂}
    (h₁ : PerChallengeLe εMax s₁ ε₁) (h₂ : PerChallengeLe εMax s₂ ε₂) :
    PerChallengeLe εMax (s₁ ++ s₂) (PerChallenge.append s₁ s₂ ε₁ ε₂) := by
  induction s₁ with
  | nil => exact h₂
  | cons r s₁ ih =>
    cases r with
    | prover M I => exact ih h₁
    | verifier C => exact ⟨h₁.1, ih h₁.2⟩

/-- `PerChallengeLe` composes under `PerChallenge.iterate`. -/
theorem PerChallengeLe.iterate {εMax : ℝ≥0∞} {s : ℕ → Spec}
    {ε : (i : ℕ) → PerChallenge (fun _ => ℝ≥0∞) (s i)} {k : ℕ}
    (h : ∀ i < k, PerChallengeLe εMax (s i) (ε i)) :
    PerChallengeLe εMax (iterSpec s k) (PerChallenge.iterate ε k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).append (h k (Nat.lt_succ_self k))

private noncomputable def pickSupport {α : Type*} (p : PMF α) : α :=
  p.support_nonempty.choose

private lemma pickSupport_mem_support {α : Type*} (p : PMF α) :
    pickSupport p ∈ p.support :=
  p.support_nonempty.choose_spec

/-- Deterministically walk a plain-model `ProverStrategy` using `pickSupport` to obtain the
round-`j` prover payload given only the earlier challenges `prev : Fin j.val → Chal`. -/
private noncomputable def evalStrategyAt {Chal α : Type} :
    (s : Spec) → ChallengeProj Chal s →
      ProverStrategy (ProbOracleComp OracleSpec.empty) s α →
      (j : Fin s.length) → (Fin j.val → Chal) → RoundSym (s.get j)
  | [], _, _, j, _ => j.elim0
  | .prover _ _ :: _, _, st, ⟨0, _⟩, _ => (pickSupport (plainLaw st)).1
  | .prover _ _ :: s, proj, st, ⟨j + 1, hj⟩, prev =>
      evalStrategyAt s proj (pickSupport (plainLaw st)).2
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (fun i => prev i.succ)
  | .verifier _ :: _, _, _, ⟨0, _⟩, _ => ()
  | .verifier _ :: s, proj, st, ⟨j + 1, hj⟩, prev =>
      let c := proj.1 (prev ⟨0, Nat.zero_lt_succ j⟩)
      let st' := pickSupport (plainLaw (st c))
      evalStrategyAt s proj.2 st' ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (fun i => prev i.succ)

/-- Full transcript and result induced by deterministically walking `st` with `pickSupport` against
the projected challenge vector `chals`. -/
private noncomputable def strategyTranscript {Chal α : Type} :
    (s : Spec) → ChallengeProj Chal s →
      ProverStrategy (ProbOracleComp OracleSpec.empty) s α →
      (Fin s.length → Chal) → Transcript s × α
  | [], _, a, _ => ((), a)
  | .prover _ _ :: s, proj, st, chals =>
      let p := pickSupport (plainLaw st)
      let res := strategyTranscript s proj p.2 (fun i => chals i.succ)
      ((p.1, res.1), res.2)
  | .verifier _ :: s, proj, st, chals =>
      let c := proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩)
      let st' := pickSupport (plainLaw (st c))
      let res := strategyTranscript s proj.2 st' (fun i => chals i.succ)
      ((c, res.1), res.2)

private lemma strategyTranscript_mem_support {Chal α : Type} [Fintype Chal] [Nonempty Chal] :
    ∀ (s : Spec) (smp : PerChallenge ProbComp s) (proj : ChallengeProj Chal s),
      ChallengeProjValid Chal s smp proj →
      ∀ (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α) (chals : Fin s.length → Chal),
        strategyTranscript s proj st chals ∈ (plainLaw (runStrategy s smp st)).support
  | [], _, _, _, _, _ => by
      simp [strategyTranscript, runStrategy]
  | .prover _ _ :: s, smp, proj, hproj, st, chals => by
      simp only [strategyTranscript, runStrategy, plainLaw_bind, plainLaw_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      refine ⟨pickSupport (plainLaw st), pickSupport_mem_support (plainLaw st),
        strategyTranscript s proj (pickSupport (plainLaw st)).2 (fun i => chals i.succ),
        strategyTranscript_mem_support s smp proj hproj _ _, rfl⟩
  | .verifier _ :: s, smp, proj, hproj, st, chals => by
      simp only [strategyTranscript, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      have hc : proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩) ∈ (ProbComp.eval smp.1).support := by
        rw [hproj.1, PMF.mem_support_map_iff]
        exact ⟨chals ⟨0, Nat.zero_lt_succ _⟩,
          Probability.PMF.mem_support_uniformOfFintype _, rfl⟩
      refine ⟨proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩), hc,
        pickSupport (plainLaw (st (proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩)))),
        pickSupport_mem_support _,
        strategyTranscript s proj.2 _ (fun i => chals i.succ),
        strategyTranscript_mem_support s smp.2 proj.2 hproj.2 _ _, rfl⟩

/-- Decode a well-tagged per-round payload family `msgs` together with BCS challenges `chals` into
an `Interactive.Spec.Transcript s`. -/
@[expose] def decodeTranscript {Chal : Type} :
    (s : Spec) → ChallengeProj Chal s →
      ((i : Fin s.length) → Option (RoundSym (s.get i))) →
      (Fin s.length → Chal) → Option (Transcript s)
  | [], _, _, _ => some ()
  | .prover _ _ :: s, proj, msgs, chals =>
      match msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => none
      | some m =>
          (decodeTranscript s proj (fun i => msgs i.succ) (fun i => chals i.succ)).map
            fun τ => (m, τ)
  | .verifier _ :: s, proj, msgs, chals =>
      match msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => none
      | some () =>
          (decodeTranscript s proj.2 (fun i => msgs i.succ) (fun i => chals i.succ)).map
            fun τ => (proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩), τ)

private lemma decodeTranscript_evalStrategyAt {Chal α : Type} :
    ∀ (s : Spec) (proj : ChallengeProj Chal s)
      (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α) (chals : Fin s.length → Chal),
      decodeTranscript s proj
          (fun i => some (evalStrategyAt s proj st i (prefixChallenges chals i))) chals =
        some (strategyTranscript s proj st chals).1
  | [], _, _, _ => rfl
  | .prover _ _ :: s, proj, st, chals => by
      simp only [decodeTranscript, evalStrategyAt, strategyTranscript]
      have harg :
          (fun i : Fin s.length =>
            some (evalStrategyAt (.prover _ _ :: s) proj st i.succ
              (prefixChallenges chals i.succ))) =
          (fun i : Fin s.length =>
            some (evalStrategyAt s proj (pickSupport (plainLaw st)).2 i
              (prefixChallenges (fun k => chals k.succ) i))) := by
        funext ⟨j, hj⟩
        rfl
      rw [harg, decodeTranscript_evalStrategyAt s proj _ (fun i => chals i.succ)]
      rfl
  | .verifier _ :: s, proj, st, chals => by
      simp only [decodeTranscript, evalStrategyAt, strategyTranscript]
      have harg :
          (fun i : Fin s.length =>
            some (evalStrategyAt (.verifier _ :: s) proj st i.succ
              (prefixChallenges chals i.succ))) =
          (fun i : Fin s.length =>
            some (evalStrategyAt s proj.2
              (pickSupport (plainLaw (st (proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩)))))
              i (prefixChallenges (fun k => chals k.succ) i))) := by
        funext ⟨j, hj⟩
        rfl
      rw [harg, decodeTranscript_evalStrategyAt s proj.2 _ (fun i => chals i.succ)]
      rfl

/-- Compile any plain-model interactive proof `R : Reduction ... s Stmt Wit Unit Unit` together
with a uniform challenge projection `proj : ChallengeProj Chal s` into a depth-`0`
`BCS.PublicCoinIOP` with `s.length` rounds and alphabet `SpecSym s`. -/
noncomputable def specToBCS {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) :
    PublicCoinIOP s.length 0 Stmt Wit (SpecSym s) Chal where
  proveRound j x w prev _ :=
    some ⟨j, evalStrategyAt s proj (pickSupport (plainLaw (R.prover x w))) j prev⟩
  queries _ _ := List.ofFn fun j : Fin s.length => (j, 0)
  decide x chals ans :=
    match decodeTranscript s proj (fun i => unTagSym i (ans.getD i.val none)) chals with
    | none => false
    | some τ => (R.verifier.outputOn x τ).isSome

/-- Query list of `specToBCS R proj`: reads index `0` of every round's depth-`0` oracle table. -/
@[simp, scoped grind =]
theorem specToBCS_queries {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) (x : Stmt) (chals : Fin s.length → Chal) :
    (specToBCS R proj).queries x chals = List.ofFn fun j : Fin s.length => (j, 0) := by
  rfl

/-- Every query list of `specToBCS R proj` has exact length `s.length`. -/
@[scoped grind =]
theorem length_queries_specToBCS {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) (x : Stmt) (chals : Fin s.length → Chal) :
    ((specToBCS R proj).queries x chals).length = s.length := by
  simp [specToBCS_queries]

/-- Explicit characterization of `iopVerify` on `specToBCS R proj`: decodes all `s.length` round
symbols with `decodeTranscript` and checks `(R.verifier.outputOn x τ).isSome`. -/
theorem iopVerify_specToBCS {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) (x : Stmt) (chals : Fin s.length → Chal)
    (oracles : Fin s.length → OracleTable 0 (SpecSym s)) :
    iopVerify (specToBCS R proj) x chals oracles =
      match decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals with
      | none => false
      | some τ => (R.verifier.outputOn x τ).isSome := by
  simp only [iopVerify, iopAnswers, specToBCS]
  have hfn : (fun i : Fin s.length =>
      unTagSym i (((List.ofFn fun j : Fin s.length => (j, (0 : Fin (2 ^ 0)))).map
        fun p => oracles p.1 p.2).getD i.val none)) =
      fun i : Fin s.length => unTagSym i (oracles i 0) := by
    funext i
    have hlt : i.val < ((List.ofFn fun j : Fin s.length => (j, (0 : Fin (2 ^ 0)))).map
        fun p => oracles p.1 p.2).length := by simp
    rw [List.getD_eq_getElem _ _ hlt]
    simp
  rw [hfn]
  rfl

/-- **Completeness of `specToBCS`**: any `0`-error plain-model complete reduction with valid
uniform challenge projections compiles to a perfectly complete `BCS.PublicCoinIOP`. -/
theorem specToBCS_complete {s : Spec} {Stmt Wit Chal : Type} [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {proj : ChallengeProj Chal s}
    (hComp : R.Complete World.plain rel Accept 0)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj) :
    IOPCompleteness (specToBCS R proj) rel := by
  intro x w hrel chals
  rw [iopVerify_specToBCS]
  set res := strategyTranscript s proj (pickSupport (plainLaw (R.prover x w))) chals
  have hdec : decodeTranscript s proj
      (fun i => unTagSym i (iopProverOracles (specToBCS R proj) x w chals i 0)) chals =
      some res.1 := by
    simp only [iopProverOracles, specToBCS, unTagSym_some_self]
    exact decodeTranscript_evalStrategyAt s proj _ chals
  rw [hdec]
  change (R.verifier.outputOn x res.1).isSome = true
  have hmem_run :
      res ∈ (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)).support := by
    rw [plainLaw_bind, PMF.mem_support_bind_iff]
    exact ⟨pickSupport (plainLaw (R.prover x w)), pickSupport_mem_support _,
      strategyTranscript_mem_support s R.verifier.samplers proj hProj _ chals⟩
  have h0 := hComp x w hrel
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    nonpos_iff_eq_zero] at h0
  have hres : R.verifier.outputOn x res.1 = some res.2.1 := by
    by_contra hne
    have hle : (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)) res ≤ 0 := by
      rw [← h0, ← PMF.toOuterMeasure_apply_singleton]
      exact MeasureTheory.measure_mono fun y hy => by subst hy; exact fun h => hne h.1
    exact (PMF.mem_support_iff _ _).mp hmem_run (nonpos_iff_eq_zero.mp hle)
  simp [hres]

/-- **Perfect completeness in the lazy two-channel BCS ROM**: `specToBCS R proj` accepts every
valid statement-witness pair with probability `1` (`= PMF.pure true`). -/
theorem specToBCS_rom_complete {s : Spec} {Stmt Wit Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {proj : ChallengeProj Chal s}
    (hComp : R.Complete World.plain rel Accept 0)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (encSym : SpecSym s → List Bool) {x : Stmt} {w : Wit} (hrel : rel x w) (σ : ℕ) :
    bcsHonestROMGame (specToBCS R proj) encSym x w σ = PMF.pure true :=
  bcsHonestROMGame_eq_pure_true (specToBCS_complete hComp hProj) encSym hrel σ

/-! #### Round-by-round knowledge soundness bridge (`Spec` → `BCS`) -/

private def transcriptToPrefix : (s : Spec) → Transcript s → Prefix s
  | [], () => ()
  | _ :: s, (m, τ) => some (m, transcriptToPrefix s τ)

private lemma rbrFrom_not_wins_of_not_S :
    ∀ {s : Spec} {smp : PerChallenge ProbComp s} {ε : PerChallenge (fun _ => ℝ≥0∞) s}
      {S : Prefix s → Prop} {wins : Transcript s → Prop},
      RbrFrom s smp ε S wins → ∀ τ, ¬ S (transcriptToPrefix s τ) → ¬ wins τ
  | [], _, _, _, _, h, (), hS => h hS
  | .prover _ _ :: _, _, _, _, _, h, (m, τ), hS => rbrFrom_not_wins_of_not_S (h.2 m) τ hS
  | .verifier _ :: _, _, _, _, _, h, (c, τ), hS => rbrFrom_not_wins_of_not_S (h.2 c) τ hS

private def prefMsgs {s : Spec} {Chal : Type}
    (pref : List (OracleTable 0 (SpecSym s) × Chal)) (i : Fin s.length) :
    Option (RoundSym (s.get i)) :=
  match pref[i.val]? with
  | none => none
  | some (π, _) => unTagSym i (π 0)

private def prefChals {s : Spec} {Chal : Type}
    (pref : List (OracleTable 0 (SpecSym s) × Chal)) (i : Fin s.length) : Option Chal :=
  match pref[i.val]? with
  | none => none
  | some (_, c) => some c

private def decodePrefix {Chal : Type} :
    (s : Spec) → ChallengeProj Chal s →
      ℕ → ((i : Fin s.length) → Option (RoundSym (s.get i))) →
      (Fin s.length → Option Chal) → Option (Prefix s)
  | [], _, 0, _, _ => some ()
  | [], _, _ + 1, _, _ => none
  | _ :: _, _, 0, _, _ => some none
  | .prover _ _ :: s, proj, n + 1, msgs, chals =>
      match msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => none
      | some m =>
          (decodePrefix s proj n (fun i => msgs i.succ) (fun i => chals i.succ)).map
            fun p => some (m, p)
  | .verifier _ :: s, proj, n + 1, msgs, chals =>
      match msgs ⟨0, Nat.zero_lt_succ _⟩, chals ⟨0, Nat.zero_lt_succ _⟩ with
      | some (), some c =>
          (decodePrefix s proj.2 n (fun i => msgs i.succ) (fun i => chals i.succ)).map
            fun p => some (proj.1 c, p)
      | _, _ => none

private lemma decodePrefix_zero {Chal : Type} (s : Spec) (proj : ChallengeProj Chal s)
    (msgs : (i : Fin s.length) → Option (RoundSym (s.get i))) (chals : Fin s.length → Option Chal) :
    decodePrefix s proj 0 msgs chals = some (Prefix.empty s) := by
  cases s <;> rfl

private lemma decodePrefix_full {Chal : Type} :
    ∀ (s : Spec) (proj : ChallengeProj Chal s)
      (msgs : (i : Fin s.length) → Option (RoundSym (s.get i))) (chals : Fin s.length → Chal),
      decodePrefix s proj s.length msgs (fun i => some (chals i)) =
        (decodeTranscript s proj msgs chals).map (transcriptToPrefix s)
  | [], _, _, _ => rfl
  | .prover _ _ :: s, proj, msgs, chals => by
      simp only [List.length_cons, decodePrefix, decodeTranscript]
      cases msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => rfl
      | some m =>
        rw [decodePrefix_full s proj (fun i => msgs i.succ) (fun i => chals i.succ)]
        cases decodeTranscript s proj (fun i => msgs i.succ) (fun i => chals i.succ) <;> rfl
  | .verifier _ :: s, proj, msgs, chals => by
      simp only [List.length_cons, decodePrefix, decodeTranscript]
      cases msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => rfl
      | some u =>
        cases u
        rw [decodePrefix_full s proj.2 (fun i => msgs i.succ) (fun i => chals i.succ)]
        cases decodeTranscript s proj.2 (fun i => msgs i.succ) (fun i => chals i.succ) <;> rfl

private def isDoomedOpt {α : Type} (S : α → Prop) : Option α → Prop
  | none => True
  | some a => ¬ S a

private lemma isDoomedOpt_map {α β : Type} (f : α → β) (S : β → Prop) (o : Option α) :
    isDoomedOpt S (o.map f) = isDoomedOpt (fun a => S (f a)) o := by
  cases o <;> rfl

private lemma measure_le_of_doomed {α β : Type} {μ : PMF α} {S : β → Prop}
    {f : α → Option β} {ε : ℝ≥0∞} (h : ∀ c, isDoomedOpt S (f c)) :
    μ.toOuterMeasure {c | ¬ isDoomedOpt S (f c)} ≤ ε := by
  have hempty : {c | ¬ isDoomedOpt S (f c)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun c hc =>
    hc (h c)
  rw [hempty, MeasureTheory.measure_empty]
  exact zero_le

private lemma decodePrefix_escape_le {Chal : Type} [Fintype Chal] [Nonempty Chal] {εMax : ℝ≥0∞} :
    ∀ (s : Spec) (smp : PerChallenge ProbComp s) (proj : ChallengeProj Chal s)
      (ε : PerChallenge (fun _ => ℝ≥0∞) s) (S : Prefix s → Prop) (wins : Transcript s → Prop),
      ChallengeProjValid Chal s smp proj →
      PerChallengeLe εMax s ε →
      RbrFrom s smp ε S wins →
      ∀ (n : ℕ)
        (msgs₁ : (i : Fin s.length) → Option (RoundSym (s.get i)))
        (chals₁ : Fin s.length → Option Chal)
        (msgs₂ : (i : Fin s.length) → Option (RoundSym (s.get i)))
        (chals₂ : Chal → Fin s.length → Option Chal),
        (∀ i : Fin s.length, i.val < n → msgs₂ i = msgs₁ i ∧ ∀ c, chals₂ c i = chals₁ i) →
        (∀ i : Fin s.length, i.val = n → ∀ c, chals₂ c i = some c) →
        isDoomedOpt S (decodePrefix s proj n msgs₁ chals₁) →
        (PMF.uniformOfFintype Chal).toOuterMeasure
            {c | ¬ isDoomedOpt S (decodePrefix s proj (n + 1) msgs₂ (chals₂ c))} ≤ εMax
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [decodePrefix, isDoomedOpt]
  | .prover _ _ :: _, _, _, _, _, _, _, _, hrbr, 0, _, _, msgs₂, _, _, _, hdoomed => by
      simp only [decodePrefix, isDoomedOpt] at hdoomed
      cases hm : msgs₂ ⟨0, Nat.zero_lt_succ _⟩ with
      | none => exact measure_le_of_doomed (fun _ => by simp only [decodePrefix, hm, isDoomedOpt])
      | some m => exact measure_le_of_doomed (fun _ => by
          simpa only [decodePrefix, hm, decodePrefix_zero, Option.map_some, isDoomedOpt] using
            hrbr.1 hdoomed m)
  | .verifier _ :: s, _, proj, _, S, _, hproj, hle, hrbr, 0, _, _, msgs₂, chals₂, _, hAt,
      hdoomed => by
      simp only [decodePrefix, isDoomedOpt] at hdoomed
      cases hm : msgs₂ ⟨0, Nat.zero_lt_succ _⟩ with
      | none => exact measure_le_of_doomed (fun _ => by simp only [decodePrefix, hm, isDoomedOpt])
      | some u =>
        cases u
        have hch := hAt ⟨0, Nat.zero_lt_succ _⟩ rfl
        have hset :
            {c | ¬ isDoomedOpt S (decodePrefix (.verifier _ :: s) proj 1 msgs₂ (chals₂ c))} =
              proj.1 ⁻¹' {c | S (some (c, Prefix.empty s))} := Set.ext fun c => by
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, decodePrefix, hm, hch c,
            decodePrefix_zero, Option.map_some, isDoomedOpt, not_not]
        rw [hset, ← PMF.toOuterMeasure_map_apply, ← hproj.1]
        exact (hrbr.1 hdoomed).trans hle.1
  | .prover _ _ :: s, smp, proj, ε, S, wins, hproj, hle, hrbr, n + 1, msgs₁, chals₁, msgs₂, chals₂,
      hLt, hAt, hdoomed => by
      have h0 := (hLt ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ n)).1
      cases hm : msgs₁ ⟨0, Nat.zero_lt_succ _⟩ with
      | none =>
        exact measure_le_of_doomed (fun _ => by simp only [decodePrefix, h0, hm, isDoomedOpt])
      | some m =>
        simp only [decodePrefix, hm, h0, isDoomedOpt_map] at hdoomed ⊢
        exact decodePrefix_escape_le s smp proj ε (fun p => S (some (m, p))) (fun τ => wins (m, τ))
          hproj hle (hrbr.2 m) n (fun i => msgs₁ i.succ) (fun i => chals₁ i.succ)
          (fun i => msgs₂ i.succ) (fun c i => chals₂ c i.succ)
          (fun i hi => hLt i.succ (Nat.succ_lt_succ hi))
          (fun i hi => hAt i.succ (by simp [hi])) hdoomed
  | .verifier _ :: s, smp, proj, ε, S, wins, hproj, hle, hrbr, n + 1, msgs₁, chals₁, msgs₂, chals₂,
      hLt, hAt, hdoomed => by
      have h0 := hLt ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ n)
      cases hm : msgs₁ ⟨0, Nat.zero_lt_succ _⟩ with
      | none =>
        exact measure_le_of_doomed (fun _ => by simp only [decodePrefix, h0.1, hm, isDoomedOpt])
      | some u =>
        cases u
        cases hc0 : chals₁ ⟨0, Nat.zero_lt_succ _⟩ with
        | none => exact measure_le_of_doomed (fun c => by
            simp only [decodePrefix, h0.1, hm, h0.2 c, hc0, isDoomedOpt])
        | some c₀ =>
          simp only [decodePrefix, hm, hc0, h0.1, h0.2, isDoomedOpt_map] at hdoomed ⊢
          exact decodePrefix_escape_le s smp.2 proj.2 ε.2
            (fun p => S (some (proj.1 c₀, p))) (fun τ => wins (proj.1 c₀, τ))
            hproj.2 hle.2 (hrbr.2 (proj.1 c₀)) n (fun i => msgs₁ i.succ) (fun i => chals₁ i.succ)
            (fun i => msgs₂ i.succ) (fun c i => chals₂ c i.succ)
            (fun i hi => hLt i.succ (Nat.succ_lt_succ hi))
            (fun i hi => hAt i.succ (by simp [hi])) hdoomed

/-- **Round-by-round knowledge soundness bridge (`Spec` → `BCS`)**: lifts
`Interactive.Verifier.RbrKnowledgeSound` with uniform per-round error bound `εMax` and a compatible
oracle-table extractor `iopExtract` into `BCS.IOPDeterministicRoundByRoundKnowledgeSoundness` with
per-round challenge escape probability at most `εMax`. -/
theorem specToBCS_rbrKnowledgeSound {s : Spec} {Stmt Wit Chal : Type}
    [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {E : Stmt → Transcript s → Unit → Wit}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {proj : ChallengeProj Chal s} {εMax : ℝ≥0∞}
    (hRbr : R.verifier.RbrKnowledgeSound rel Accept E ε)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (hLe : PerChallengeLe εMax s ε)
    (iopExtract : Stmt → (Fin s.length → OracleTable 0 (SpecSym s)) → Wit)
    (hExtCompat : ∀ x (oracles : Fin s.length → OracleTable 0 (SpecSym s)) chals τ,
      decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals = some τ →
      iopExtract x oracles = E x τ ()) :
    ∃ (doomed : Stmt → List (OracleTable 0 (SpecSym s) × Chal) → Prop)
      (goodStep : Stmt → List (OracleTable 0 (SpecSym s) × Chal) →
        OracleTable 0 (SpecSym s) → Chal → Prop),
      IOPDeterministicRoundByRoundKnowledgeSoundness (specToBCS R proj) rel iopExtract doomed
        goodStep ∧
      ∀ x pref π, doomed x pref →
        (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ εMax := by
  obtain ⟨S, hinit, hround⟩ := hRbr
  let doomed : Stmt → List (OracleTable 0 (SpecSym s) × Chal) → Prop := fun x pref =>
    isDoomedOpt (S x) (decodePrefix s proj pref.length (prefMsgs pref) (prefChals pref))
  refine ⟨doomed, fun x pref π c => doomed x (pref ++ [(π, c)]),
    ⟨fun x => by simpa only [doomed, List.length_nil, decodePrefix_zero, isDoomedOpt] using hinit x,
      fun _ _ _ _ _ h => h, ?_⟩, ?_⟩
  · intro x oracles chals hdoomed hver
    rw [iopVerify_specToBCS] at hver
    cases hdec : decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals with
    | none => simp [hdec] at hver
    | some τ =>
      rw [hdec] at hver
      obtain ⟨u, hout⟩ := Option.isSome_iff_exists.mp hver
      have hmsgs : prefMsgs (List.ofFn fun j : Fin s.length => (oracles j, chals j)) =
          fun i => unTagSym i (oracles i 0) := funext fun i => by simp [prefMsgs]
      have hch : prefChals (List.ofFn fun j : Fin s.length => (oracles j, chals j)) =
          fun i => some (chals i) := funext fun i => by simp [prefChals]
      have hnotS : ¬ S x (transcriptToPrefix s τ) := by
        simpa only [doomed, List.length_ofFn, hmsgs, hch, decodePrefix_full, hdec,
          Option.map_some, isDoomedOpt] using hdoomed
      rw [hExtCompat x oracles chals τ hdec]
      by_contra hnotRel
      exact rbrFrom_not_wins_of_not_S (hround x) τ hnotS ⟨u, (), hout, trivial, hnotRel⟩
  · intro x pref π hdoomed
    let msgs₂ : (i : Fin s.length) → Option (RoundSym (s.get i)) :=
      fun i => if i.val < pref.length then prefMsgs pref i
        else if i.val = pref.length then unTagSym i (π 0) else none
    have hmsgs_const : ∀ c : Chal, prefMsgs (pref ++ [(π, c)]) = msgs₂ :=
      fun c => funext fun i => by
      dsimp only [msgs₂]
      split_ifs with hlt heq
      · simp [prefMsgs, List.getElem?_append_left hlt]
      · simp [prefMsgs, heq]
      · simp [prefMsgs, List.getElem?_eq_none (by simp; omega : (pref ++ [(π, c)]).length ≤ i.val)]
    have heq_set : {c : Chal | ¬ doomed x (pref ++ [(π, c)])} =
        {c : Chal | ¬ isDoomedOpt (S x)
          (decodePrefix s proj (pref.length + 1) msgs₂ (prefChals (pref ++ [(π, c)])))} :=
      Set.ext fun c => by
        simp only [Set.mem_ofPred_eq, doomed, List.length_append, List.length_singleton,
          hmsgs_const c]
    rw [heq_set]
    exact decodePrefix_escape_le s R.verifier.samplers proj ε (S x) _ hProj hLe (hround x)
      pref.length (prefMsgs pref) (prefChals pref) msgs₂ (fun c => prefChals (pref ++ [(π, c)]))
      (fun i hi =>
        ⟨by simp [msgs₂, hi], fun c => by simp [prefChals, List.getElem?_append_left hi]⟩)
      (fun i hi c => by simp [prefChals, hi]) hdoomed

/-- **Adaptive straight-line two-channel BCS ROM knowledge soundness** for `specToBCS R proj`:
directly invokes `BCS.bcsROMKnowledgeSoundness_bound_of_prover_verifier` with zero rewinding. -/
theorem specToBCS_rom_knowledgeSound {s : Spec} {Stmt Wit Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {E : Stmt → Transcript s → Unit → Wit}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {proj : ChallengeProj Chal s} {εMax : ℝ≥0∞}
    (hRbr : R.verifier.RbrKnowledgeSound rel Accept E ε)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (hLe : PerChallengeLe εMax s ε)
    {iopExtract : Stmt → (Fin s.length → OracleTable 0 (SpecSym s)) → Wit}
    (hExtCompat : ∀ x (oracles : Fin s.length → OracleTable 0 (SpecSym s)) chals τ,
      decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals = some τ →
      iopExtract x oracles = E x τ ())
    {encSym : SpecSym s → List Bool} {decSym : List Bool → SpecSym s}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof s.length (SpecSym s))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM (specToBCS R proj) encSym x prf) q_V) :
    bcsKnowledgeSoundnessGame (specToBCS R proj) rel iopExtract encSym decSym none P σ true ≤
      ((t_FS + s.length : ℕ) : ℝ≥0∞) *
          (εMax + ((t_FS + s.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + s.length * (t_FS + s.length) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  obtain ⟨doomed, goodStep, hks, hescape⟩ :=
    specToBCS_rbrKnowledgeSound hRbr hProj hLe iopExtract hExtCompat
  exact bcsROMKnowledgeSoundness_bound_of_prover_verifier hks hescape hdec none σ hMT hFS hV

private lemma specToBCS_mtCost_of_depthZero {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) (encSym : SpecSym s → List Bool)
    (x : Stmt) (prf : BCSProof s.length (SpecSym s))
    (hpath : ∀ op ∈ prf.openings, op.path.length = 0) :
    IsCostBounded bcsMTCost (bcsVerifyROM (specToBCS R proj) encSym x prf) s.length := by
  simpa only [Nat.zero_add, mul_one] using
    isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le (specToBCS R proj) encSym x prf
      (q_iop := s.length) (L_path := 0)
      (fun chals => (length_queries_specToBCS R proj x chals).le)
      (fun op hop => (hpath op hop).le)

/-- Specialization of `specToBCS_rom_knowledgeSound` for well-formed depth-`0` proofs (empty
Merkle authentication paths), automatically fixing the verifier Merkle query budget to
`q_V = s.length`. -/
theorem specToBCS_rom_knowledgeSound_of_depthZero {s : Spec} {Stmt Wit Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {E : Stmt → Transcript s → Unit → Wit}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {proj : ChallengeProj Chal s} {εMax : ℝ≥0∞}
    (hRbr : R.verifier.RbrKnowledgeSound rel Accept E ε)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (hLe : PerChallengeLe εMax s ε)
    {iopExtract : Stmt → (Fin s.length → OracleTable 0 (SpecSym s)) → Wit}
    (hExtCompat : ∀ x (oracles : Fin s.length → OracleTable 0 (SpecSym s)) chals τ,
      decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals = some τ →
      iopExtract x oracles = E x τ ())
    {encSym : SpecSym s → List Bool} {decSym : List Bool → SpecSym s}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof s.length (SpecSym s))}
    {t_MT t_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hpath : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length = 0) :
    bcsKnowledgeSoundnessGame (specToBCS R proj) rel iopExtract encSym decSym none P σ true ≤
      ((t_FS + s.length : ℕ) : ℝ≥0∞) *
          (εMax + ((t_FS + s.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + s.length : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + s.length) + s.length * (t_FS + s.length) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  specToBCS_rom_knowledgeSound hRbr hProj hLe hExtCompat hdec σ hMT hFS fun x prf hmem =>
    specToBCS_mtCost_of_depthZero R proj encSym x prf (hpath x prf hmem)

/-- **Adaptive two-channel BCS ROM soundness** for `specToBCS R proj` on the induced language
`{x | ∃ w, rel x w}` via `BCS.bcsROMSoundness_bound_of_prover_verifier`. -/
theorem specToBCS_rom_sound {s : Spec} {Stmt Wit Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {E : Stmt → Transcript s → Unit → Wit}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {proj : ChallengeProj Chal s} {εMax : ℝ≥0∞}
    (hRbr : R.verifier.RbrKnowledgeSound rel Accept E ε)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (hLe : PerChallengeLe εMax s ε)
    {iopExtract : Stmt → (Fin s.length → OracleTable 0 (SpecSym s)) → Wit}
    (hExtCompat : ∀ x (oracles : Fin s.length → OracleTable 0 (SpecSym s)) chals τ,
      decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals = some τ →
      iopExtract x oracles = E x τ ())
    {encSym : SpecSym s → List Bool} {decSym : List Bool → SpecSym s}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof s.length (SpecSym s))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM (specToBCS R proj) encSym x prf) q_V) :
    bcsSoundnessGame (specToBCS R proj) encSym {x | ∃ w, rel x w} P σ true ≤
      ((t_FS + s.length : ℕ) : ℝ≥0∞) *
          (εMax + ((t_FS + s.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + s.length * (t_FS + s.length) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  obtain ⟨doomed, goodStep, hks, hescape⟩ :=
    specToBCS_rbrKnowledgeSound hRbr hProj hLe iopExtract hExtCompat
  exact bcsROMSoundness_bound_of_prover_verifier hks.toRoundByRoundSoundness
    (fun x _ pref π hd => hescape x pref π hd.2) hdec none σ hMT hFS hV

end SpecToBCS

/-! ### Section 2: Spartan+Spark PCS Fiat–Shamir NIZK in the Two-Channel BCS ROM -/

section SpartanNIZK

variable {F Rand Commit Proof : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

/-- Uniform BCS challenge alphabet for PCS-compiled Spartan+Spark: vectors of length
`max (s + 1) 3` over `F`, realizing all verifier challenge types (`F^(s+1)`, `F^3`, `F^2`, `F`) as
exact uniform marginals. -/
abbrev spartanNIZKChal (F : Type) (s : ℕ) : Type :=
  Fin (max (s + 1) 3) → F

private def prefixEmb {m n : ℕ} (h : n ≤ m) : Fin n ↪ Fin m :=
  ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩, fun _ _ heq => Fin.ext (Fin.mk.inj heq)⟩

private def sumcheckChalProj (F : Type) [Semiring F] (s : ℕ) :
    (k : ℕ) → ChallengeProj (spartanNIZKChal F s) (iterSpec (fun _ => Sumcheck.roundSpec F) k)
  | 0 => ()
  | k + 1 =>
      PerChallenge.append _ _ (sumcheckChalProj F s k)
        ((fun c : spartanNIZKChal F s => c ⟨0, by omega⟩), ())

omit [DecidableEq F] in
private lemma sumcheckChalProj_valid (k : ℕ) :
    ChallengeProjValid (spartanNIZKChal F s)
      (iterSpec (fun _ => Sumcheck.roundSpec F) k)
      (Sumcheck.samplers F k) (sumcheckChalProj F s k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ih.append ?_
    refine ⟨?_, trivial⟩
    rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_pi_map_eval]

private def sparkChalProj (F : Type) [Semiring F] (s k : ℕ) :
    ChallengeProj (spartanNIZKChal F s) (sparkSpec F (s + 1) k) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _
      ((fun c : spartanNIZKChal F s => fun i : Fin 2 => c (prefixEmb (by omega) i)), ())
      (sumcheckChalProj F s k))
    ()

private lemma sparkChalProj_valid (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    ChallengeProjValid (spartanNIZKChal F s) (sparkSpec F (s + 1) k)
      (sparkVerifier (F := F) (s := s + 1) k addrEnc).samplers (sparkChalProj F s k) := by
  rw [sparkVerifier_samplers]
  refine (ChallengeProjValid.append ?_ (sumcheckChalProj_valid k)).append trivial
  refine ⟨?_, trivial⟩
  rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_pi_map_comp_embedding]

/-- Per-challenge projections from `spartanNIZKChal F s` onto every verifier round of
`spartanSparkPCSSpec F Commit Proof s k`. -/
def spartanNIZKProj (F Commit Proof : Type) [Semiring F] (s k : ℕ) :
    ChallengeProj (spartanNIZKChal F s) (spartanSparkPCSSpec F Commit Proof s k) :=
  PerChallenge.append (spartanSparkBodySpec F s k) (pcsOpeningTailSpec F Proof)
    (PerChallenge.append (spartanCoreSpec F (s + 1)) (evalSplitSpec F ++ sparkTripleSpec F s k)
      (PerChallenge.append _ _
        (PerChallenge.append _ _
          ((fun c : spartanNIZKChal F s => fun i : Fin (s + 1) => c (prefixEmb (by omega) i)), ())
          (sumcheckChalProj F s (s + 1)))
        (PerChallenge.append _ _
          ((fun c : spartanNIZKChal F s => fun i : Fin 3 => c (prefixEmb (by omega) i)), ())
          (sumcheckChalProj F s (s + 1))))
      (PerChallenge.append (evalSplitSpec F) (sparkTripleSpec F s k) ()
        (PerChallenge.append _ _ (sparkChalProj F s k)
          (PerChallenge.append _ _ (sparkChalProj F s k) (sparkChalProj F s k)))))
    ()

/-- Every verifier challenge sampler of `spartanSparkPCSVerifier` equals the exact uniform marginal
induced by `spartanNIZKProj`. -/
theorem spartanNIZKProj_valid (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof) :
    ChallengeProjValid (spartanNIZKChal F s) (spartanSparkPCSSpec F Commit Proof s k)
      (spartanSparkPCSVerifier k addrEnc PCS).samplers
      (spartanNIZKProj F Commit Proof s k) := by
  change ChallengeProjValid (spartanNIZKChal F s)
    (spartanSparkBodySpec F s k ++ pcsOpeningTailSpec F Proof)
    (spartanSparkPCSVerifier k addrEnc PCS).samplers
    (spartanNIZKProj F Commit Proof s k)
  rw [spartanSparkPCSVerifier, compileWitnessOracleVerifier_samplers, spartanSparkVerifier_samplers,
    spartanCoreVerifier_samplers]
  refine ChallengeProjValid.append ?_ (by trivial : ChallengeProjValid (spartanNIZKChal F s)
    (pcsOpeningTailSpec F Proof) () ())
  refine ChallengeProjValid.append ?_ ?_
  · refine ChallengeProjValid.append ?_ ?_
    · refine ChallengeProjValid.append ⟨?_, trivial⟩ (sumcheckChalProj_valid (s + 1))
      rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_pi_map_comp_embedding]
    · refine ChallengeProjValid.append ⟨?_, trivial⟩ (sumcheckChalProj_valid (s + 1))
      rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_pi_map_comp_embedding]
  · refine ChallengeProjValid.append (s₁ := evalSplitSpec F) trivial ?_
    have hsp := sparkChalProj_valid (F := F) (s := s) k addrEnc
    exact hsp.append (hsp.append hsp)

/-- Uniform per-round escape probability upper bound for PCS-compiled Spartan+Spark:
`2 * (2 ^ (s + 1) + 2 ^ k) / |F|`, dominating every sumcheck, fold, zero-check, and Spark
memory-check round. -/
@[expose] noncomputable def spartanNIZKPerRoundError (F : Type) [Fintype F] (s k : ℕ) : ℝ≥0∞ :=
  ((2 * (2 ^ (s + 1) + 2 ^ k) : ℕ) : ℝ≥0∞) / Fintype.card F

private lemma nat_le_spartanBound (s k : ℕ) :
    s + 1 ≤ 2 * (2 ^ (s + 1) + 2 ^ k) ∧ 3 ≤ 2 * (2 ^ (s + 1) + 2 ^ k) := by
  have h1 : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ (s + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le s))
  have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

omit [DecidableEq F] in
/-- Every per-challenge error in `spartanSparkPCSRbrError` is bounded above by
`spartanNIZKPerRoundError F s k`. -/
theorem spartanNIZKPerRoundError_le (k : ℕ) :
    PerChallengeLe (spartanNIZKPerRoundError F s k)
      (spartanSparkPCSSpec F Commit Proof s k)
      (spartanSparkPCSRbrError F Commit Proof s k) := by
  obtain ⟨hs, h3⟩ := nat_le_spartanBound s k
  have hdiv {m : ℕ} (hm : m ≤ 2 * (2 ^ (s + 1) + 2 ^ k)) :
      (m : ℝ≥0∞) / Fintype.card F ≤ spartanNIZKPerRoundError F s k := by
    unfold spartanNIZKPerRoundError
    gcongr
  have hspark : PerChallengeLe (spartanNIZKPerRoundError F s k)
      (sparkSpec F (s + 1) k) (sparkRbrError F (s + 1) k) := by
    unfold sparkRbrError
    refine (PerChallengeLe.append (s₁ := sparkMemSpec F (s + 1) k)
      ⟨(le_refl (spartanNIZKPerRoundError F s k)), trivial⟩ ?_).append trivial
    exact PerChallengeLe.iterate fun _ _ => ⟨by simpa only [Nat.cast_ofNat] using hdiv h3, trivial⟩
  change PerChallengeLe (spartanNIZKPerRoundError F s k)
    (spartanSparkBodySpec F s k ++ pcsOpeningTailSpec F Proof)
    (PerChallenge.append (spartanSparkBodySpec F s k) (pcsOpeningTailSpec F Proof)
      (spartanSparkRbrError F s k) ())
  refine PerChallengeLe.append ?_ (by trivial : PerChallengeLe (spartanNIZKPerRoundError F s k)
    (pcsOpeningTailSpec F Proof) ())
  unfold spartanSparkRbrError spartanCoreRbrError sparkTripleRbrError
  refine PerChallengeLe.append ?_ (PerChallengeLe.append (s₁ := evalSplitSpec F) trivial
    (hspark.append (hspark.append hspark)))
  refine PerChallengeLe.append ?_ ?_
  · refine PerChallengeLe.append (s₁ := tauSpec F (s + 1))
      ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hdiv hs, trivial⟩ ?_
    exact PerChallengeLe.iterate fun _ _ => ⟨by simpa only [Nat.cast_ofNat] using hdiv h3, trivial⟩
  · refine PerChallengeLe.append (s₁ := innerFoldSpec F)
      ⟨by simpa only [Nat.cast_one] using hdiv (by omega : 1 ≤ _), trivial⟩ ?_
    exact PerChallengeLe.iterate fun _ _ =>
      ⟨by simpa only [Nat.cast_ofNat] using hdiv (by omega : 2 ≤ _), trivial⟩

private lemma length_iterSpec_roundSpec (F : Type) [Semiring F] (n : ℕ) :
    (iterSpec (fun _ => Sumcheck.roundSpec F) n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [iterSpec, Sumcheck.roundSpec, ih]
    omega

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Exact round count of `spartanSparkPCSSpec F Commit Proof s k`: `4 * s + 6 * k + 16`. -/
theorem length_spartanSparkPCSSpec [Semiring F] (k : ℕ) :
    (spartanSparkPCSSpec F Commit Proof s k).length = 4 * s + 6 * k + 16 := by
  simp only [spartanSparkPCSSpec, pcsCompiledSpec, pcsOpeningTailSpec, spartanSparkBodySpec,
    spartanCoreSpec, tauSpec, sumcheckIterSpec, innerFoldSpec, evalSplitSpec, sparkTripleSpec,
    sparkSpec, sparkMemSpec, sparkSumcheckSpec, List.length_cons, List.length_append,
    List.length_nil, length_iterSpec_roundSpec]
  omega

/-- Two-channel BCS `PublicCoinIOP` obtained by compiling `spartanSparkPCS` with `specToBCS`. -/
@[expose] noncomputable def spartanNIZKIOP (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    PublicCoinIOP (spartanSparkPCSSpec F Commit Proof s k).length 0
      (SparseAffineInstance F s k) ((Fin s → Bool) → F)
      (SpecSym (spartanSparkPCSSpec F Commit Proof s k)) (spartanNIZKChal F s) :=
  specToBCS (spartanSparkPCS k addrEnc PCS randSampler) (spartanNIZKProj F Commit Proof s k)

/-- Straight-line BCS IOP witness extractor for `spartanNIZKIOP`: decodes the Round-0 witness
commitment from oracle `0` and applies the multilinear PCS extractor `extract` (defaulting to the
zero witness if Round 0 is untagged or mistagged). -/
@[expose] def spartanNIZKExtract {k : ℕ} (extract : Commit → (Fin s → Bool) → F) :
    SparseAffineInstance F s k →
      (Fin (spartanSparkPCSSpec F Commit Proof s k).length →
        OracleTable 0 (SpecSym (spartanSparkPCSSpec F Commit Proof s k))) →
      ((Fin s → Bool) → F) :=
  fun _ oracles =>
    match unTagSym (s := spartanSparkPCSSpec F Commit Proof s k)
        ⟨0, Nat.zero_lt_succ _⟩ (oracles ⟨0, Nat.zero_lt_succ _⟩ 0) with
    | some comm => extract comm
    | none => fun _ => 0

omit [Fintype F] [DecidableEq F] in
private lemma spartanNIZKExtract_compat {k : ℕ} (extract : Commit → (Fin s → Bool) → F)
    (x : SparseAffineInstance F s k)
    (oracles : Fin (spartanSparkPCSSpec F Commit Proof s k).length →
      OracleTable 0 (SpecSym (spartanSparkPCSSpec F Commit Proof s k)))
    (chals : Fin (spartanSparkPCSSpec F Commit Proof s k).length → spartanNIZKChal F s)
    (τ : Transcript (spartanSparkPCSSpec F Commit Proof s k))
    (hdec : decodeTranscript (spartanSparkPCSSpec F Commit Proof s k)
      (spartanNIZKProj F Commit Proof s k) (fun i => unTagSym i (oracles i 0)) chals = some τ) :
    spartanNIZKExtract (F := F) (Commit := Commit) (Proof := Proof) (s := s) (k := k)
        extract x oracles =
      spartanSparkPCSExtractor extract x τ () := by
  simp only [spartanNIZKExtract, spartanSparkPCSExtractor]
  unfold spartanSparkPCSSpec pcsCompiledSpec at hdec ⊢
  simp only [decodeTranscript] at hdec
  cases h0 : unTagSym
      (s := .prover Commit (OracleInterface.full Commit) ::
        (spartanSparkBodySpec F s k ++ pcsOpeningTailSpec F Proof))
      ⟨0, Nat.zero_lt_succ _⟩ (oracles ⟨0, Nat.zero_lt_succ _⟩ 0) with
  | none =>
    rw [h0] at hdec
    simp at hdec
  | some comm =>
    rw [h0] at hdec
    obtain ⟨τBody, _, hpair⟩ := Option.map_eq_some_iff.mp hdec
    subst hpair
    rfl

/-- **Perfect completeness of the Spartan+Spark PCS Fiat–Shamir NIZK in the lazy two-channel BCS
ROM**: every satisfying sparse affine R1CS instance-witness pair `(x, w)` is accepted with
probability `1` (`= PMF.pure true`). -/
theorem spartanNIZK_complete_rom (k : ℕ) [DecidableEq (SparseAffineInstance F s k)]
    (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    (hEval : ∀ p r, PCS.eval p r = MvPolynomial.eval r p)
    (hComp : PCS.EvalComplete)
    (hValid : ∀ w : (Fin s → Bool) → F, PCS.ValidPoly (multilinearExtension w))
    (encSym : SpecSym (spartanSparkPCSSpec F Commit Proof s k) → List Bool)
    {x : SparseAffineInstance F s k} {w : (Fin s → Bool) → F} (hsat : x.Sat w) (σ : ℕ) :
    bcsHonestROMGame (spartanNIZKIOP k addrEnc PCS randSampler) encSym x w σ = PMF.pure true := by
  have hv : (spartanSparkPCS k addrEnc PCS randSampler).verifier =
      spartanSparkPCSVerifier k addrEnc PCS :=
    compileWitnessOracleReduction_verifier (spartanSparkIOP k addrEnc) PCS randSampler
  exact specToBCS_rom_complete
    (spartanSparkPCS_complete k addrEnc PCS randSampler hEval hComp hValid)
    (hv.symm ▸ spartanNIZKProj_valid k addrEnc PCS) encSym hsat σ

private lemma spartanNIZK_rbrKnowledgeSound (k : ℕ)
    (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F) :
    ∃ (doomed : SparseAffineInstance F s k →
        List (OracleTable 0 (SpecSym (spartanSparkPCSSpec F Commit Proof s k)) ×
          spartanNIZKChal F s) → Prop)
      (goodStep : SparseAffineInstance F s k →
        List (OracleTable 0 (SpecSym (spartanSparkPCSSpec F Commit Proof s k)) ×
          spartanNIZKChal F s) →
        OracleTable 0 (SpecSym (spartanSparkPCSSpec F Commit Proof s k)) →
        spartanNIZKChal F s → Prop),
      IOPDeterministicRoundByRoundKnowledgeSoundness
          (spartanNIZKIOP k addrEnc PCS randSampler) SparseAffineInstance.Sat
          (spartanNIZKExtract extract) doomed goodStep ∧
        ∀ x pref π, doomed x pref →
          (PMF.uniformOfFintype (spartanNIZKChal F s)).toOuterMeasure
            {c | ¬ goodStep x pref π c} ≤ spartanNIZKPerRoundError F s k := by
  have hv : (spartanSparkPCS k addrEnc PCS randSampler).verifier =
      spartanSparkPCSVerifier k addrEnc PCS :=
    compileWitnessOracleReduction_verifier (spartanSparkIOP k addrEnc) PCS randSampler
  exact specToBCS_rbrKnowledgeSound
    (R := spartanSparkPCS k addrEnc PCS randSampler)
    (proj := spartanNIZKProj F Commit Proof s k)
    (hv.symm ▸ spartanSparkPCS_rbrKnowledgeSound k addrEnc PCS hExt hk)
    (hv.symm ▸ spartanNIZKProj_valid k addrEnc PCS)
    (spartanNIZKPerRoundError_le (F := F) (Commit := Commit) (Proof := Proof) (s := s) k)
    (spartanNIZKExtract extract) (spartanNIZKExtract_compat extract)

/-- **Adaptive straight-line zero-rewinding ROM knowledge soundness of the Spartan+Spark PCS
Fiat–Shamir NIZK**: under `PCS.MultilinearExtractable extract` and `2 ^ k < ringChar F`, any
adaptive cheating prover `P` making at most `t_MT` Merkle hash queries and `t_FS` Fiat–Shamir
queries (with verifier Merkle cost `≤ q_V` on `P.support`) fails straight-line witness extraction on
an accepted proof with probability at most
`(t_FS + r) * (ε_rbr + (t_FS + r) / |F|^(max (s+1) 3)) +`
`(t_MT + q_V) * ((3*(t_MT + q_V) + r*(t_FS + r)) / 2^σ)`,
where `r = 4 * s + 6 * k + 16` and `ε_rbr = 2 * (2 ^ (s + 1) + 2 ^ k) / |F|`. -/
theorem spartanNIZK_knowledgeSound_rom (k : ℕ) [DecidableEq (SparseAffineInstance F s k)]
    (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F)
    {encSym : SpecSym (spartanSparkPCSSpec F Commit Proof s k) → List Bool}
    {decSym : List Bool → SpecSym (spartanSparkPCSSpec F Commit Proof s k)}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (SparseAffineInstance F s k) (spartanNIZKChal F s))
      (SparseAffineInstance F s k ×
        BCSProof (spartanSparkPCSSpec F Commit Proof s k).length
          (SpecSym (spartanSparkPCSSpec F Commit Proof s k)))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (spartanNIZKIOP k addrEnc PCS randSampler) encSym x prf) q_V) :
    bcsKnowledgeSoundnessGame (spartanNIZKIOP k addrEnc PCS randSampler)
        SparseAffineInstance.Sat (spartanNIZKExtract extract) encSym decSym none P σ true ≤
      ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
          (spartanNIZKPerRoundError F s k +
            ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (spartanNIZKChal F s))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) +
              (4 * s + 6 * k + 16) * (t_FS + (4 * s + 6 * k + 16)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  obtain ⟨doomed, goodStep, hks, hescape⟩ :=
    spartanNIZK_rbrKnowledgeSound k addrEnc PCS randSampler hExt hk
  simpa only [length_spartanSparkPCSSpec] using
    bcsROMKnowledgeSoundness_bound_of_prover_verifier hks hescape hdec none σ hMT hFS hV

/-- Specialization of `spartanNIZK_knowledgeSound_rom` for well-formed depth-`0` BCS proofs
(empty authentication paths), fixing `q_V = 4 * s + 6 * k + 16`. -/
theorem spartanNIZK_knowledgeSound_rom_of_depthZero (k : ℕ)
    [DecidableEq (SparseAffineInstance F s k)]
    (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F)
    {encSym : SpecSym (spartanSparkPCSSpec F Commit Proof s k) → List Bool}
    {decSym : List Bool → SpecSym (spartanSparkPCSSpec F Commit Proof s k)}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (SparseAffineInstance F s k) (spartanNIZKChal F s))
      (SparseAffineInstance F s k ×
        BCSProof (spartanSparkPCSSpec F Commit Proof s k).length
          (SpecSym (spartanSparkPCSSpec F Commit Proof s k)))}
    {t_MT t_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hpath : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length = 0) :
    bcsKnowledgeSoundnessGame (spartanNIZKIOP k addrEnc PCS randSampler)
        SparseAffineInstance.Sat (spartanNIZKExtract extract) encSym decSym none P σ true ≤
      ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
          (spartanNIZKPerRoundError F s k +
            ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (spartanNIZKChal F s))) +
        ((t_MT + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + (4 * s + 6 * k + 16)) +
              (4 * s + 6 * k + 16) * (t_FS + (4 * s + 6 * k + 16)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  spartanNIZK_knowledgeSound_rom k addrEnc PCS randSampler hExt hk hdec σ hMT hFS fun x prf hm =>
    length_spartanSparkPCSSpec (F := F) (Commit := Commit) (Proof := Proof) (s := s) k ▸
      specToBCS_mtCost_of_depthZero (spartanSparkPCS k addrEnc PCS randSampler)
        (spartanNIZKProj F Commit Proof s k) encSym x prf (hpath x prf hm)

/-- **Adaptive two-channel BCS ROM soundness of the Spartan+Spark PCS Fiat–Shamir NIZK** on the
language `{x | ∃ w, x.Sat w}` of satisfiable sparse affine R1CS instances. -/
theorem spartanNIZK_sound_rom (k : ℕ) [DecidableEq (SparseAffineInstance F s k)]
    (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F)
    {encSym : SpecSym (spartanSparkPCSSpec F Commit Proof s k) → List Bool}
    {decSym : List Bool → SpecSym (spartanSparkPCSSpec F Commit Proof s k)}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (SparseAffineInstance F s k) (spartanNIZKChal F s))
      (SparseAffineInstance F s k ×
        BCSProof (spartanSparkPCSSpec F Commit Proof s k).length
          (SpecSym (spartanSparkPCSSpec F Commit Proof s k)))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (spartanNIZKIOP k addrEnc PCS randSampler) encSym x prf) q_V) :
    bcsSoundnessGame (spartanNIZKIOP k addrEnc PCS randSampler) encSym
        {x | ∃ w, x.Sat w} P σ true ≤
      ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
          (spartanNIZKPerRoundError F s k +
            ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (spartanNIZKChal F s))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) +
              (4 * s + 6 * k + 16) * (t_FS + (4 * s + 6 * k + 16)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  obtain ⟨doomed, goodStep, hks, hescape⟩ :=
    spartanNIZK_rbrKnowledgeSound k addrEnc PCS randSampler hExt hk
  simpa only [length_spartanSparkPCSSpec] using
    bcsROMSoundness_bound_of_prover_verifier hks.toRoundByRoundSoundness
      (fun x _ pref π hd => hescape x pref π hd.2) hdec none σ hMT hFS hV

end SpartanNIZK

end Cslib.Crypto.Protocols.Spartan
