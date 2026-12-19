/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Canonical Interactive Proofs and Argument Systems

This module provides the canonical interface for three-move public-coin interactive proofs
(`InteractiveProof`) and computationally restricted argument systems (`ArgumentSystem`) for a
binary relation `R : Stmt → Wit → Prop`, with all quantitative errors and distinguishing
advantages expressed in `ℝ≥0` via `Cslib.Crypto.Game.succProbability` and
`Cslib.Crypto.Game.advantage` (compare [BonehShoup2023], Section 19.4, and
[BellareGoldreich1992], Definition 3.1).

## Main definitions

* `Cslib.Crypto.Protocols.ZK.CommitState`: prover first-stage commitment paired with private state.
* `Cslib.Crypto.Protocols.ZK.Transcript`: three-move transcript `(commit, challenge, response)`.
* `Cslib.Crypto.Protocols.ZK.CheatingProver`: two-stage probabilistic cheating prover.
* `Cslib.Crypto.Protocols.ZK.InteractiveProof`: canonical public-coin interactive proof interface.
* `Cslib.Crypto.Protocols.ZK.ArgumentSystem`: interactive proof paired with prover admissibility.
* `InteractiveProof.Completeness`, `InteractiveProof.PerfectCompleteness`,
  `InteractiveProof.Soundness`, `InteractiveProof.KnowledgeSoundness`,
  `InteractiveProof.SpecialSoundness`, `InteractiveProof.KSpecialSoundness`,
  `InteractiveProof.HVZK`, `InteractiveProof.PerfectHVZK`: canonical security properties.
* `Cslib.Crypto.Protocols.SigmaProtocol.toInteractiveProof`: bridge lifting any `SigmaProtocol`
  into `ZK.InteractiveProof`.

## Main results

* `InteractiveProof.soundness_of_knowledgeSoundness`, `ArgumentSystem.completeness_of_perfect`,
  `ArgumentSystem.soundness_of_knowledgeSoundness`: canonical structural implications from
  knowledge soundness and perfect completeness.
* `InteractiveProof.kSpecialSoundness_implies_soundness`,
  `InteractiveProof.specialSoundness_implies_soundness`,
  `ArgumentSystem.kSpecialSoundness_implies_soundness`: `k`-special soundness over a finite
  uniform challenge space implies soundness error at most `(k - 1) / |Chal|` (and `1 / |Chal|` for
  `2`-special soundness).
* `SigmaProtocol.Complete.toInteractiveProof`, `SigmaProtocol.SpecialSoundness.toInteractiveProof`,
  `SigmaProtocol.SpecialSoundness.toInteractiveProof_soundness`,
  `SigmaProtocol.SpecialHVZK.toInteractiveProof`: complete, special-sound, and HVZK transport from
  `SigmaProtocol`.
* `Cslib.Crypto.Protocols.ZK.alwaysAcceptIP_soundness_advantage_one`: negative attack witness
  showing that an always-accepting verifier breaks soundness with exact advantage `1`.

## References

* [M. Bellare, O. Goldreich, *On Defining Proofs of Knowledge*][BellareGoldreich1992]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Core structures -/

/-- First-stage prover output pairing a commitment message with private prover state. -/
@[ext] structure CommitState (Commit State : Type) where
  /-- Commitment message sent to the verifier in the first move. -/
  msg : Commit
  /-- Private prover state retained for answering the verifier's challenge. -/
  state : State

/-- A three-move public-coin interactive proof transcript `(commit, challenge, response)`. -/
@[ext] structure Transcript (Commit Chal Resp : Type) where
  /-- Prover's first message (commitment). -/
  commit : Commit
  /-- Verifier's public-coin challenge. -/
  challenge : Chal
  /-- Prover's response to the challenge. -/
  response : Resp

/-- A two-stage probabilistic cheating prover against a three-move interactive proof. -/
structure CheatingProver (Stmt Commit Chal Resp : Type) where
  /-- Prover's private state between commitment and response. -/
  State : Type
  /-- First stage: commit to a first message and retain private state. -/
  commit : Stmt → PMF (CommitState Commit State)
  /-- Second stage: produce a response given the statement, private state, and challenge. -/
  respond : Stmt → State → Chal → PMF Resp

/-- Canonical three-move public-coin interactive proof system for a relation on `Stmt` and `Wit`. -/
structure InteractiveProof (Stmt Wit Commit Chal Resp : Type) where
  /-- Honest prover's private state between commitment and response. -/
  State : Type
  /-- Honest prover's first-stage commitment and private state distribution. -/
  commit : Stmt → Wit → PMF (CommitState Commit State)
  /-- Verifier's public-coin challenge distribution. -/
  challengeDist : PMF Chal
  /-- Honest prover's response distribution given statement, witness, state, and challenge. -/
  respond : Stmt → Wit → State → Chal → PMF Resp
  /-- Deterministic verifier decision on a statement and transcript. -/
  verify : Stmt → Transcript Commit Chal Resp → Bool

/-- A computationally restricted argument system: an interactive proof paired with an admissibility
predicate on cheating provers. -/
structure ArgumentSystem (Stmt Wit Commit Chal Resp : Type) where
  /-- Underlying public-coin interactive protocol. -/
  protocol : InteractiveProof Stmt Wit Commit Chal Resp
  /-- Class of admissible cheating provers against which soundness and extraction hold. -/
  Admissible : CheatingProver Stmt Commit Chal Resp → Prop

namespace InteractiveProof

variable {Stmt Wit Commit Chal Resp : Type} (P : InteractiveProof Stmt Wit Commit Chal Resp)

/-- Honest transcript distribution for statement `x` and witness `w`. -/
noncomputable def honestTranscript (x : Stmt) (w : Wit) : PMF (Transcript Commit Chal Resp) := do
  let cs ← P.commit x w
  let c ← P.challengeDist
  let z ← P.respond x w cs.state c
  return ⟨cs.msg, c, z⟩

/-- Honest acceptance game: run the honest prover on `(x, w)` and return the verifier's bit. -/
noncomputable def honestGame (x : Stmt) (w : Wit) : Game :=
  (P.honestTranscript x w).map (P.verify x)

/-- Soundness acceptance game: run cheating prover `A` on `x` against `P`'s verifier. -/
noncomputable def soundnessGame (A : CheatingProver Stmt Commit Chal Resp) (x : Stmt) : Game := do
  let cs ← A.commit x
  let c ← P.challengeDist
  let z ← A.respond x cs.state c
  return P.verify x ⟨cs.msg, c, z⟩

open Classical in
/-- Witness extraction game for relation `R` and explicit extractor `E` on prover `A` and
statement `x`: returns `true` iff `E A x` outputs `some w` satisfying `R x w`. -/
noncomputable def extractionGame (R : Stmt → Wit → Prop)
    (E : CheatingProver Stmt Commit Chal Resp → Stmt → PMF (Option Wit))
    (A : CheatingProver Stmt Commit Chal Resp) (x : Stmt) : Game :=
  (E A x).map fun ow =>
    match ow with
    | none => false
    | some w => decide (R x w)

/-! ### Canonical security definitions in `ℝ≥0` -/

/-- Completeness with error at most `δ : ℝ≥0`: on every valid pair `(x, w)`, the honest execution
deviates from certain acceptance by advantage at most `δ`. -/
def Completeness (R : Stmt → Wit → Prop) (δ : ℝ≥0) : Prop :=
  ∀ x w, R x w → Game.advantage (P.honestGame x w) (PMF.pure true) ≤ δ

/-- Perfect completeness: on every valid pair `(x, w)`, the honest execution always accepts. -/
def PerfectCompleteness (R : Stmt → Wit → Prop) : Prop :=
  ∀ x w, R x w → P.honestGame x w = PMF.pure true

/-- Soundness with error at most `ε : ℝ≥0`: for every cheating prover `A` and false statement `x`,
the verifier accepts with success probability at most `ε`. -/
def Soundness (R : Stmt → Wit → Prop) (ε : ℝ≥0) : Prop :=
  ∀ (A : CheatingProver Stmt Commit Chal Resp) (x : Stmt),
    (¬ ∃ w, R x w) → Game.succProbability (P.soundnessGame A x) ≤ ε

/-- Knowledge soundness with explicit extractor `E` and knowledge error `κ : ℝ≥0`: for every
prover `A` and statement `x`, the verifier's acceptance probability exceeds the extractor's witness
recovery probability by at most `κ`. Model boundary: `E` is an arbitrary `PMF`-valued extractor
without an explicit runtime bound (matching `SigmaProtocol.Basic`). -/
def KnowledgeSoundness (R : Stmt → Wit → Prop)
    (E : CheatingProver Stmt Commit Chal Resp → Stmt → PMF (Option Wit)) (κ : ℝ≥0) : Prop :=
  ∀ (A : CheatingProver Stmt Commit Chal Resp) (x : Stmt),
    Game.succProbability (P.soundnessGame A x) ≤
      Game.succProbability (extractionGame R E A x) + κ

/-- `2`-special soundness with explicit deterministic extractor `extract`: any two accepting
transcripts sharing commitment `t` with distinct challenges yield a witness for `x`. -/
def SpecialSoundness (R : Stmt → Wit → Prop)
    (extract : Stmt → Commit → Chal → Resp → Chal → Resp → Wit) : Prop :=
  ∀ x t c₁ z₁ c₂ z₂, c₁ ≠ c₂ →
    P.verify x ⟨t, c₁, z₁⟩ = true → P.verify x ⟨t, c₂, z₂⟩ = true →
      R x (extract x t c₁ z₁ c₂ z₂)

/-- `k`-special soundness with explicit deterministic extractor `extract`: any `k` accepting
transcripts sharing commitment `t` with pairwise distinct challenges yield a witness for `x`. -/
def KSpecialSoundness (k : ℕ) (R : Stmt → Wit → Prop)
    (extract : Stmt → Commit → (Fin k → Chal) → (Fin k → Resp) → Wit) : Prop :=
  ∀ x t (cs : Fin k → Chal) (zs : Fin k → Resp),
    Function.Injective cs → (∀ i, P.verify x ⟨t, cs i, zs i⟩ = true) →
      R x (extract x t cs zs)

/-- Honest-verifier zero knowledge with explicit simulator `sim` and distinguishing error at most
`ε : ℝ≥0`: every distinguisher `D` has `Game.advantage` at most `ε` between honest and simulated
transcripts on valid statement-witness pairs. -/
def HVZK (R : Stmt → Wit → Prop) (sim : Stmt → PMF (Transcript Commit Chal Resp))
    (ε : ℝ≥0) : Prop :=
  ∀ x w, R x w → ∀ (D : Stmt → Transcript Commit Chal Resp → Game),
    Game.advantage ((P.honestTranscript x w).bind (D x)) ((sim x).bind (D x)) ≤ ε

/-- Perfect honest-verifier zero knowledge: the explicit simulator `sim` reproduces the exact
honest transcript distribution on every valid statement-witness pair. -/
def PerfectHVZK (R : Stmt → Wit → Prop) (sim : Stmt → PMF (Transcript Commit Chal Resp)) : Prop :=
  ∀ x w, R x w → P.honestTranscript x w = sim x

/-- Lift an interactive proof to an argument system admitting all cheating provers. -/
def toArgumentSystem : ArgumentSystem Stmt Wit Commit Chal Resp where
  protocol := P
  Admissible := fun _ => True

variable {P}

/-- On any false statement `x` (`¬ ∃ w, R x w`), `extractionGame R E A x` has success probability
`0`. -/
private theorem succProbability_extractionGame_eq_zero {R : Stmt → Wit → Prop}
    (E : CheatingProver Stmt Commit Chal Resp → Stmt → PMF (Option Wit))
    (A : CheatingProver Stmt Commit Chal Resp) {x : Stmt} (hno : ¬ ∃ w, R x w) :
    Game.succProbability (extractionGame R E A x) = 0 := by
  classical
  have hzero : (extractionGame R E A x) true = 0 := by
    rw [extractionGame, PMF.map_apply, tsum_eq_zero_iff]
    intro ow
    cases ow with
    | none => simp only [Bool.true_eq_false, ↓reduceIte]
    | some w =>
      have hf : decide (R x w) = false := decide_eq_false fun hR => hno ⟨w, hR⟩
      simp only [hf, Bool.true_eq_false, ↓reduceIte]
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero]

/-- **Knowledge soundness implies soundness**: if an extractor `E` satisfies `KnowledgeSoundness R E
κ` (the hypothesis `hks` is definitionally `P.KnowledgeSoundness R E κ`), then `P` has soundness
error at most `κ` in `ℝ≥0`. -/
theorem soundness_of_knowledgeSoundness {R : Stmt → Wit → Prop}
    {E : CheatingProver Stmt Commit Chal Resp → Stmt → PMF (Option Wit)} {κ : ℝ≥0}
    (hks : ∀ (A : CheatingProver Stmt Commit Chal Resp) (x : Stmt),
      Game.succProbability (P.soundnessGame A x) ≤
        Game.succProbability (extractionGame R E A x) + κ) :
    P.Soundness R κ := by
  intro A x hno
  have h := hks A x
  rw [succProbability_extractionGame_eq_zero E A hno, zero_add] at h
  exact h

/-- Perfect completeness implies completeness with error `0`. -/
theorem PerfectCompleteness.completeness {R : Stmt → Wit → Prop} (h : P.PerfectCompleteness R) :
    P.Completeness R 0 := by
  intro x w hR
  rw [h x w hR, Game.advantage_self]

/-- Perfect HVZK implies HVZK with distinguishing error `0`. -/
theorem PerfectHVZK.hvzk {R : Stmt → Wit → Prop}
    {sim : Stmt → PMF (Transcript Commit Chal Resp)} (h : P.PerfectHVZK R sim) :
    P.HVZK R sim 0 := by
  intro x w hR D
  rw [h x w hR, Game.advantage_self]

/-- `2`-special soundness is an instance of `k`-special soundness at `k = 2`. -/
theorem SpecialSoundness.toKSpecialSoundness {R : Stmt → Wit → Prop}
    {extract : Stmt → Commit → Chal → Resp → Chal → Resp → Wit}
    (h : P.SpecialSoundness R extract) :
    P.KSpecialSoundness 2 R (fun x t cs zs => extract x t (cs 0) (zs 0) (cs 1) (zs 1)) := by
  intro x t cs zs hinj hacc
  exact h x t (cs 0) (zs 0) (cs 1) (zs 1)
    (fun heq => by exact absurd (hinj heq) (by decide))
    (hacc 0) (hacc 1)

/-- **`k`-special soundness implies soundness**: over a finite uniform challenge space `Chal`,
`k`-special soundness (`1 ≤ k`) bounds the soundness error in `ℝ≥0` by `(k - 1) / |Chal|`. -/
theorem kSpecialSoundness_implies_soundness [Fintype Chal] [Nonempty Chal]
    {k : ℕ} (hk : 1 ≤ k) {R : Stmt → Wit → Prop}
    {extract : Stmt → Commit → (Fin k → Chal) → (Fin k → Resp) → Wit}
    (huni : P.challengeDist = PMF.uniformOfFintype Chal)
    (hks : P.KSpecialSoundness k R extract) :
    P.Soundness R (((k - 1 : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) := by
  classical
  intro A x hno
  rw [← Game.advantage_pure_false, soundnessGame, huni]
  rw [← PMF.bind_const (A.commit x) (PMF.pure false)]
  refine Game.advantage_bind_le_nnreal (A.commit x) _ _ fun cs => ?_
  rw [Game.advantage_pure_false]
  let S : Finset Chal := Finset.univ.filter fun c => ∃ z : Resp, P.verify x ⟨cs.msg, c, z⟩ = true
  have hcard : S.card ≤ k - 1 := by
    by_contra hgt
    have hge : k ≤ S.card := by omega
    obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq hge
    let e : t ≃ Fin k := Finset.equivFinOfCardEq htcard
    let chalFn : Fin k → Chal := fun i => (e.symm i).val
    have hinj : Function.Injective chalFn := fun i j hij =>
      e.symm.injective (Subtype.ext hij)
    have hex : ∀ i : Fin k, ∃ z : Resp, P.verify x ⟨cs.msg, chalFn i, z⟩ = true := fun i =>
      (Finset.mem_filter.mp (ht (e.symm i).property)).2
    exact hno ⟨extract x cs.msg chalFn (fun i => Classical.choose (hex i)),
      hks x cs.msg chalFn (fun i => Classical.choose (hex i)) hinj
        (fun i => Classical.choose_spec (hex i))⟩
  have hbound : ((PMF.uniformOfFintype Chal).bind fun c =>
      (A.respond x cs.state c).bind fun z => PMF.pure (P.verify x ⟨cs.msg, c, z⟩)) true ≤
      (((((k - 1 : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.bind_apply, tsum_fintype]
    have hcard_ne : (Fintype.card Chal : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ c : Chal, (PMF.uniformOfFintype Chal) c *
            ((A.respond x cs.state c).bind fun z => PMF.pure (P.verify x ⟨cs.msg, c, z⟩)) true
        ≤ ∑ c : Chal, if c ∈ S then (Fintype.card Chal : ℝ≥0∞)⁻¹ else 0 := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [PMF.uniformOfFintype_apply]
          split_ifs with hc
          · simpa only [mul_one] using mul_le_mul_of_nonneg_left (PMF.coe_le_one _ true) zero_le
          · have hzero : ((A.respond x cs.state c).bind fun z =>
                PMF.pure (P.verify x ⟨cs.msg, c, z⟩)) true = 0 := by
              rw [PMF.bind_apply, tsum_eq_zero_iff]
              intro z
              have hf : P.verify x ⟨cs.msg, c, z⟩ = false :=
                Bool.eq_false_iff.mpr fun ht =>
                  hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, z, ht⟩)
              simp only [hf, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero]
            rw [hzero, mul_zero]
      _ = (S.card : ℝ≥0∞) * (Fintype.card Chal : ℝ≥0∞)⁻¹ := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k - 1 : ℕ) : ℝ≥0∞) * (Fintype.card Chal : ℝ≥0∞)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le
      _ = (((((k - 1 : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_div hcard_ne, ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv]
  have hcoe : ((((PMF.uniformOfFintype Chal).bind fun c =>
      (A.respond x cs.state c).bind fun z =>
        PMF.pure (P.verify x ⟨cs.msg, c, z⟩)) true).toNNReal : ℝ≥0∞) ≤
      (((((k - 1 : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  exact ENNReal.coe_le_coe.mp hcoe

/-- **`2`-special soundness implies soundness with error `1 / |Chal|`**: over a finite uniform
challenge space `Chal`, any `2`-special-sound interactive proof has soundness error at most
`(Fintype.card Chal : ℝ≥0)⁻¹`. -/
theorem specialSoundness_implies_soundness [Fintype Chal] [Nonempty Chal]
    {R : Stmt → Wit → Prop}
    {extract : Stmt → Commit → Chal → Resp → Chal → Resp → Wit}
    (huni : P.challengeDist = PMF.uniformOfFintype Chal)
    (hss : P.SpecialSoundness R extract) :
    P.Soundness R (Fintype.card Chal : ℝ≥0)⁻¹ := by
  have h := kSpecialSoundness_implies_soundness (hk := by decide) huni hss.toKSpecialSoundness
  have h1 : ((2 - 1 : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0) = (Fintype.card Chal : ℝ≥0)⁻¹ := by
    simp only [Nat.reduceSub, Nat.cast_one, one_div]
  rwa [h1] at h

end InteractiveProof

namespace ArgumentSystem

variable {Stmt Wit Commit Chal Resp : Type} (S : ArgumentSystem Stmt Wit Commit Chal Resp)

/-- Completeness of an argument system with error at most `δ : ℝ≥0`. -/
def Completeness (R : Stmt → Wit → Prop) (δ : ℝ≥0) : Prop :=
  S.protocol.Completeness R δ

/-- Computational soundness of an argument system against admissible cheating provers. -/
def Soundness (R : Stmt → Wit → Prop) (ε : ℝ≥0) : Prop :=
  ∀ A, S.Admissible A → ∀ x, (¬ ∃ w, R x w) →
    Game.succProbability (S.protocol.soundnessGame A x) ≤ ε

/-- Computational knowledge soundness of an argument system against admissible cheating provers.
Model boundary: `E` is an arbitrary `PMF`-valued extractor without an explicit runtime bound
(matching `SigmaProtocol.Basic`). -/
def KnowledgeSoundness (R : Stmt → Wit → Prop)
    (E : CheatingProver Stmt Commit Chal Resp → Stmt → PMF (Option Wit)) (κ : ℝ≥0) : Prop :=
  ∀ A, S.Admissible A → ∀ x,
    Game.succProbability (S.protocol.soundnessGame A x) ≤
      Game.succProbability (InteractiveProof.extractionGame R E A x) + κ

/-- Perfect completeness of `S.protocol` implies argument completeness with error `0`. -/
theorem completeness_of_perfect {S : ArgumentSystem Stmt Wit Commit Chal Resp}
    {R : Stmt → Wit → Prop} (h : S.protocol.PerfectCompleteness R) :
    S.Completeness R 0 :=
  h.completeness

/-- **Argument knowledge soundness implies argument soundness**: the hypothesis `hks` is
definitionally `S.KnowledgeSoundness R E κ`. -/
theorem soundness_of_knowledgeSoundness {S : ArgumentSystem Stmt Wit Commit Chal Resp}
    {R : Stmt → Wit → Prop}
    {E : CheatingProver Stmt Commit Chal Resp → Stmt → PMF (Option Wit)} {κ : ℝ≥0}
    (hks : ∀ A, S.Admissible A → ∀ x,
      Game.succProbability (S.protocol.soundnessGame A x) ≤
        Game.succProbability (InteractiveProof.extractionGame R E A x) + κ) :
    S.Soundness R κ := by
  intro A hA x hno
  have h := hks A hA x
  rw [InteractiveProof.succProbability_extractionGame_eq_zero E A hno, zero_add] at h
  exact h

/-- `k`-special soundness of `S.protocol` over finite uniform challenges implies computational
argument soundness with error `(k - 1) / |Chal|` for any admissibility class. -/
theorem kSpecialSoundness_implies_soundness [Fintype Chal] [Nonempty Chal]
    {S : ArgumentSystem Stmt Wit Commit Chal Resp} {k : ℕ} (hk : 1 ≤ k) {R : Stmt → Wit → Prop}
    {extract : Stmt → Commit → (Fin k → Chal) → (Fin k → Resp) → Wit}
    (huni : S.protocol.challengeDist = PMF.uniformOfFintype Chal)
    (hks : S.protocol.KSpecialSoundness k R extract) :
    S.Soundness R (((k - 1 : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) :=
  fun A _ x hno => InteractiveProof.kSpecialSoundness_implies_soundness hk huni hks A x hno

end ArgumentSystem

end Cslib.Crypto.Protocols.ZK

/-! ### Bridge from `SigmaProtocol` -/

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Cslib.Crypto Cslib.Crypto.Protocols.ZK Cslib.Probability
open scoped NNReal

variable {X Y T C Z : Type}

/-- Lift a `SigmaProtocol` over a finite nonempty challenge space `C` into a canonical
`ZK.InteractiveProof`. Statement and witness roles align with `fun y x => R x y`. -/
noncomputable def toInteractiveProof [Fintype C] [Nonempty C]
    (P : SigmaProtocol X Y T C Z) : InteractiveProof Y X T C Z where
  State := P.State
  commit y x := (P.commit x y).map fun ts => ⟨ts.1, ts.2⟩
  challengeDist := PMF.uniformOfFintype C
  respond y x st c := PMF.pure (P.respond x y st c)
  verify y tr := P.verify y tr.commit tr.challenge tr.response

/-- Verification of `P.toInteractiveProof` evaluates `P.verify`. -/
@[simp, scoped grind =]
theorem toInteractiveProof_verify [Fintype C] [Nonempty C]
    (P : SigmaProtocol X Y T C Z) (y : Y) (tr : Transcript T C Z) :
    P.toInteractiveProof.verify y tr = P.verify y tr.commit tr.challenge tr.response :=
  rfl

/-- The challenge distribution of `P.toInteractiveProof` is uniform on `C`. -/
@[simp, scoped grind =]
theorem toInteractiveProof_challengeDist [Fintype C] [Nonempty C]
    (P : SigmaProtocol X Y T C Z) :
    P.toInteractiveProof.challengeDist = PMF.uniformOfFintype C :=
  rfl

/-- The honest transcript law of `P.toInteractiveProof` matches `P.conversation`. -/
theorem toInteractiveProof_honestTranscript_eq_conversation [Fintype C] [Nonempty C]
    (P : SigmaProtocol X Y T C Z) (y : Y) (x : X) :
    P.toInteractiveProof.honestTranscript y x =
      (P.conversation x y).map fun (t, c, z) => ⟨t, c, z⟩ := by
  simp only [toInteractiveProof, InteractiveProof.honestTranscript, SigmaProtocol.conversation,
    pmf_norm]

/-- Complete `SigmaProtocol` lifts to perfect completeness of `P.toInteractiveProof`. -/
theorem Complete.toInteractiveProof [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop} (hcomp : P.Complete R) :
    P.toInteractiveProof.PerfectCompleteness (fun y x => R x y) := by
  intro y x hR
  rw [InteractiveProof.honestGame, toInteractiveProof_honestTranscript_eq_conversation,
    PMF.map_comp]
  have hfalse : ((P.conversation x y).map
      (P.toInteractiveProof.verify y ∘ fun (t, c, z) => ⟨t, c, z⟩)) false = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hf
    supp_cases hf with ⟨⟨t, c, z⟩, hconv, hval⟩
    have hacc := hcomp.accepts_of_mem_support_conversation hR hconv
    simp only [Function.comp_apply, toInteractiveProof_verify] at hval
    exact Bool.false_ne_true (hacc.symm.trans hval).symm
  have htrue : ((P.conversation x y).map
      (P.toInteractiveProof.verify y ∘ fun (t, c, z) => ⟨t, c, z⟩)) true = 1 := by
    have hsum := ((P.conversation x y).map
      (P.toInteractiveProof.verify y ∘ fun (t, c, z) => ⟨t, c, z⟩)).tsum_coe
    rw [tsum_bool, hfalse, zero_add] at hsum
    exact hsum
  ext b
  cases b
  · simp only [hfalse, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte]
  · simp only [htrue, PMF.pure_apply_self]

/-- Special soundness of a `SigmaProtocol` lifts to `2`-special soundness of
`P.toInteractiveProof`. -/
theorem SpecialSoundness.toInteractiveProof [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop}
    {extract : Y → T → C → Z → C → Z → X}
    (hss : P.SpecialSoundness R extract) :
    P.toInteractiveProof.SpecialSoundness (fun y x => R x y) extract := by
  intro y t c₁ z₁ c₂ z₂ hne h₁ h₂
  rw [toInteractiveProof_verify] at h₁ h₂
  exact hss y t c₁ z₁ c₂ z₂ hne h₁ h₂

/-- Special soundness of a `SigmaProtocol` yields soundness error `≤ 1 / |C|` in `ℝ≥0` for
`P.toInteractiveProof`. -/
theorem SpecialSoundness.toInteractiveProof_soundness [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop}
    {extract : Y → T → C → Z → C → Z → X}
    (hss : P.SpecialSoundness R extract) :
    P.toInteractiveProof.Soundness (fun y x => R x y) (Fintype.card C : ℝ≥0)⁻¹ :=
  InteractiveProof.specialSoundness_implies_soundness (toInteractiveProof_challengeDist P)
    hss.toInteractiveProof

/-- Special HVZK of a `SigmaProtocol` lifts to `PerfectHVZK` of `P.toInteractiveProof`. -/
theorem SpecialHVZK.toInteractiveProof [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop} {sim : Y → C → PMF (T × Z)}
    (hzk : P.SpecialHVZK R sim) :
    P.toInteractiveProof.PerfectHVZK (fun y x => R x y) (fun y => do
      let c ← PMF.uniformOfFintype C
      let tz ← sim y c
      return ⟨tz.1, c, tz.2⟩) := by
  intro y x hR
  rw [toInteractiveProof_honestTranscript_eq_conversation, hzk.conversation_eq hR]
  simp only [pmf_norm]

end Cslib.Crypto.Protocols.SigmaProtocol

/-! ### Non-vacuity and negative attack witnesses -/

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Simple nontrivial relation on `Bool`: `true` has witness `true` while `false` has no witness. -/
def bitWitnessRel (x w : Bool) : Prop :=
  x = true ∧ w = true

/-- Broken interactive proof whose verifier accepts every transcript unconditionally. -/
noncomputable def alwaysAcceptIP : InteractiveProof Bool Bool Unit Bool Bool where
  State := Unit
  commit _ _ := PMF.pure ⟨(), ()⟩
  challengeDist := PMF.uniformOfFintype Bool
  respond _ w _ _ := PMF.pure w
  verify _ _ := true

/-- Trivial cheating prover sending fixed dummy commitment and response. -/
noncomputable def dummyCheatingProver : CheatingProver Bool Unit Bool Bool where
  State := Unit
  commit _ := PMF.pure ⟨(), ()⟩
  respond _ _ _ := PMF.pure false

/-- **Negative attack witness**: an always-accepting verifier breaks soundness on the false
statement `false` (`¬ ∃ w, bitWitnessRel false w`) with exact advantage `1`. -/
theorem alwaysAcceptIP_soundness_advantage_one :
    (¬ ∃ w, bitWitnessRel false w) ∧
      Game.advantage (alwaysAcceptIP.soundnessGame dummyCheatingProver false)
        (PMF.pure false) = 1 := by
  refine ⟨fun ⟨_, h⟩ => Bool.false_ne_true h.1, ?_⟩
  have hgame : alwaysAcceptIP.soundnessGame dummyCheatingProver false = PMF.pure true := by
    simp only [InteractiveProof.soundnessGame, alwaysAcceptIP, dummyCheatingProver, pmf_norm,
      PMF.bind_const]
  rw [hgame, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

-- Non-vacuity and negative boundary witness: a concrete `Bool` interactive proof satisfies
-- `Completeness 0`, `KnowledgeSoundness 0`, `Soundness 0`, `ArgumentSystem` completeness/knowledge
-- soundness/soundness, and `HVZK 0` on `bitWitnessRel`, while `alwaysAcceptIP` fails `Soundness ε`
-- for every `ε < 1`.
private example {ε : ℝ≥0} (hε : ε < 1) :
    let ip : InteractiveProof Bool Bool Unit Bool Bool :=
      { State := Unit, commit := fun _ _ => PMF.pure ⟨(), ()⟩,
        challengeDist := PMF.uniformOfFintype Bool, respond := fun _ w _ _ => PMF.pure w,
        verify := fun x tr => x && tr.response }
    let sim : Bool → PMF (Transcript Unit Bool Bool) :=
      fun _ => (PMF.uniformOfFintype Bool).map fun c => ⟨(), c, true⟩
    let ext : CheatingProver Bool Unit Bool Bool → Bool → PMF (Option Bool) :=
      fun _ x => if x then PMF.pure (some true) else PMF.pure none
    (∃ w, bitWitnessRel true w) ∧ (¬ ∃ w, bitWitnessRel false w) ∧
      ip.toArgumentSystem.Completeness bitWitnessRel 0 ∧
      ip.KnowledgeSoundness bitWitnessRel ext 0 ∧ ip.Soundness bitWitnessRel 0 ∧
      ip.toArgumentSystem.Soundness bitWitnessRel 0 ∧ ip.HVZK bitWitnessRel sim 0 ∧
      ¬ alwaysAcceptIP.Soundness bitWitnessRel ε := by
  intro ip sim ext
  have hcomp : ip.PerfectCompleteness bitWitnessRel := by
    rintro x w ⟨rfl, rfl⟩
    simp only [InteractiveProof.honestGame, InteractiveProof.honestTranscript, ip,
      Bool.and_self, pmf_norm, PMF.bind_const]
  have hks : ip.KnowledgeSoundness bitWitnessRel ext 0 := by
    intro A x
    cases x with
    | false =>
      have hf : ip.soundnessGame A false = PMF.pure false := by
        simp only [InteractiveProof.soundnessGame, ip, Bool.false_and, pmf_norm, PMF.bind_const]
      rw [hf]
      simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toNNReal_zero, zero_le]
    | true =>
      have he : InteractiveProof.extractionGame bitWitnessRel ext A true = PMF.pure true := by
        classical
        simp only [InteractiveProof.extractionGame, ext, ↓reduceIte, PMF.pure_map]
        exact congrArg PMF.pure (decide_eq_true (⟨rfl, rfl⟩ : bitWitnessRel true true))
      rw [he, add_zero]
      simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
      exact Game.succProbability_le_one _
  have hzk : ip.PerfectHVZK bitWitnessRel sim := by
    rintro x w ⟨rfl, rfl⟩
    simp only [InteractiveProof.honestTranscript, ip, sim, pmf_norm]
    rfl
  refine ⟨⟨true, rfl, rfl⟩, fun ⟨_, h⟩ => Bool.false_ne_true h.1,
    ArgumentSystem.completeness_of_perfect hcomp, hks,
    InteractiveProof.soundness_of_knowledgeSoundness hks,
    ArgumentSystem.soundness_of_knowledgeSoundness (fun A _ x => hks A x), hzk.hvzk, fun hs => ?_⟩
  obtain ⟨hfalse, hadv⟩ := alwaysAcceptIP_soundness_advantage_one
  rw [Game.advantage_pure_false] at hadv
  exact not_le_of_gt hε (hadv ▸ hs dummyCheatingProver false hfalse)

end Cslib.Crypto.Protocols.ZK
