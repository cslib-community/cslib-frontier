/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.ZK.InteractiveProof
public import CslibFrontier.Crypto.Protocols.NovaFolding
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Canonical Folding Schemes and IVC Accumulation (`Folding`)

Canonical Non-Interactive / Public-Coin Folding Scheme (`FoldingScheme`) hub built atop
`Cslib.Crypto.Protocols.ZK.InteractiveProof`, with completeness (`FoldingComplete`), `k`-special
soundness (`FoldingSpecialSoundness`), knowledge soundness (`FoldingKnowledgeSoundness`) in `ℝ≥0`
via `Cslib.Crypto.Game.succProbability`, and inductive `n`-step IVC accumulation (`ivcAccumulate`,
`ivcVerifierFold`, `ivcAccumulate_invariant`) ([KothapalliSettyTzialla2022]; [Valiant2008]).

## Main definitions & results

* `FoldedPair`, `WitnessPair`, `FoldingScheme`, `Accumulator`, `IVCStep`, `IVCVerifierStep`,
  `FoldingScheme.FoldingComplete`, `FoldingScheme.FoldingSoundness`,
  `FoldingScheme.FoldingSpecialSoundness`, `FoldingScheme.FoldingKnowledgeSoundness`,
  `FoldingScheme.ivcAccumulate`, `FoldingScheme.ivcVerifierFold`.
* `FoldingScheme.soundness_of_foldingKnowledgeSoundness`,
  `FoldingScheme.foldingSpecialSoundness_implies_soundness`,
  `FoldingScheme.ivcAccumulate_inst_eq_verifierFold`, `FoldingScheme.ivcAccumulate_invariant`.
* `novaToFoldingScheme`, `novaToFoldingScheme_complete`,
  `novaToFoldingScheme_threeChallenge_extract`,
  `novaToFoldingScheme_specialSoundness_of_gW_binding`,
  `novaToFoldingScheme_soundness_of_gW_binding`,
  `novaToFoldingScheme_ivcAccumulate_eq_novaIVCFold`, `novaToFoldingScheme_ivc_invariant`.
* `brokenFolding_soundness_advantage_one`: cross-term-ignoring verifier breaks soundness with
  exact advantage `1`.

## References

* [KothapalliSettyTzialla2022]; [Valiant2008].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Crypto.Protocols.NovaFolding Cslib.Probability
open scoped NNReal

/-! ### Core folding-scheme structures -/

/-- Second-stage cheating folding prover output pairing a folded instance and witness. -/
@[ext] structure FoldedPair (Inst Wit : Type) where
  /-- Claimed folded instance. -/
  inst : Inst
  /-- Claimed witness for `inst`. -/
  wit : Wit
/-- Extracted pair of witnesses for two folded input instances `(U₁, U₂)`. -/
@[ext] structure WitnessPair (Wit : Type) where
  /-- Extracted witness for the first input instance `U₁`. -/
  left : Wit
  /-- Extracted witness for the second input instance `U₂`. -/
  right : Wit
/-- Canonical public-coin Folding Scheme (Nova-style NIFS) for `Rel : Inst → Wit → Prop`. -/
structure FoldingScheme (Inst Wit Msg Aux Chal : Type) where
  /-- Underlying instance-witness relation preserved by folding. -/
  Rel : Inst → Wit → Prop
  /-- Prover's first folding message (e.g. cross-term commitment) from two valid pairs and `aux`. -/
  proverMsg : Inst → Wit → Inst → Wit → Aux → Msg
  /-- Verifier's deterministic folded instance computation from `(U₁, U₂, msg, r)`. -/
  foldInstance : Inst → Inst → Msg → Chal → Inst
  /-- Prover's folded witness computation from `(U₁, W₁, U₂, W₂, aux, r)`. -/
  foldWitness : Inst → Wit → Inst → Wit → Aux → Chal → Wit
  /-- Verifier's check on a folding step `(U₁, U₂, msg, r, U')`. -/
  foldVerify : Inst → Inst → Msg → Chal → Inst → Bool
/-- Running IVC accumulator pairing an accumulated instance and witness. -/
@[ext] structure Accumulator (Inst Wit : Type) where
  /-- Running accumulated instance. -/
  inst : Inst
  /-- Running accumulated witness. -/
  wit : Wit
/-- One prover step in iterated IVC folding. -/
structure IVCStep (Inst Wit Aux Chal : Type) where
  /-- Fresh step instance to fold into the running accumulator. -/
  inst : Inst
  /-- Witness satisfying `inst`. -/
  wit : Wit
  /-- Prover auxiliary folding randomness (e.g. cross-term blinding). -/
  aux : Aux
  /-- Folding challenge for this step. -/
  challenge : Chal
/-- Verifier-visible transcript of one IVC folding step. -/
structure IVCVerifierStep (Inst Msg Chal : Type) where
  /-- Step instance folded into the running accumulator. -/
  inst : Inst
  /-- Public folding message (e.g. cross-term commitment). -/
  msg : Msg
  /-- Folding challenge for this step. -/
  challenge : Chal

namespace FoldingScheme

variable {Inst Wit Msg Aux Chal : Type} (F : FoldingScheme Inst Wit Msg Aux Chal)

/-! ### Security predicates and games in `ℝ≥0` -/

/-- **Folding completeness**: folding any two satisfying instance-witness pairs `(U₁, W₁)` and
`(U₂, W₂)` produces an accepted folded step and a satisfying folded pair for every `aux` and
challenge `r`. -/
def FoldingComplete : Prop :=
  ∀ U₁ W₁ U₂ W₂, F.Rel U₁ W₁ → F.Rel U₂ W₂ → ∀ (aux : Aux) (r : Chal),
    let msg := F.proverMsg U₁ W₁ U₂ W₂ aux
    let U' := F.foldInstance U₁ U₂ msg r
    let W' := F.foldWitness U₁ W₁ U₂ W₂ aux r
    F.foldVerify U₁ U₂ msg r U' = true ∧ F.Rel U' W'

open Classical in
/-- Folding soundness game on `(U₁, U₂)` under uniform challenge `r ← Chal`: returns `true` iff
the cheating prover's folded pair passes both `foldVerify` and `F.Rel`. -/
noncomputable def foldingSoundnessGame [Fintype Chal] [Nonempty Chal]
    (A : CheatingProver (Inst × Inst) Msg Chal (FoldedPair Inst Wit)) (U₁ U₂ : Inst) : Game := do
  let ms ← A.commit (U₁, U₂)
  let r ← PMF.uniformOfFintype Chal
  let out ← A.respond (U₁, U₂) ms.state r
  return F.foldVerify U₁ U₂ ms.msg r out.inst && decide (F.Rel out.inst out.wit)

/-- **Folding soundness** with error at most `ε : ℝ≥0`: whenever either `U₁` or `U₂` is
unsatisfiable, every cheating prover wins `foldingSoundnessGame` with `Game.succProbability` at
most `ε`. -/
def FoldingSoundness [Fintype Chal] [Nonempty Chal] (ε : ℝ≥0) : Prop :=
  ∀ (A : CheatingProver (Inst × Inst) Msg Chal (FoldedPair Inst Wit)) (U₁ U₂ : Inst),
    (¬ (∃ W₁, F.Rel U₁ W₁) ∨ ¬ (∃ W₂, F.Rel U₂ W₂)) →
      Game.succProbability (F.foldingSoundnessGame A U₁ U₂) ≤ ε

/-- **`k`-special soundness for a folding scheme**: from `k` pairwise distinct challenges and `k`
satisfying folded witnesses for `F.foldInstance U₁ U₂ msg (rs i)`, `extract` deterministically
recovers valid witnesses for both `U₁` and `U₂`. -/
def FoldingSpecialSoundness (k : ℕ)
    (extract : Inst → Inst → Msg → (Fin k → Chal) → (Fin k → Wit) → WitnessPair Wit) : Prop :=
  ∀ U₁ U₂ msg (rs : Fin k → Chal) (Ws : Fin k → Wit),
    Function.Injective rs →
    (∀ i, F.foldVerify U₁ U₂ msg (rs i) (F.foldInstance U₁ U₂ msg (rs i)) = true ∧
      F.Rel (F.foldInstance U₁ U₂ msg (rs i)) (Ws i)) →
    F.Rel U₁ (extract U₁ U₂ msg rs Ws).left ∧ F.Rel U₂ (extract U₁ U₂ msg rs Ws).right

open Classical in
/-- Extraction game for a folding knowledge extractor `E`. -/
noncomputable def foldingExtractionGame
    (E : CheatingProver (Inst × Inst) Msg Chal (FoldedPair Inst Wit) → Inst → Inst →
      PMF (Option (WitnessPair Wit)))
    (A : CheatingProver (Inst × Inst) Msg Chal (FoldedPair Inst Wit)) (U₁ U₂ : Inst) : Game :=
  (E A U₁ U₂).map fun | none => false | some wp => decide (F.Rel U₁ wp.left ∧ F.Rel U₂ wp.right)
/-- **Folding knowledge soundness** with explicit extractor `E` and knowledge error `κ : ℝ≥0`.
Model boundary: `E` is an arbitrary `PMF`-valued extractor without an explicit runtime bound
(matching `InteractiveProof.KnowledgeSoundness`). -/
def FoldingKnowledgeSoundness [Fintype Chal] [Nonempty Chal]
    (E : CheatingProver (Inst × Inst) Msg Chal (FoldedPair Inst Wit) → Inst → Inst →
      PMF (Option (WitnessPair Wit))) (κ : ℝ≥0) : Prop :=
  ∀ (A : CheatingProver (Inst × Inst) Msg Chal (FoldedPair Inst Wit)) (U₁ U₂ : Inst),
    Game.succProbability (F.foldingSoundnessGame A U₁ U₂) ≤
      Game.succProbability (F.foldingExtractionGame E A U₁ U₂) + κ
/-- **Folding knowledge soundness implies folding soundness**: `hks` is definitionally
`F.FoldingKnowledgeSoundness E κ`. -/
theorem soundness_of_foldingKnowledgeSoundness [Fintype Chal] [Nonempty Chal]
    {F : FoldingScheme Inst Wit Msg Aux Chal}
    {E : CheatingProver (Inst × Inst) Msg Chal (FoldedPair Inst Wit) → Inst → Inst →
      PMF (Option (WitnessPair Wit))} {κ : ℝ≥0}
    (hks : ∀ (A : CheatingProver (Inst × Inst) Msg Chal (FoldedPair Inst Wit)) (U₁ U₂ : Inst),
      Game.succProbability (F.foldingSoundnessGame A U₁ U₂) ≤
        Game.succProbability (F.foldingExtractionGame E A U₁ U₂) + κ) :
    F.FoldingSoundness κ := by
  classical
  intro A U₁ U₂ hunsat
  have hzero : (F.foldingExtractionGame E A U₁ U₂) true = 0 := by
    rw [foldingExtractionGame, PMF.map_apply, tsum_eq_zero_iff]
    intro ow
    cases ow with
    | none => simp only [Bool.true_eq_false, ↓reduceIte]
    | some wp =>
      have hf : decide (F.Rel U₁ wp.left ∧ F.Rel U₂ wp.right) = false :=
        decide_eq_false fun ⟨h1, h2⟩ => hunsat.elim (fun hu => hu ⟨wp.left, h1⟩)
          fun hu => hu ⟨wp.right, h2⟩
      simp only [hf, Bool.true_eq_false, ↓reduceIte]
  have h := hks A U₁ U₂
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, zero_add] at h
  exact h
/-- **`k`-special soundness implies folding soundness**: when `foldVerify` enforces
`U' = foldInstance U₁ U₂ msg r`, `k`-special soundness (`1 ≤ k`) over finite uniform challenges
bounds the folding soundness error in `ℝ≥0` by `(k - 1) / |Chal|` via
`InteractiveProof.kSpecialSoundness_implies_soundness`. -/
theorem foldingSpecialSoundness_implies_soundness [Fintype Chal] [Nonempty Chal]
    {F : FoldingScheme Inst Wit Msg Aux Chal} {k : ℕ} (hk : 1 ≤ k)
    {extract : Inst → Inst → Msg → (Fin k → Chal) → (Fin k → Wit) → WitnessPair Wit}
    (hdet : ∀ U₁ U₂ msg r U', F.foldVerify U₁ U₂ msg r U' = true →
      U' = F.foldInstance U₁ U₂ msg r)
    (hss : F.FoldingSpecialSoundness k extract) :
    F.FoldingSoundness (((k - 1 : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) := by
  classical
  intro A U₁ U₂ hunsat
  obtain ⟨ms₀, _⟩ := (A.commit (U₁, U₂)).support_nonempty
  obtain ⟨out₀, _⟩ :=
    (A.respond (U₁, U₂) ms₀.state (Classical.choice ‹Nonempty Chal›)).support_nonempty
  let ip : InteractiveProof (Inst × Inst) (WitnessPair Wit) Msg Chal (FoldedPair Inst Wit) :=
    { State := Unit
      commit := fun _ _ => PMF.pure ⟨ms₀.msg, ()⟩
      challengeDist := PMF.uniformOfFintype Chal
      respond := fun _ _ _ _ => PMF.pure out₀
      verify := fun U tr =>
        F.foldVerify U.1 U.2 tr.commit tr.challenge tr.response.inst &&
          decide (F.Rel tr.response.inst tr.response.wit) }
  have hks : ip.KSpecialSoundness k (fun U wp => F.Rel U.1 wp.left ∧ F.Rel U.2 wp.right)
      (fun U msg rs outs => extract U.1 U.2 msg rs (fun i => (outs i).wit)) := by
    intro U msg rs outs hinj hacc
    refine hss U.1 U.2 msg rs (fun i => (outs i).wit) hinj fun i => ?_
    have hi := hacc i
    simp only [ip, Bool.and_eq_true, decide_eq_true_eq] at hi
    have heq := hdet U.1 U.2 msg (rs i) (outs i).inst hi.1
    rw [← heq]
    exact hi
  have hno : ¬ ∃ wp : WitnessPair Wit, F.Rel U₁ wp.left ∧ F.Rel U₂ wp.right := by
    rintro ⟨wp, h1, h2⟩
    rcases hunsat with hu1 | hu2
    · exact hu1 ⟨wp.left, h1⟩
    · exact hu2 ⟨wp.right, h2⟩
  have hgame : F.foldingSoundnessGame A U₁ U₂ = ip.soundnessGame A (U₁, U₂) := by
    simp only [foldingSoundnessGame, InteractiveProof.soundnessGame, ip]
  rw [hgame]
  exact InteractiveProof.kSpecialSoundness_implies_soundness hk rfl hks A (U₁, U₂) hno

/-! ### Inductive `n`-step IVC accumulation -/

/-- Single IVC folding step updating the running accumulator `(acc.inst, acc.wit)`. -/
def ivcStep (acc : Accumulator Inst Wit) (st : IVCStep Inst Wit Aux Chal) :
    Accumulator Inst Wit :=
  let msg := F.proverMsg acc.inst acc.wit st.inst st.wit st.aux
  ⟨F.foldInstance acc.inst st.inst msg st.challenge,
   F.foldWitness acc.inst acc.wit st.inst st.wit st.aux st.challenge⟩

/-- Inductive `n`-step IVC prover accumulation folding a list of `n = steps.length` steps into the
running accumulator. -/
def ivcAccumulate (F : FoldingScheme Inst Wit Msg Aux Chal) :
    Accumulator Inst Wit → List (IVCStep Inst Wit Aux Chal) → Accumulator Inst Wit
  | acc, [] => acc
  | acc, st :: rest => F.ivcAccumulate (F.ivcStep acc st) rest

/-- Base equation for `ivcAccumulate`. -/
@[simp, scoped grind =]
theorem ivcAccumulate_nil (acc : Accumulator Inst Wit) : F.ivcAccumulate acc [] = acc := rfl
/-- Step equation for `ivcAccumulate`. -/
@[simp, scoped grind =]
theorem ivcAccumulate_cons (acc : Accumulator Inst Wit) (st : IVCStep Inst Wit Aux Chal)
    (rest : List (IVCStep Inst Wit Aux Chal)) :
    F.ivcAccumulate acc (st :: rest) = F.ivcAccumulate (F.ivcStep acc st) rest := rfl
/-- Extract the verifier-visible transcript produced during `n`-step IVC accumulation. -/
def ivcProverTranscript (F : FoldingScheme Inst Wit Msg Aux Chal) :
    Accumulator Inst Wit → List (IVCStep Inst Wit Aux Chal) →
      List (IVCVerifierStep Inst Msg Chal)
  | _, [] => []
  | acc, st :: rest =>
    let msg := F.proverMsg acc.inst acc.wit st.inst st.wit st.aux
    ⟨st.inst, msg, st.challenge⟩ :: F.ivcProverTranscript (F.ivcStep acc st) rest
/-- Verifier-only `n`-step accumulator replay over a verifier transcript list. -/
def ivcVerifierFold (F : FoldingScheme Inst Wit Msg Aux Chal) :
    Inst → List (IVCVerifierStep Inst Msg Chal) → Inst
  | U_acc, [] => U_acc
  | U_acc, vt :: rest =>
    F.ivcVerifierFold (F.foldInstance U_acc vt.inst vt.msg vt.challenge) rest
/-- Base equation for `ivcVerifierFold`. -/
@[simp, scoped grind =]
theorem ivcVerifierFold_nil (U_acc : Inst) : F.ivcVerifierFold U_acc [] = U_acc := rfl
/-- Step equation for `ivcVerifierFold`. -/
@[simp, scoped grind =]
theorem ivcVerifierFold_cons (U_acc : Inst) (vt : IVCVerifierStep Inst Msg Chal)
    (rest : List (IVCVerifierStep Inst Msg Chal)) :
    F.ivcVerifierFold U_acc (vt :: rest) =
      F.ivcVerifierFold (F.foldInstance U_acc vt.inst vt.msg vt.challenge) rest := rfl
/-- Verifier-only acceptance check across an `n`-step IVC transcript. -/
def ivcVerifierAccepts (F : FoldingScheme Inst Wit Msg Aux Chal) :
    Inst → List (IVCVerifierStep Inst Msg Chal) → Bool
  | _, [] => true
  | U_acc, vt :: rest =>
    let U_next := F.foldInstance U_acc vt.inst vt.msg vt.challenge
    F.foldVerify U_acc vt.inst vt.msg vt.challenge U_next && F.ivcVerifierAccepts U_next rest

/-- **Verifier transcript replay equivalence**: the final accumulated instance of `ivcAccumulate`
equals `ivcVerifierFold` replayed over `ivcProverTranscript`. -/
theorem ivcAccumulate_inst_eq_verifierFold (acc : Accumulator Inst Wit)
    (steps : List (IVCStep Inst Wit Aux Chal)) :
    (F.ivcAccumulate acc steps).inst =
      F.ivcVerifierFold acc.inst (F.ivcProverTranscript acc steps) := by
  induction steps generalizing acc with
  | nil => simp only [ivcAccumulate_nil, ivcVerifierFold_nil, ivcProverTranscript]
  | cons st rest ih =>
    simpa only [ivcAccumulate_cons, ivcProverTranscript, ivcVerifierFold_cons, ivcStep] using
      ih (F.ivcStep acc st)

/-- **`n`-step IVC accumulation invariant**: under `FoldingComplete`, starting from any satisfying
accumulator `acc` and folding any list of `n = steps.length` satisfying steps preserves exact
relation satisfiability and makes `ivcVerifierAccepts` accept the verifier transcript. -/
theorem ivcAccumulate_invariant {F : FoldingScheme Inst Wit Msg Aux Chal}
    (hcomp : F.FoldingComplete) (acc : Accumulator Inst Wit)
    (steps : List (IVCStep Inst Wit Aux Chal))
    (hacc : F.Rel acc.inst acc.wit) (hsteps : ∀ st ∈ steps, F.Rel st.inst st.wit) :
    F.Rel (F.ivcAccumulate acc steps).inst (F.ivcAccumulate acc steps).wit ∧
      F.ivcVerifierAccepts acc.inst (F.ivcProverTranscript acc steps) = true := by
  induction steps generalizing acc with
  | nil =>
    simp only [ivcAccumulate_nil, ivcProverTranscript, ivcVerifierAccepts]
    exact ⟨hacc, trivial⟩
  | cons st rest ih =>
    have hst := hsteps st List.mem_cons_self
    have ⟨hver, hrel⟩ := hcomp acc.inst acc.wit st.inst st.wit hacc hst st.aux st.challenge
    have ⟨hrel_end, hver_end⟩ := ih (F.ivcStep acc st) hrel
      (fun s hs => hsteps s (List.mem_cons_of_mem st hs))
    refine ⟨hrel_end, ?_⟩
    simp only [ivcStep] at hver_end
    simp only [ivcProverTranscript, ivcVerifierAccepts, ivcStep, hver, hver_end, Bool.and_self]

end FoldingScheme

/-! ### Connection hook to `NovaFolding` -/

section NovaHook

variable {q m l n : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Lift Nova's committed relaxed R1CS folding scheme (`NovaFolding`) into a canonical
`ZK.FoldingScheme` without duplicating any Nova definitions or proofs. -/
def novaToFoldingScheme [DecidableEq G] (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n) :
    FoldingScheme (CommittedRelaxedR1CS q G m l) (RelaxedR1CSWitness q m n)
      G (ZMod q) (ZMod q) where
  Rel U W := U.IsSatisfied S ck W
  proverMsg U₁ W₁ U₂ W₂ rT :=
    vecPedersen ck.gE ck.h (novaCrossTerm S U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W) rT
  foldInstance := novaFoldInstance
  foldWitness U₁ W₁ U₂ W₂ rT r :=
    novaFoldWitness W₁ W₂ (novaCrossTerm S U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W) rT r
  foldVerify U₁ U₂ commT r U' := decide (U' = novaFoldInstance U₁ U₂ commT r)

/-- `novaToFoldingScheme` uses `NovaFolding.novaFoldInstance` verbatim. -/
@[simp, scoped grind =]
theorem novaToFoldingScheme_foldInstance [DecidableEq G] (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n) (U₁ U₂ : CommittedRelaxedR1CS q G m l) (commT : G)
    (r : ZMod q) :
    (novaToFoldingScheme S ck).foldInstance U₁ U₂ commT r = novaFoldInstance U₁ U₂ commT r := rfl

/-- **Nova folding completeness** lifted directly from `NovaFolding.nova_fold_complete`. -/
theorem novaToFoldingScheme_complete [DecidableEq G] (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n) :
    (novaToFoldingScheme S ck).FoldingComplete := by
  intro U₁ W₁ U₂ W₂ h₁ h₂ rT r
  exact ⟨decide_eq_true rfl, nova_fold_complete S ck U₁ U₂ W₁ W₂ h₁ h₂ rT r⟩

/-- **Nova deterministic 3-challenge extraction** lifted directly from
`NovaFolding.nova_fold_threeChallenge_extract`. -/
theorem novaToFoldingScheme_threeChallenge_extract [Fact q.Prime] [DecidableEq G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (U₁ U₂ : CommittedRelaxedR1CS q G m l) (commT : G)
    {r₀ r₁ r₂ : ZMod q} (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (W'₀ W'₁ W'₂ : RelaxedR1CSWitness q m n)
    (hsat₀ : (novaToFoldingScheme S ck).Rel
      ((novaToFoldingScheme S ck).foldInstance U₁ U₂ commT r₀) W'₀)
    (hsat₁ : (novaToFoldingScheme S ck).Rel
      ((novaToFoldingScheme S ck).foldInstance U₁ U₂ commT r₁) W'₁)
    (hsat₂ : (novaToFoldingScheme S ck).Rel
      ((novaToFoldingScheme S ck).foldInstance U₁ U₂ commT r₂) W'₂) :
    match novaExtractThreeChallenge r₀ r₁ r₂ W'₀ W'₁ W'₂ with
    | Sum.inl (W₁, W₂, T, rT) =>
      (novaToFoldingScheme S ck).Rel U₁ W₁ ∧ (novaToFoldingScheme S ck).Rel U₂ W₂ ∧
        T = novaCrossTerm S U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W ∧ vecPedersen ck.gE ck.h T rT = commT
    | Sum.inr rel => IsNontrivialDLRelation ck rel ∧ rel.aW ≠ 0 ∧ rel.aE = 0 := by
  simp only [novaToFoldingScheme_foldInstance] at hsat₀ hsat₁ hsat₂
  exact nova_fold_threeChallenge_extract S ck U₁ U₂ commT h01 h02 h12 W'₀ W'₁ W'₂
    hsat₀ hsat₁ hsat₂

/-- **Nova 3-special soundness under `gW`-binding** lifted to `FoldingSpecialSoundness 3`. -/
theorem novaToFoldingScheme_specialSoundness_of_gW_binding [Fact q.Prime] [DecidableEq G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (hgW : ∀ (v₁ v₂ : Fin n → ZMod q) (r₁ r₂ : ZMod q),
      vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂ → v₁ = v₂) :
    (novaToFoldingScheme S ck).FoldingSpecialSoundness 3
      (fun _ _ _ rs Ws =>
        match novaExtractThreeChallenge (rs 0) (rs 1) (rs 2) (Ws 0) (Ws 1) (Ws 2) with
        | Sum.inl (W₁, W₂, _, _) => ⟨W₁, W₂⟩
        | Sum.inr _ => ⟨novaTrivialWitness, novaTrivialWitness⟩) := by
  intro U₁ U₂ commT rs Ws hinj hacc
  have h01 : rs 0 ≠ rs 1 := fun h => absurd (hinj h) (by decide)
  have h02 : rs 0 ≠ rs 2 := fun h => absurd (hinj h) (by decide)
  have h12 : rs 1 ≠ rs 2 := fun h => absurd (hinj h) (by decide)
  have hext := novaToFoldingScheme_threeChallenge_extract S ck U₁ U₂ commT h01 h02 h12
    (Ws 0) (Ws 1) (Ws 2) (hacc 0).2 (hacc 1).2 (hacc 2).2
  cases hres : novaExtractThreeChallenge (rs 0) (rs 1) (rs 2) (Ws 0) (Ws 1) (Ws 2) with
  | inl out =>
    rcases out with ⟨W₁, W₂, _, _⟩
    rw [hres] at hext
    rcases hext with ⟨hU₁, hU₂, _, _⟩
    simp only [hres]
    exact ⟨hU₁, hU₂⟩
  | inr rel =>
    rw [hres] at hext
    rcases hext with ⟨hrel, haW, haE⟩
    have hcomm : vecPedersen ck.gW ck.h rel.aW rel.b =
        vecPedersen ck.gW ck.h (0 : Fin n → ZMod q) (0 : ZMod q) := by
      have h0 := hrel.sum_eq_zero
      rw [haE] at h0
      simp only [vecPedersen, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h0 ⊢
      exact h0
    exact False.elim (haW (hgW rel.aW 0 rel.b 0 hcomm))

/-- **Nova folding soundness `≤ 2 / q` in `ℝ≥0` under `gW`-binding**: combines
`novaToFoldingScheme_specialSoundness_of_gW_binding` with
`FoldingScheme.foldingSpecialSoundness_implies_soundness`. -/
theorem novaToFoldingScheme_soundness_of_gW_binding [Fact q.Prime] [DecidableEq G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (hgW : ∀ (v₁ v₂ : Fin n → ZMod q) (r₁ r₂ : ZMod q),
      vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂ → v₁ = v₂) :
    letI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
    (novaToFoldingScheme S ck).FoldingSoundness ((2 : ℝ≥0) / (q : ℝ≥0)) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hs := FoldingScheme.foldingSpecialSoundness_implies_soundness (hk := by decide)
    (fun _ _ _ _ _ hv => by simpa only [novaToFoldingScheme, decide_eq_true_eq] using hv)
    (novaToFoldingScheme_specialSoundness_of_gW_binding S ck hgW)
  simpa only [Nat.reduceSub, Nat.cast_ofNat, ZMod.card] using hs

/-- Embed a `NovaIVCStep` into a generic `ZK.IVCStep` for `novaToFoldingScheme`. -/
def novaStepToIVCStep (ck : NovaCommitmentKey q G m n) (st : NovaIVCStep q l n) :
    IVCStep (CommittedRelaxedR1CS q G m l) (RelaxedR1CSWitness q m n) (ZMod q) (ZMod q) where
  inst := toCommittedRelaxed (vecPedersen ck.gW ck.h st.W st.rW) st.x
  wit := toRelaxedWitness st.W st.rW
  aux := st.rT
  challenge := st.r

/-- **Nova IVC bridge**: `novaToFoldingScheme.ivcAccumulate` on lifted `NovaIVCStep`s computes the
exact same final accumulator as `NovaFolding.novaIVCFold`. -/
theorem novaToFoldingScheme_ivcAccumulate_eq_novaIVCFold [DecidableEq G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (acc : Accumulator (CommittedRelaxedR1CS q G m l) (RelaxedR1CSWitness q m n))
    (steps : List (NovaIVCStep q l n)) :
    (novaToFoldingScheme S ck).ivcAccumulate acc (steps.map (novaStepToIVCStep ck)) =
      let res := novaIVCFold S ck (acc.inst, acc.wit) steps
      ⟨res.1, res.2⟩ := by
  induction steps generalizing acc with
  | nil => rfl
  | cons st rest ih =>
    simpa only [List.map_cons, FoldingScheme.ivcAccumulate_cons, FoldingScheme.ivcStep,
      novaToFoldingScheme, novaStepToIVCStep, novaIVCFold, novaIVCFoldStep,
      toCommittedRelaxed, toRelaxedWitness] using
      ih ⟨(novaIVCFoldStep S ck (acc.inst, acc.wit) st).1,
        (novaIVCFoldStep S ck (acc.inst, acc.wit) st).2⟩

/-- **Nova IVC invariant bridge**: connects `NovaFolding.nova_ivc_step_invariant` directly to
`novaToFoldingScheme.ivcAccumulate`. -/
theorem novaToFoldingScheme_ivc_invariant [DecidableEq G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (acc : Accumulator (CommittedRelaxedR1CS q G m l) (RelaxedR1CSWitness q m n))
    (steps : List (NovaIVCStep q l n))
    (hacc : (novaToFoldingScheme S ck).Rel acc.inst acc.wit)
    (hsteps : ∀ st ∈ steps, S.IsSatisfied st.x st.W) :
    (novaToFoldingScheme S ck).Rel
      ((novaToFoldingScheme S ck).ivcAccumulate acc (steps.map (novaStepToIVCStep ck))).inst
      ((novaToFoldingScheme S ck).ivcAccumulate acc (steps.map (novaStepToIVCStep ck))).wit := by
  rw [novaToFoldingScheme_ivcAccumulate_eq_novaIVCFold]
  exact nova_ivc_step_invariant S ck (acc.inst, acc.wit) steps hacc hsteps

end NovaHook

/-! ### Non-vacuity and negative attack witnesses -/

/-- Simple nontrivial relation on `ZMod 3`: `0` is satisfiable while `1` is unsatisfiable. -/
def zeroInstRel (x w : ZMod 3) : Prop := x = 0 ∧ w = 0
/-- Broken folding scheme whose verifier ignores the cross-term and accepts unconditionally. -/
def brokenFoldingScheme : FoldingScheme (ZMod 3) (ZMod 3) (ZMod 3) Unit (ZMod 3) where
  Rel := zeroInstRel
  proverMsg _ _ _ _ _ := 0
  foldInstance U₁ _ _ _ := U₁
  foldWitness _ W₁ _ _ _ _ := W₁
  foldVerify _ _ _ _ _ := true
/-- Cheating folding prover that always outputs the satisfied instance-witness pair `(0, 0)`. -/
noncomputable def brokenFoldingProver :
    CheatingProver (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3) (FoldedPair (ZMod 3) (ZMod 3)) where
  State := Unit
  commit _ := PMF.pure ⟨0, ()⟩
  respond _ _ _ := PMF.pure ⟨0, 0⟩

/-- **Negative attack witness**: `brokenFoldingScheme` (whose verifier ignores the cross-term and
always accepts) allows folding the unsatisfiable instance `1` with exact soundness advantage `1`.
-/
theorem brokenFolding_soundness_advantage_one :
    (¬ ∃ W, brokenFoldingScheme.Rel 1 W) ∧
      Game.advantage (brokenFoldingScheme.foldingSoundnessGame brokenFoldingProver 0 1)
        (PMF.pure false) = 1 := by
  refine ⟨fun ⟨_, h⟩ => one_ne_zero h.1, ?_⟩
  have hrel : brokenFoldingScheme.Rel 0 0 := ⟨rfl, rfl⟩
  have hgame :
      brokenFoldingScheme.foldingSoundnessGame brokenFoldingProver 0 1 = PMF.pure true := by
    classical
    simp only [FoldingScheme.foldingSoundnessGame, brokenFoldingScheme, brokenFoldingProver,
      Bool.true_and, pmf_norm, PMF.bind_const]
    exact congrArg PMF.pure (decide_eq_true hrel)
  rw [hgame, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

-- Non-vacuity and negative boundary witness: `novaToFoldingScheme` over `ZMod 5` satisfies
-- `FoldingComplete`, `FoldingKnowledgeSoundness (2 / 5)` (with concrete extractor),
-- `FoldingSoundness (2 / 5)`, `ivcAccumulate_invariant`, and `ivcAccumulate_inst_eq_verifierFold`
-- while admitting an unsatisfiable instance, and `brokenFoldingScheme` fails `FoldingSoundness ε`
-- for every `ε < 1`.
private example {ε : ℝ≥0} (hε : ε < 1) :
    let S : R1CSInstance (ZMod 5) 1 0 1 := ⟨0, 0, 0⟩
    let ck : NovaCommitmentKey 5 (ZMod 5 × ZMod 5) 1 1 :=
      ⟨fun _ => (1, 0), fun _ => (0, 1), (0, 0)⟩
    let F := novaToFoldingScheme S ck
    let acc0 : Accumulator (CommittedRelaxedR1CS 5 (ZMod 5 × ZMod 5) 1 0)
      (RelaxedR1CSWitness 5 1 1) := ⟨novaTrivialInstance, novaTrivialWitness⟩
    let steps : List (IVCStep (CommittedRelaxedR1CS 5 (ZMod 5 × ZMod 5) 1 0)
      (RelaxedR1CSWitness 5 1 1) (ZMod 5) (ZMod 5)) :=
      [⟨novaTrivialInstance, novaTrivialWitness, 0, 2⟩,
       ⟨novaTrivialInstance, novaTrivialWitness, 0, 2⟩]
    let badU : CommittedRelaxedR1CS 5 (ZMod 5 × ZMod 5) 1 0 := ⟨(1, 0), 0, (0, 0), 0⟩
    F.FoldingComplete ∧
      F.FoldingKnowledgeSoundness
        (fun _ U₁ U₂ => PMF.pure (some ⟨⟨0, 0, fun _ => U₁.commW.1, 0⟩,
          ⟨0, 0, fun _ => U₂.commW.1, 0⟩⟩)) ((2 : ℝ≥0) / 5) ∧
      F.FoldingSoundness ((2 : ℝ≥0) / 5) ∧ (¬ ∃ W, F.Rel badU W) ∧
      F.Rel (F.ivcAccumulate acc0 steps).inst (F.ivcAccumulate acc0 steps).wit ∧
      (F.ivcAccumulate acc0 steps).inst =
        F.ivcVerifierFold acc0.inst (F.ivcProverTranscript acc0 steps) ∧
      ¬ brokenFoldingScheme.FoldingSoundness ε := by
  intro S ck F acc0 steps badU
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hgW : ∀ (v₁ v₂ : Fin 1 → ZMod 5) (r₁ r₂ : ZMod 5),
      vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂ → v₁ = v₂ := by
    intro v₁ v₂ r₁ r₂ h
    have hfst : v₁ 0 = v₂ 0 := by
      simpa only [vecPedersen, ck, Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
        add_zero, Fin.sum_univ_one] using congrArg Prod.fst h
    exact funext fun i => by rw [Fin.eq_zero i, hfst]
  have hsound := novaToFoldingScheme_soundness_of_gW_binding S ck hgW
  have hsat_of : ∀ U : CommittedRelaxedR1CS 5 (ZMod 5 × ZMod 5) 1 0,
      (∃ W, F.Rel U W) → F.Rel U ⟨0, 0, fun _ => U.commW.1, 0⟩ := by
    intro U ⟨W, hW⟩
    have hE0 : W.E = 0 := by
      simpa only [RelaxedR1CS.IsSatisfied, S, Matrix.zero_mulVec, mul_zero, smul_zero,
        zero_add] using hW.relaxed_sat.symm
    have hWfst : W.W 0 = U.commW.1 := by
      simpa only [vecPedersen, ck, Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
        add_zero, Fin.sum_univ_one] using congrArg Prod.fst hW.commW_eq
    refine ⟨?_, ?_, by simp only [RelaxedR1CS.IsSatisfied, S, Matrix.zero_mulVec, mul_zero,
      smul_zero, add_zero]⟩
    · rw [← hW.commE_eq, hE0]
      simp only [vecPedersen, ck, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        Prod.mk_zero_zero, smul_zero, add_zero]
    · rw [← hW.commW_eq]
      simp only [vecPedersen, ck, Fin.sum_univ_one, hWfst, Prod.smul_mk, smul_eq_mul, mul_zero,
        mul_one, Prod.mk_add_mk, add_zero]
  have hks : F.FoldingKnowledgeSoundness (fun _ U₁ U₂ =>
      PMF.pure (some ⟨⟨0, 0, fun _ => U₁.commW.1, 0⟩, ⟨0, 0, fun _ => U₂.commW.1, 0⟩⟩))
      ((2 : ℝ≥0) / 5) := by
    intro A U₁ U₂
    by_cases h1 : ∃ W₁, F.Rel U₁ W₁
    · by_cases h2 : ∃ W₂, F.Rel U₂ W₂
      · have he : F.foldingExtractionGame (fun _ U₁ U₂ =>
            PMF.pure (some ⟨⟨0, 0, fun _ => U₁.commW.1, 0⟩, ⟨0, 0, fun _ => U₂.commW.1, 0⟩⟩))
            A U₁ U₂ = PMF.pure true := by
          classical
          simp only [FoldingScheme.foldingExtractionGame, PMF.pure_map]
          exact congrArg PMF.pure (decide_eq_true ⟨hsat_of U₁ h1, hsat_of U₂ h2⟩)
        rw [he]
        simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
        exact (Game.succProbability_le_one _).trans (le_add_right le_rfl)
      · exact (hsound A U₁ U₂ (Or.inr h2)).trans (le_add_left le_rfl)
    · exact (hsound A U₁ U₂ (Or.inl h1)).trans (le_add_left le_rfl)
  have hcomp := novaToFoldingScheme_complete S ck
  have htriv : F.Rel novaTrivialInstance novaTrivialWitness := novaTrivial_isSatisfied S ck
  have hinv := FoldingScheme.ivcAccumulate_invariant hcomp acc0 steps htriv fun st hst => by
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact htriv
    · exact htriv
  refine ⟨hcomp, hks, FoldingScheme.soundness_of_foldingKnowledgeSoundness hks, fun ⟨W, hW⟩ => ?_,
    hinv.1, F.ivcAccumulate_inst_eq_verifierFold acc0 steps, fun hs => ?_⟩
  · have hfst : (0 : ZMod 5) = 1 := by
      simpa only [vecPedersen, ck, badU, Prod.fst_add, Prod.fst_sum, Prod.smul_mk, smul_eq_mul,
        mul_zero, Finset.sum_const_zero, add_zero] using congrArg Prod.fst hW.commE_eq
    exact zero_ne_one hfst
  · obtain ⟨hunsat, hadv⟩ := brokenFolding_soundness_advantage_one
    rw [Game.advantage_pure_false] at hadv
    exact not_le_of_gt hε (hadv ▸ hs brokenFoldingProver 0 1 (Or.inr hunsat))

end Cslib.Crypto.Protocols.ZK
