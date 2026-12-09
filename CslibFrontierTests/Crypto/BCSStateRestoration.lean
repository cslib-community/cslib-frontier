/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

import CslibFrontier.Crypto.Protocols.BCS.ROM
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Tests for state-restoration IOPs and BCS ROM soundness reductions

Exercises `CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration`:
1. **Concrete 1-round positive-error `PublicCoinIOP` (`srIOP`, `Chal = Fin 16`, `κ_sr = · / 16`).**
   Verifies `IOPCompleteness`, proves `IOPRoundByRoundKnowledgeSoundness` with per-round escape
   probability `1 / 16`, fails zero-error `IOPKnowledgeSoundnessAt` when `c₀ = 0`, and instantiates
   both `stateRestorationSoundness_of_roundByRound` and
   `stateRestorationKnowledgeSoundness_of_roundByRound`.
2. **Tight negative boundary witness (`srLuckyCheater`).** Constructs an explicit deterministic
   `1`-query state-restoration prover satisfying `OracleComp.IsQueryBounded srLuckyCheater 1` whose
   exact extraction-failure probability in `sriopKnowledgeGame` is `1 / 16` (matching
   `1 * (1 / 16)` tightly and refuting zero-error state-restoration knowledge soundness).
3. **Adaptive BCS ROM soundness and straight-line knowledge soundness from state restoration.**
   Instantiates `bcsROMSoundness_of_stateRestoration_of_prover_verifier` and
   `bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier` on an explicit cheating prover
   `bcsSRCheater` (`t_FS = 1`, `t_MT = 2`, verifier Merkle budget `q_V = 2`, `σ = 16`), certifying
   final soundness and knowledge-soundness error `< 1 / 2 < 1`.
4. **Zero-round boundary (`zeroRoundIOP`, `r = 0`).** Checks `SRTranscriptUnlocked` on `[]` and
   instantiates `bcsROMSoundness_of_stateRestoration_of_prover_verifier` and
   `bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier` at `r = 0`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BCSStateRestoration

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability Cslib.OracleComp
open scoped NNReal ENNReal

/-- Encode a single-bit IOP symbol as a one-bit Merkle leaf. -/
def encSym (b : Bool) : List Bool := [b]

/-- Decode a Merkle leaf bitstring back to a single-bit IOP symbol. -/
def decSym (bs : List Bool) : Bool := bs.headD false

theorem decSym_encSym : Function.LeftInverse decSym encSym := fun _ => rfl

/-- Witness relation: statement `x` must be `true` and witness `w` must be `true`. -/
def srRel (x w : Bool) : Prop := x = true ∧ w = true

/-- Straight-line IOP extractor reading index `0` of the single prover oracle table. -/
def srExtract (_ : Bool) (oracles : Fin 1 → OracleTable 1 Bool) : Bool :=
  oracles ⟨0, by decide⟩ ⟨0, by decide⟩

/-- Concrete 1-round, depth-1 IOP over `Chal = Fin 16` that accepts on false witness `false` iff
the challenge hits `0` (per-round escape probability `1 / 16 > 0`). -/
def srIOP : PublicCoinIOP 1 1 Bool Bool Bool (Fin 16) where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x chals ans :=
    match ans with
    | [a₀] => x && (a₀ || decide (chals ⟨0, by decide⟩ = 0))
    | _ => false

theorem srIOP_complete : IOPCompleteness srIOP srRel := by
  intro x w ⟨hx, hw⟩ chals
  subst hx hw
  simp [iopVerify, iopAnswers, iopProverOracles, srIOP]

theorem srIOP_fails_zeroError_knowledgeAt :
    ¬ IOPKnowledgeSoundnessAt srIOP srRel srExtract true (fun _ => 0) (fun _ _ => false) := by
  intro h
  have hrel := h (by simp [iopVerify, iopAnswers, srIOP])
  simp [srRel, srExtract] at hrel

def srDoomed (_ : Bool) (tr : List (OracleTable 1 Bool × Fin 16)) : Prop :=
  match tr with
  | [] => True
  | (_, c₀) :: _ => c₀ ≠ 0

def srGoodStep (_ : Bool) (tr : List (OracleTable 1 Bool × Fin 16))
    (_ : OracleTable 1 Bool) (c : Fin 16) : Prop :=
  tr = [] → c ≠ 0

theorem srIOP_rbrKS :
    IOPRoundByRoundKnowledgeSoundness srIOP srRel srExtract srDoomed srGoodStep where
  init_doomed _ := trivial
  step_doomed _ pref _ _ hd hgood := by
    cases pref with
    | nil => exact hgood rfl
    | cons _ _ => exact hd
  extract_of_doomed x oracles chals hd hver := by
    change chals ⟨0, by decide⟩ ≠ 0 at hd
    simp only [iopVerify, iopAnswers, srIOP, List.map_cons, List.map_nil, hd, decide_false,
      Bool.or_false, Bool.and_eq_true] at hver
    exact hver

theorem srIOP_escape (x : Bool) (pref : List (OracleTable 1 Bool × Fin 16))
    (π : OracleTable 1 Bool) (_ : srDoomed x pref) :
    (PMF.uniformOfFintype (Fin 16)).toOuterMeasure {c | ¬ srGoodStep x pref π c} ≤ 1 / 16 := by
  cases pref with
  | cons hd tl =>
    have hempty : {c : Fin 16 | ¬ srGoodStep x (hd :: tl) π c} = ∅ := by
      ext c
      simp [srGoodStep]
    simp [hempty]
  | nil =>
    calc (PMF.uniformOfFintype (Fin 16)).toOuterMeasure {c | ¬ srGoodStep x [] π c}
        ≤ (PMF.uniformOfFintype (Fin 16)).toOuterMeasure {c | c ∈ ([0] : List (Fin 16))} := by
          refine (PMF.uniformOfFintype (Fin 16)).toOuterMeasure.mono fun c hc => ?_
          simpa [srGoodStep] using hc
      _ ≤ ((([0] : List (Fin 16)).length : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (Fin 16)) :=
          PMF.toOuterMeasure_uniformOfFintype_mem_list_le [0]
      _ = 1 / 16 := by simp [Fintype.card_fin]

theorem srIOP_stateRestorationSoundness :
    IOPStateRestorationSoundness srIOP {x | ∃ w, srRel x w} (fun b => (b : ℝ≥0∞) * (1 / 16)) :=
  stateRestorationSoundness_of_roundByRound srIOP_rbrKS.toRoundByRoundSoundness
    fun x _ pref π hd => srIOP_escape x pref π hd.2

theorem srIOP_stateRestorationKnowledgeSoundness :
    IOPStateRestorationKnowledgeSoundness srIOP srRel srExtract
      (fun b => (b : ℝ≥0∞) * (1 / 16)) :=
  stateRestorationKnowledgeSoundness_of_roundByRound srIOP_rbrKS srIOP_escape

/-! ### Explicit 1-Query Negative Witness for `IOPStateRestorationKnowledgeSoundness` -/

/-- Deterministic 1-query state-restoration prover committing to an all-`false` table and winning
whenever the challenge lands on `0` (exact probability `1 / 16`). -/
def srLuckyCheater :
    OracleComp (SRIOPSpec 1 1 Bool Bool (Fin 16)) (Bool × SRIOPTranscript 1 1 Bool (Fin 16)) := do
  let π : OracleTable 1 Bool := fun _ => false
  let c ← query ⟨true, [], π⟩
  return (true, { oracles := fun _ => π, chals := fun _ => c })

theorem isQueryBounded_srLuckyCheater : OracleComp.IsQueryBounded srLuckyCheater 1 :=
  IsCostBounded.liftBind (cost := fun _ => 1)
    ({ stmt := true, pref := [], table := fun _ => false } : SRIOPQuery 1 1 Bool Bool (Fin 16))
    _ 0 fun _ => IsCostBounded.pure _ 0

theorem sriopKnowledgeGame_srLuckyCheater_eq :
    sriopKnowledgeGame srIOP srRel srExtract srLuckyCheater true = 1 / 16 := by
  have hrun :
      (OracleComp.interpret (sriopHandler 1 1 Bool Bool (Fin 16)) srLuckyCheater).run [] =
        (PMF.uniformOfFintype (Fin 16)).map fun c =>
          ((true, SRIOPTranscript.mk (fun _ _ => false) (fun _ => c)),
            [(true, [(fun _ => false, c)])]) := by
    rw [srLuckyCheater, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    simp [sriopHandler, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
  have hgame :
      sriopKnowledgeGame srIOP srRel srExtract srLuckyCheater =
        (PMF.uniformOfFintype (Fin 16)).map fun c : Fin 16 => decide (c = 0) := by
    rw [sriopKnowledgeGame, hrun, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin 16))) (funext fun c => ?_)
    dsimp only [Function.comp_def]
    have hunl :
        SRTranscriptUnlocked [(true, [((fun _ => false : OracleTable 1 Bool), c)])] true
          (SRIOPTranscript.mk (r := 1) (d := 1) (fun _ _ => false) (fun _ => c)) := by
      right
      simp [SRIOPTranscript.toList]
    have hvis :
        iopVerify srIOP true (fun _ => c) (fun _ _ => false) = decide (c = 0) := by
      simp [iopVerify, iopAnswers, srIOP]
    have hnrel : ¬ srRel true (srExtract true (fun _ _ => false)) := by
      simp [srRel, srExtract]
    classical
    by_cases hc : c = 0
    · subst hc
      rw [decide_eq_true ⟨hunl, by rw [hvis]; rfl, hnrel⟩]
      rfl
    · rw [decide_eq_false]
      · exact (decide_eq_false hc).symm
      · intro ⟨_, hv, _⟩
        rw [hvis] at hv
        exact hc (of_decide_eq_true hv)
  rw [hgame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hset : ((fun c : Fin 16 => decide (c = 0)) ⁻¹' {true}) = {0} := by
    ext c
    simp
  rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin]
  norm_num

theorem srIOP_not_zeroError_stateRestoration :
    ¬ IOPStateRestorationKnowledgeSoundness srIOP srRel srExtract (fun _ => 0) := by
  intro hks
  have hle := hks 1 srLuckyCheater isQueryBounded_srLuckyCheater
  rw [sriopKnowledgeGame_srLuckyCheater_eq] at hle
  norm_num at hle

/-! ### BCS ROM Soundness and Straight-Line Knowledge Soundness from State Restoration -/

/-- Adaptive cheating prover against BCS(`srIOP`) with `t_FS = 1` and `t_MT = 2`. -/
def bcsSRCheater : OracleComp (BCSROMSpec Bool (Fin 16)) (Bool × BCSProof 1 Bool) := do
  let d₀ ← query (spec := BCSROMSpec Bool (Fin 16)) (.inl [false])
  let c₀ ← query (spec := BCSROMSpec Bool (Fin 16)) (.inr (true, [d₀], []))
  let sib ← query (spec := BCSROMSpec Bool (Fin 16)) (.inl [decide (c₀ = 0)])
  return (true, { roots := fun _ => d₀, openings := [⟨false, [sib]⟩] })

theorem isCostBounded_FS_bcsSRCheater :
    IsCostBounded bcsFSCost bcsSRCheater 1 :=
  IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [false]) _ 1 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inr (true, [d₀], [])) _ 0 fun c₀ =>
      IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [decide (c₀ = 0)]) _ 0 fun _ =>
        IsCostBounded.pure (cost := bcsFSCost) _ 0

theorem isCostBounded_MT_bcsSRCheater :
    IsCostBounded bcsMTCost bcsSRCheater 2 :=
  IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [false]) _ 1 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inr (true, [d₀], [])) _ 1 fun c₀ =>
      IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [decide (c₀ = 0)]) _ 0 fun _ =>
        IsCostBounded.pure (cost := bcsMTCost) _ 0

theorem isCostBounded_MT_verifier_bcsSRCheater
    (x : Bool) (prf : BCSProof 1 Bool) (hmem : (x, prf) ∈ bcsSRCheater.support) :
    IsCostBounded bcsMTCost (bcsVerifyROM srIOP encSym x prf) 2 := by
  simp only [bcsSRCheater, mem_supportWith_bind_iff, supportWith_query, Set.mem_univ,
    true_and, supportWith_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨d₀, c₀, sib, h⟩ := hmem
  cases h
  exact isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le srIOP encSym true _
    (q_iop := 1) (L_path := 1) (fun _ => le_rfl) fun o ho => by
      simp only [List.mem_singleton] at ho
      subst ho
      exact le_rfl

private theorem bcsSR_bound_lt_half :
    ((1 + 1 : ℕ) : ℝ≥0∞) * (1 / 16) +
        ((1 + 1 : ℕ) : ℝ≥0∞) * (((1 + 1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card (Fin 16))) +
      ((2 + 2 : ℕ) : ℝ≥0∞) *
        (((3 * (2 + 2) + 1 * (1 + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ 16)) < 1 / 2 := by
  have hnn : (2 * (16⁻¹) + 2 * (2 * 16⁻¹) + 4 * (14 * 65536⁻¹) : ℝ≥0) < 2⁻¹ := by norm_num
  have hcast :
      ((2 * (16⁻¹) + 2 * (2 * 16⁻¹) + 4 * (14 * 65536⁻¹) : ℝ≥0) : ℝ≥0∞) <
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr hnn
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat,
    ENNReal.coe_inv (by norm_num : (16 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (65536 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)] at hcast
  simpa only [Fintype.card_fin, one_div,
    (by norm_num : ((1 + 1 : ℕ) : ℝ≥0∞) = 2),
    (by norm_num : ((2 + 2 : ℕ) : ℝ≥0∞) = 4),
    (by norm_num : ((3 * (2 + 2) + 1 * (1 + 1) : ℕ) : ℝ≥0∞) = 14),
    (by norm_num : ((16 : ℕ) : ℝ≥0∞) = 16),
    (by norm_num : (2 : ℝ≥0∞) ^ 16 = 65536)] using hcast

example :
    bcsSoundnessGame srIOP encSym {x | ∃ w, srRel x w} bcsSRCheater 16 true < 1 / 2 :=
  lt_of_le_of_lt
    (bcsROMSoundness_of_stateRestoration_of_prover_verifier srIOP_stateRestorationSoundness
      decSym_encSym false 16 isCostBounded_MT_bcsSRCheater isCostBounded_FS_bcsSRCheater
      isCostBounded_MT_verifier_bcsSRCheater)
    bcsSR_bound_lt_half

example :
    bcsKnowledgeSoundnessGame srIOP srRel srExtract encSym decSym false bcsSRCheater 16 true <
      1 / 2 :=
  lt_of_le_of_lt
    (bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier
      srIOP_stateRestorationKnowledgeSoundness decSym_encSym false 16
      isCostBounded_MT_bcsSRCheater isCostBounded_FS_bcsSRCheater
      isCostBounded_MT_verifier_bcsSRCheater)
    bcsSR_bound_lt_half

/-! ### Subtle Boundary Witness: Zero-Round `PublicCoinIOP` (`r = 0`) -/

/-- Zero-round IOP checking whether the statement `x` equals `true`. -/
def zeroRoundIOP : PublicCoinIOP 0 0 Bool Bool Bool (Fin 4) where
  proveRound j := Fin.elim0 j
  queries _ _ := []
  decide x _ _ := x

def zeroRoundExtract (_ : Bool) (_ : Fin 0 → OracleTable 0 Bool) : Bool := true

theorem zeroRound_unlocked (x : Bool) (tr : SRIOPTranscript 0 0 Bool (Fin 4)) :
    SRTranscriptUnlocked [] x tr := by
  left
  simp [SRIOPTranscript.toList]

theorem zeroRound_rbrKS :
    IOPRoundByRoundKnowledgeSoundness zeroRoundIOP srRel zeroRoundExtract
      (fun _ _ => True) (fun _ _ _ _ => True) where
  init_doomed _ := trivial
  step_doomed _ _ _ _ hd _ := hd
  extract_of_doomed x _ _ _ hver := by
    simp only [iopVerify, iopAnswers, zeroRoundIOP] at hver
    exact ⟨hver, rfl⟩

example :
    bcsSoundnessGame zeroRoundIOP encSym {x | ∃ w, srRel x w}
      (pure (false, { roots := Fin.elim0, openings := [] })) 8 true ≤ 0 := by
  have hsr := stateRestorationSoundness_of_roundByRound zeroRound_rbrKS.toRoundByRoundSoundness
    (ε_rbr := 0) (fun _ _ _ _ _ => by simp)
  have hbound := bcsROMSoundness_of_stateRestoration_of_prover_verifier hsr
    decSym_encSym false 8 (P := pure (false, { roots := Fin.elim0, openings := [] }))
    (IsCostBounded.pure _ 0) (IsCostBounded.pure _ 0) fun x prf hmem => by
      simp only [supportWith_pure, Set.mem_singleton_iff] at hmem
      cases hmem
      exact isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le zeroRoundIOP encSym false _
        (q_iop := 0) (L_path := 0) (fun _ => by simp [zeroRoundIOP]) (fun _ ho => by simp at ho)
  simpa using hbound

example :
    bcsKnowledgeSoundnessGame zeroRoundIOP srRel zeroRoundExtract encSym decSym false
      (pure (false, { roots := Fin.elim0, openings := [] })) 8 true ≤ 0 := by
  have hks := stateRestorationKnowledgeSoundness_of_roundByRound zeroRound_rbrKS
    (ε_rbr := 0) (fun _ _ _ _ => by simp)
  have hbound := bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier hks
    decSym_encSym false 8 (P := pure (false, { roots := Fin.elim0, openings := [] }))
    (IsCostBounded.pure _ 0) (IsCostBounded.pure _ 0) fun x prf hmem => by
      simp only [supportWith_pure, Set.mem_singleton_iff] at hmem
      cases hmem
      exact isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le zeroRoundIOP encSym false _
        (q_iop := 0) (L_path := 0) (fun _ => by simp [zeroRoundIOP]) (fun _ ho => by simp at ho)
  simpa using hbound

end CslibFrontierTests.Crypto.BCSStateRestoration
