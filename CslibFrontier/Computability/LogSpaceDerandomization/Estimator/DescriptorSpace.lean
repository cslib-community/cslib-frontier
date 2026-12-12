/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorVisitSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Linear space for the descriptors of the terms of an increment

The descriptor of a number, the exponent, the budget and the word of a descriptor, and the tests of
its difference and of the number of its word are computable within work space linear in the lengths
of their arguments. The words need a budget that covers their number of steps. The number of
symbols is fixed. The numbers of ports and of steps per unit of slack, the slack, the exponent and
the budget of the task are arguments.

## Main definitions

* `encDescKind`, `encDesc`: the encodings of kinds and of descriptors.

## Main results

* `Desc.InRange.length_encDesc_le`: the descriptors of a group of slack `d` have length `O(d)`.
* `budget_descOfNat`: the descriptor of a number.
* `budget_descCount`: the number of descriptors within a budget that covers the slack.
* `budget_descExponent`, `budget_descBudget`, `budget_descSteps`, `budget_descWord`: the exponent,
  the budget, the number of steps and the word of a descriptor.
* `budget_descDiffLt`, `budget_descWordLt`: the tests of the difference and of the word.
* `Desc.admissibleData_ofTask`, `budget_descAdmissible`: the stored test agrees with semantic
  admissibility and uses space linear in the slack and stored arguments.
* `Desc.visitContext_ofTask`, `budget_descVisitContext`: reconstruction of the moved
  environment without the cursor.
* `Desc.visitPrelude_ofTask`, `budget_descVisitPrelude`: the source and spectator tests.
* `budget_firstRowCall`, `budget_secondRowCall`: reconstruction of the recursive row lookups.
* `RowCallData.acceptsMidpoint_of_left`: agreement of the product midpoint check with the
  mathematical line.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.LogSpaceEstimation Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {m : ℕ}

/-! ### Encodings -/

variable (m) in
/-- The encoding of kinds. -/
@[expose] noncomputable def encDescKind : DescKind (Fin (m + 1)) ↪ List Bool := encFinite _

noncomputable section

/-- The encoding of descriptors: the framed sign, kind, biased offset, number of the difference and
ports, then the number of the word. Numbers are binary. -/
enc_structure encDesc : Desc m where
  sign : encBool,
  kind : (encDescKind m),
  offset : encNat,
  diff : encNat,
  left : encNat,
  right : encNat,
  word : encNat

end

/-- **The descriptors of a group of slack `d` have length `O(d)`.** -/
theorem Desc.InRange.length_encDesc_le {D : Desc m} {l N d : ℕ} (h : D.InRange l N d) :
    (encDesc D).length ≤ (80 * l + 6) * d + 4 * N + 2 * kindCount m + 10 := by
  have h₁ : (encBool D.sign).length = 1 := by cases D.sign <;> rfl
  have h₂ : (encDescKind m D.kind).length < kindCount m :=
    (length_encFinite_lt D.kind).trans_eq (by
      rw [Nat.card_congr (kindEquiv m), Nat.card_eq_fintype_card, Fintype.card_fin])
  have h₃ := length_encNat_mono h.offset_lt.le
  have h₃' := length_encNat_le_self (2 * d)
  have h₄ := length_encNat_mono h.diff_lt.le
  have h₄' := length_encNat_le_self d
  have h₅ := length_encNat_mono h.left_lt.le
  have h₆ := length_encNat_mono h.right_lt.le
  have h₆' := length_encNat_le_self N
  have h₇ := length_encNat_le_of_lt_two_pow h.word_lt_two_pow
  simp only [encDesc_apply, encDescFields, length_encPair]
  have : (80 * l + 6) * d = 80 * l * d + 6 * d := by ring
  omega

/-! ### Decoding -/

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- The number of descriptors for fixed walk length per unit slack and fixed port count can be
computed within any workspace bound that covers the slack. -/
theorem budget_descCount (m l N : ℕ) {d : α → ℕ}
    (hd : ComputableInSpace d encIn encNat Bs) (hb : d ≼ Bs) :
    ComputableInSpace (fun x => descCount m l N (d x)) encIn encNat Bs :=
  budget_natMul (budget_const 2) (budget_natMul (budget_const (kindCount m))
    (budget_natMul (budget_natMul (budget_const 2) hd) (budget_natMul hd
      (budget_natMul (budget_const N) (budget_natMul (budget_const N)
        (budget_natPow_constBase 614656 (budget_natMul (budget_const (4 * l)) hd)
          (.const_mul (4 * l) hb)))))))

/-- **The descriptor of a number**, within the budget. -/
theorem budget_descOfNat (m : ℕ) {N d c : α → ℕ} (hN : ComputableInSpace N encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) (hc : ComputableInSpace c encIn encNat Bs) :
    ComputableInSpace (fun x ↦ Desc.ofNat m (N x) (d x) (c x)) encIn encDesc Bs := by
  have h2 := budget_const (encIn := encIn) (Bs := Bs) (encB := encNat) 2
  have h2d := budget_natMul h2 hd
  have h₁ := budget_natDiv hc h2
  have h₂ := budget_natDiv h₁ (budget_const (encB := encNat) (kindCount m))
  have h₃ := budget_natDiv h₂ h2d
  have h₄ := budget_natDiv h₃ hd
  have h₅ := budget_natDiv h₄ hN
  exact encDesc_mk_budget (budget_natEq (budget_natMod hc h2) (budget_const 1))
    (budget_finite (encC := encDescKind m) (fun i ↦ (kindEquiv m).symm i)
      (budget_finMod (kindCount_pos m) h₁))
    (budget_natMod h₂ h2d) (budget_natMod h₃ hd) (budget_natMod h₄ hN) (budget_natMod h₅ hN)
    (budget_natDiv h₅ hN)

/-! ### Exponents, budgets and words -/

private theorem budget_lastBudget {M d a k : α → ℕ} (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x ↦ lastBudget (M x) (d x) 2 (lineOffset (a x) (k x))) encIn encNat
      Bs := by
  have hcut := budget_natAdd (budget_const (encB := encNat) 2) (budget_natMul
    (budget_const (encB := encNat) 8) (budget_natAdd (budget_natSub ha hk) (budget_natSub hk ha)))
  refine (budget_natSub (budget_natSub hM hd) (budget_natSub hcut hd)).of_enc_eq fun x ↦ ?_
  congr 1
  unfold lastBudget scaleCutoff lineOffset
  omega

variable {D : α → Desc m} {a M d l : α → ℕ}

/-- The exponent of the line of a descriptor, within the budget. -/
theorem budget_descExponent (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (D x).exponent (a x) (d x)) encIn encNat Bs :=
  budget_natSub (budget_natAdd ha (encDesc_offset_budget hD)) hd

/-- The test of the difference of a descriptor, within the budget. -/
theorem budget_descDiffLt (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ decide ((D x).diff < slackCount (M x) (lineOffset (a x)) (d x)
      ((D x).exponent (a x) (d x)))) encIn encBool Bs :=
  have hk := budget_descExponent hD ha hd
  budget_natLt (encDesc_diff_budget hD) (budget_natSub (budget_lastBudget hM hd ha hk)
    (budget_lastBudget hM (budget_natMul (budget_const 2) hd) ha hk))

private theorem budget_slackBudget (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ slackBudget (M x) (lineOffset (a x)) (d x)
      ((D x).exponent (a x) (d x)) (D x).diff) encIn encNat Bs :=
  budget_natSub (budget_natSub (budget_lastBudget hM hd ha (budget_descExponent hD ha hd))
    (budget_const 1)) (encDesc_diff_budget hD)

/-- The budget of the table that a descriptor reads, within the budget. -/
theorem budget_descBudget (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (D x).budget (a x) (M x) (d x)) encIn encNat Bs :=
  budget_natAdd (budget_slackBudget hD ha hM hd) (budget_ite (encDesc_sign_budget hD)
    (budget_const 1) (budget_const 0))

/-- The number of steps of the word of a descriptor, within the budget. -/
theorem budget_descSteps (hD : ComputableInSpace D encIn encDesc Bs)
    (hl : ComputableInSpace l encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hM : ComputableInSpace M encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (D x).steps (l x) (a x) (M x) (d x)) encIn encNat Bs :=
  budget_natMul (budget_const 2) (budget_natMul hl (budget_natSub hM
    (budget_natAdd (budget_slackBudget hD ha hM hd) (budget_const 1))))

/-- The test of the number of the word of a descriptor, within a budget that covers the number of
steps. -/
theorem budget_descWordLt (hD : ComputableInSpace D encIn encDesc Bs)
    (hl : ComputableInSpace l encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hM : ComputableInSpace M encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs)
    (hb : (fun x ↦ (D x).steps (l x) (a x) (M x) (d x)) ≼ Bs) :
    ComputableInSpace (fun x ↦ decide ((D x).word <
      614656 ^ (D x).steps (l x) (a x) (M x) (d x))) encIn encBool Bs :=
  budget_natLt (encDesc_word_budget hD)
    (budget_natPow_constBase 614656 (budget_descSteps hD hl ha hM hd) hb)

/-- **The word of a descriptor**, within a budget that covers the number of steps. With the wraps
of its letters it is `Desc.letters`. -/
theorem budget_descWord (hD : ComputableInSpace D encIn encDesc Bs)
    (hl : ComputableInSpace l encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hM : ComputableInSpace M encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs)
    (hb : (fun x ↦ (D x).steps (l x) (a x) (M x) (d x)) ≼ Bs) :
    ComputableInSpace
      (fun x ↦ wordOfNat 3 ((D x).steps (l x) (a x) (M x) (d x)) (D x).word) encIn (encWord 3) Bs :=
  budget_wordOfNat (budget_descSteps hD hl ha hM hd) hb (encDesc_word_budget hD)

/-! ### Admissibility of stored descriptors -/

-- Whether the task is a bin, is a copy bin, and admits product lines.
private def kindFlags {S : Type} : RowKind S → Bool × Bool × Bool
  | .bin => (true, false, false)
  | .copyBin _ => (false, true, true)
  | .pilotCorr i | .corr i | .score i => (false, false, decide (0 < i))

private def selectKind {S : Type} :
    DescKind S × (Bool × Bool × Bool) × Bool × Bool × Bool × Bool → Bool
  | (κ, (bin, copyBin, left), zero, inRange, atTask, atStage) =>
    match κ with
    | .prep => atTask
    | .direct => !bin && inRange
    | .product => left && inRange
    | .neg => copyBin && atStage
    | .exact => bin && zero && inRange
    | .copy _ _ => bin && !zero && inRange

private def DescKind.fitsData (κ : DescKind (Fin (m + 1))) (p : EstimatorParams)
    (τ : RowTaskData m) (k : ℕ) : Bool :=
  selectKind (κ, kindFlags τ.kind, decide (τ.stage = 0),
    decide (k ≤ p.roof) && decide (τ.stage ≤ k + p.pad), decide (k = τ.frame.a),
    decide (k = τ.stage))

private theorem DescKind.fitsData_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} (p : EstimatorParams) (τ : RowTask P HP) (k : ℕ)
    (κ : DescKind (Fin (HP.m + 1))) :
    κ.fitsData p (.ofTask τ) k = true ↔ κ.Fits p τ k := by
  rcases τ with ⟨F, l, kind, prep⟩
  cases kind
  case' bin => cases l
  case' pilotCorr i => cases i
  case' corr i => cases i
  case' score i => cases i
  all_goals
    cases κ <;>
      simp [DescKind.fitsData, RowTaskData.ofTask, RowFrameData.ofFrame, selectKind, kindFlags,
        DescKind.Fits, DescKind.line, lineSet, binRange, lineExponent, RowTask.leftKind,
        RowKind.leftFactor, and_comm, decide_eq_true_eq] <;> grind

private theorem budget_descKindFits (p : EstimatorParams) {τ : α → RowTaskData m}
    (hD : ComputableInSpace D encIn encDesc Bs)
    (hτ : ComputableInSpace τ encIn encRowTaskData Bs)
    (hd : ComputableInSpace d encIn encNat Bs)
    {roof : α → ℕ} (hroof : ComputableInSpace roof encIn encNat Bs) :
    ComputableInSpace (fun x =>
      (D x).kind.fitsData { p with roof := roof x } (τ x) ((D x).exponent (τ x).frame.a (d x)))
      encIn encBool Bs := by
  have ha := encRowFrameData_a_budget (encRowTaskData_frame_budget hτ)
  have hl := encRowTaskData_stage_budget hτ
  have hflags := budget_comp_linear (RowKind.cases_inSpace m (true, false, false)
    (budget_const (encB := encPair encBool (encPair encBool encBool)) (false, true, true))
    (budget_prod (budget_const false) (budget_prod (budget_const false)
      (budget_natLt (budget_const 0) (snd (encFinite (Fin 3)) encNat)))))
    (encRowTaskData_kind_budget hτ)
  have hk := budget_descExponent hD ha hd
  have hwindow := budget_boolAnd (budget_natLe hk hroof)
    (budget_natLe hl (budget_natAdd hk (budget_const p.pad)))
  have hz := budget_natEq hl (budget_const 0)
  have heqa := budget_natEq hk ha
  have heql := budget_natEq hk hl
  refine (budget_finite (encC := encBool) selectKind (budget_prod (encDesc_kind_budget hD)
    (budget_prod hflags (budget_prod hz (budget_prod hwindow (budget_prod heqa heql)))))).of_enc_eq
    fun x => ?_
  unfold DescKind.fitsData
  generalize (τ x).kind = kind
  cases kind <;> rfl

private def Desc.cappedSteps (D : Desc m) (l a M d : ℕ) : ℕ :=
  min (D.steps l a M d) (4 * l * d)

private theorem budget_cappedSteps (l : ℕ) (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x => (D x).cappedSteps l (a x) (M x) (d x)) encIn encNat Bs :=
  budget_natMin (budget_descSteps hD (budget_const l) ha hM hd)
    (budget_natMul (budget_const (4 * l)) hd)

private theorem cappedSteps_le (l : ℕ) (hslack : d ≼ Bs) :
    (fun x => (D x).cappedSteps l (a x) (M x) (d x)) ≼ Bs :=
  (BigOLe.of_le fun _ => min_le_right _ _).trans (.const_mul (4 * l) hslack)

/-- Test admissibility using stored task data. The word test caps its exponent so malformed
differences also use space linear in the slack. -/
def Desc.admissibleData (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (M d : ℕ) : Bool :=
  let a := τ.frame.a
  let k := D.exponent a d
  (decide (d ≤ a + D.offset) && D.kind.fitsData p τ k) &&
    (decide (D.diff < slackCount M (lineOffset a) d k) &&
      decide (D.word < 614656 ^ D.cappedSteps p.walk a M d))

/-- The stored test agrees with descriptor admissibility for any modulus. -/
theorem Desc.admissibleData_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ) :
    D.admissibleData p (.ofTask τ) M d = true ↔ D.Admissible p τ M d := by
  simp only [admissibleData, Bool.and_eq_true, decide_eq_true_eq, DescKind.fitsData_ofTask,
    admissible_iff]
  dsimp only [RowTaskData.ofTask, RowFrameData.ofFrame]
  refine and_congr_right fun _ => and_congr_right fun hdiff => ?_
  have hsteps : D.steps p.walk τ.frame.a M d ≤ 4 * p.walk * d := slackSteps_le hdiff
  rw [cappedSteps, min_eq_left hsteps]

/-- Descriptor admissibility uses a budget covering the slack and the stored arguments. -/
theorem budget_descAdmissible (p : EstimatorParams) {τ : α → RowTaskData m}
    (hD : ComputableInSpace D encIn encDesc Bs)
    (hτ : ComputableInSpace τ encIn encRowTaskData Bs)
    (hM : ComputableInSpace M encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs)
    (hslack : d ≼ Bs)
    {roof : α → ℕ} (hroof : ComputableInSpace roof encIn encNat Bs) :
    ComputableInSpace
      (fun x => (D x).admissibleData { p with roof := roof x } (τ x) (M x) (d x))
      encIn encBool Bs := by
  have ha := encRowFrameData_a_budget (encRowTaskData_frame_budget hτ)
  have hoffset := budget_natLe hd (budget_natAdd ha (encDesc_offset_budget hD))
  have hdiff := budget_descDiffLt hD ha hM hd
  have hpow := budget_natPow_constBase 614656 (budget_cappedSteps p.walk hD ha hM hd)
    (cappedSteps_le p.walk hslack)
  exact budget_boolAnd (budget_boolAnd hoffset (budget_descKindFits p hD hτ hd hroof))
    (budget_boolAnd hdiff (budget_natLt (encDesc_word_budget hD) hpow))

/-! ### Pure visit prelude -/

open Cslib.Probability NormalizedMoments

/-- Data prepared for a descriptor visit before any cursor motion. -/
structure DescVisitData where
  /-- The terminal exponent at which to check the visited endpoint. -/
  terminalExponent : ℕ
  /-- The budget of the table to visit. -/
  tableBudget : ℕ
  /-- The letters used for the terminal check. -/
  word : List (Letter 3)
  /-- The environment for the table to visit. -/
  environment : EnvData 3

noncomputable section

/-- Frame the binary terminal exponent, the binary table budget and the word before the moved
environment. -/
enc_structure encDescVisitData : DescVisitData where
  terminalExponent : encNat, tableBudget : encNat, word : (encWord 3), environment : (encEnvData 3)

end

/-- Prepare the table budget, word and moved environment without reading the cursor. -/
noncomputable def Desc.visitContext (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (M d P : ℕ) (σ : EnvData 3) : Option DescVisitData :=
  let word := wordOfNat 3 (D.cappedSteps p.walk τ.frame.a M d) D.word
  let b := DescKind.maskExponent τ.frame.a τ.frame.t D.kind
  if D.admissibleData p τ M d then
    some ⟨b, D.budget τ.frame.a M d, word, τ.frame.move P b word σ⟩
  else none

/-- Prepare a visit after testing admissibility, source and spectators. -/
noncomputable def Desc.visitPrelude (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (M d P : ℕ) (σ : EnvData 3) (x : ℕ) : Option DescVisitData :=
  (D.visitContext p τ M d P σ).filter fun visit => τ.frame.sourceFits P m visit.word σ x

/-- A successful prelude retains the exact context reconstructed without the cursor. -/
theorem Desc.visitContext_eq_some_of_visitPrelude {D : Desc m} {p : EstimatorParams}
    {τ : RowTaskData m} {M d P x : ℕ} {σ : EnvData 3} {v : DescVisitData}
    (h : D.visitPrelude p τ M d P σ x = some v) : D.visitContext p τ M d P σ = some v :=
  (Option.filter_eq_some_iff.mp h).1

open Classical in
/-- The stored context agrees with the mathematical walk before checking the source. -/
theorem Desc.visitContext_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ)
    (σ : Environment P 3) :
    D.visitContext p (.ofTask τ) M d P (ofEnv σ) =
      if D.Admissible p τ M d then
        some ⟨D.kind.mask τ.frame, D.budget τ.frame.a M d,
          wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word, ofEnv (D.move τ p.walk M d σ)⟩
      else none := by
  by_cases hadm : D.Admissible p τ M d
  · have ht := (D.admissibleData_ofTask p τ M d).2 hadm
    rw [visitContext, ht, ite_eq_left hadm]
    have hsteps : D.cappedSteps p.walk τ.frame.a M d = D.steps p.walk τ.frame.a M d :=
      min_eq_left hadm.steps_le
    change some (⟨D.kind.mask τ.frame, D.budget τ.frame.a M d,
      wordOfNat 3 (D.cappedSteps p.walk τ.frame.a M d) D.word,
      (RowFrameData.ofFrame τ.frame).move P (D.kind.mask τ.frame)
        (wordOfNat 3 (D.cappedSteps p.walk τ.frame.a M d) D.word)
        (ofEnv σ)⟩ : DescVisitData) = _
    rw [hsteps, RowFrameData.move_ofFrame]
    rfl
  · have ht : D.admissibleData p (.ofTask τ) M d = false :=
      Bool.eq_false_iff.mpr fun h => hadm ((D.admissibleData_ofTask p τ M d).1 h)
    simp [visitContext, ht, hadm]

open Classical in
/-- The pure prelude succeeds exactly when the descriptor and its source pass the semantic
tests. On success it supplies the descriptor's terminal exponent, budget, word and environment. -/
theorem Desc.visitPrelude_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ)
    (σ : Environment P 3) (x : ZMod P) :
    D.visitPrelude p (.ofTask τ) M d P (ofEnv σ) x.val =
      if D.Admissible p τ M d ∧
          τ.frame.SourceFits (copyBase P HP) (D.letters p.walk τ.frame.a M d) σ x then
        some ⟨D.kind.mask τ.frame, D.budget τ.frame.a M d,
          wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word, ofEnv (D.move τ p.walk M d σ)⟩
      else none := by
  rw [visitPrelude, visitContext_ofTask]
  by_cases hadm : D.Admissible p τ M d
  · simp only [hadm, true_and, ↓reduceIte, Option.filter_some, Desc.letters, numberedWord,
      RowTaskData.ofTask]
    rw [← RowFrameData.sourceFits_ofFrame (HP := HP) τ.frame]
    split_ifs <;> rfl
  · simp [hadm]

/-- Reconstruct the descriptor context within the common register budget covering the slack. -/
theorem budget_descVisitContext (p : EstimatorParams) {τ : α → RowTaskData m}
    {π : α → ℕ} {σ : α → EnvData 3} (hD : ComputableInSpace D encIn encDesc Bs)
    (hτ : ComputableInSpace τ encIn encRowTaskData Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) (hslack : d ≼ Bs)
    (hP : ComputableInSpace π encIn encNat Bs)
    (hσ : ComputableInSpace σ encIn (encEnvData 3) Bs)
    {roof : α → ℕ} (hroof : ComputableInSpace roof encIn encNat Bs) :
    ComputableInSpace
      (fun x => (D x).visitContext { p with roof := roof x } (τ x) (M x) (d x) (π x) (σ x))
      encIn (encOption encDescVisitData) Bs := by
  have hF := encRowTaskData_frame_budget hτ
  have ha := encRowFrameData_a_budget hF
  have hw := budget_wordOfNat (budget_cappedSteps p.walk hD ha hM hd) (cappedSteps_le p.walk hslack)
    (encDesc_word_budget hD) (J := 3)
  have hprep := budget_finite (encC := encBool)
    (fun κ : DescKind (Fin (m + 1)) => (κ.line 0).isNone) (encDesc_kind_budget hD)
  have hb : ComputableInSpace
      (fun x => DescKind.maskExponent (τ x).frame.a (τ x).frame.t (D x).kind) encIn encNat Bs :=
    (budget_ite hprep (encRowFrameData_t_budget hF) ha).of_enc_eq fun x => by
      cases (D x).kind <;> rfl
  have hread := budget_descBudget hD ha hM hd
  exact budget_ite (budget_descAdmissible p hD hτ hM hd hslack hroof)
    (budget_optionSome (encDescVisitData_mk_budget hb hread hw
      (RowFrameData.budget_move hF hP hb hw hσ))) (budget_const none)

/-- The pure prelude stays within the common register budget when that budget covers the slack.
The source check uses the word reconstructed without reading the cursor. -/
theorem budget_descVisitPrelude (p : EstimatorParams) {τ : α → RowTaskData m}
    {π v : α → ℕ} {σ : α → EnvData 3} (hD : ComputableInSpace D encIn encDesc Bs)
    (hτ : ComputableInSpace τ encIn encRowTaskData Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) (hslack : d ≼ Bs)
    (hP : ComputableInSpace π encIn encNat Bs) (hσ : ComputableInSpace σ encIn (encEnvData 3) Bs)
    (hv : ComputableInSpace v encIn encNat Bs)
    {roof : α → ℕ} (hroof : ComputableInSpace roof encIn encNat Bs) :
    ComputableInSpace
      (fun x => (D x).visitPrelude { p with roof := roof x } (τ x) (M x) (d x) (π x) (σ x) (v x))
      encIn (encOption encDescVisitData) Bs := by
  have hctx := budget_descVisitContext p hD hτ hM hd hslack hP hσ hroof
  have hw := encDescVisitData_word_budget (budget_optionGetD ⟨0, 0, [], default⟩ hctx)
  have hsource := RowFrameData.budget_sourceFits m (encRowTaskData_frame_budget hτ) hP hw hσ hv
  refine (budget_ite hsource hctx (budget_const none)).of_enc_eq fun x => ?_
  rcases hc : (D x).visitContext { p with roof := roof x } (τ x) (M x) (d x) (π x)
      (σ x) with _ | visit <;>
    simp [Desc.visitPrelude, Option.filter_some, hc]

/-! ### The first recursive call of a line -/

private def RowTaskData.hasPrep (τ : RowTaskData m) : Bool :=
  match τ.kind with
  | .score _ => false
  | _ => !τ.prep

/-- Select the first recursive row task of a line. An exact line reads a base edge instead. -/
def DescKind.firstRowTask (κ : DescKind (Fin (m + 1))) (τ : RowTaskData m)
    (rounds P k : ℕ) : Option (RowTaskData m) :=
  match κ with
  | .prep => if τ.hasPrep then some τ.preparation else none
  | .direct => some (τ.direct k)
  | .product => τ.resolveLeft rounds
  | .neg => some (τ.negative rounds)
  | .exact => none
  | .copy i j => some (τ.copy P k i j)

/-- The largest exponent stored in the row task and its frame. -/
@[expose] def RowTaskData.maxExponent (τ : RowTaskData m) : ℕ :=
  max τ.stage (max τ.frame.u (max τ.frame.a τ.frame.t))

private noncomputable def RowTaskData.suffixWidth (τ : RowTaskData m) : ℕ :=
  (encList encNat τ.frame.ss).length + (encList encNat τ.frame.st).length

/-- The long registers of a stored row task: one binary exponent width for all four
exponents, and the total encoded length of its two suffixes. -/
noncomputable def RowTaskData.frameCost (τ : RowTaskData m) : ℕ :=
  (encNat τ.maxExponent).length + τ.suffixWidth

/-- Frame cost is monotone in the largest exponent and the combined encoded suffix length. -/
theorem RowTaskData.frameCost_mono {parent child : RowTaskData m}
    (hexp : child.maxExponent ≤ parent.maxExponent)
    (hs : (encList encNat child.frame.ss).length + (encList encNat child.frame.st).length ≤
      (encList encNat parent.frame.ss).length + (encList encNat parent.frame.st).length) :
    child.frameCost ≤ parent.frameCost :=
  Nat.add_le_add (length_encNat_mono hexp) hs

/-- Compute the largest exponent without expanding any of its binary registers. -/
theorem RowTaskData.budget_maxExponent {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {task : α → RowTaskData m} (ht : ComputableInSpace task enc encRowTaskData S) :
    ComputableInSpace (fun x => (task x).maxExponent) enc encNat S := by
  let frame := encRowTaskData_frame_budget ht
  have maxSpace {a b : α → ℕ} (ha : ComputableInSpace a enc encNat S)
      (hb : ComputableInSpace b enc encNat S) :
      ComputableInSpace (fun x => max (a x) (b x)) enc encNat S :=
    (budget_ite (budget_natLe ha hb) hb ha).of_enc_eq fun x => by
      by_cases h : a x ≤ b x
      · simp [h]
      · simp [h, max_eq_left (Nat.le_of_not_ge h)]
  exact maxSpace (encRowTaskData_stage_budget ht)
    (maxSpace (encRowFrameData_u_budget frame)
      (maxSpace (encRowFrameData_a_budget frame) (encRowFrameData_t_budget frame)))

private theorem lengthOfEncoding_space {α : Type} (e : α ↪ List Bool) :
    ComputableInSpace (fun x => (e x).length) e encNat fun x => (e x).length :=
  (of_inO ComputableInO.lengthNat).of_encIn_eq e fun _ => rfl

/-- Compute the frame allowance's fixed part from the encoded exponents and suffixes. -/
theorem RowTaskData.budget_frameCost {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {task : α → RowTaskData m} (ht : ComputableInSpace task enc encRowTaskData S) :
    ComputableInSpace (fun x => (task x).frameCost) enc encNat S := by
  let frame := encRowTaskData_frame_budget ht
  exact budget_natAdd
    (budget_comp_linear (g := fun n : ℕ => (encNat n).length)
      (lengthOfEncoding_space encNat) (budget_maxExponent ht))
    (budget_natAdd
      (budget_comp_linear (g := fun l : List ℕ => (encList encNat l).length)
        (lengthOfEncoding_space (encList encNat)) (encRowFrameData_ss_budget frame))
      (budget_comp_linear (g := fun l : List ℕ => (encList encNat l).length)
        (lengthOfEncoding_space (encList encNat)) (encRowFrameData_st_budget frame)))

/-- A unit of clock pays for binary exponent growth and two framed suffix symbols. -/
noncomputable def RowTaskData.frameRate (m : ℕ) : ℕ := 4 * (encNat m).length + 4

/-- At least one bit can be charged per unit of table clock. -/
theorem RowTaskData.one_le_frameRate (m : ℕ) : 1 ≤ RowTaskData.frameRate m := by
  unfold RowTaskData.frameRate
  omega

/-- Bound the entire stored task by its long registers, the kind code, and fixed tags. -/
theorem RowTaskData.length_encRowTaskData_le (τ : RowTaskData m) :
    (encRowTaskData τ).length ≤ 14 * τ.frameCost +
      2 * (RowKind.encoding m τ.kind).length + 34 := by
  have he (k : ℕ) (hk : k ≤ τ.maxExponent) := length_encNat_mono hk
  have hstage := he τ.stage (by unfold maxExponent; omega)
  have hu := he τ.frame.u (by unfold maxExponent; omega)
  have ha := he τ.frame.a (by unfold maxExponent; omega)
  have ht := he τ.frame.t (by unfold maxExponent; omega)
  have hs : (encRole 3 τ.frame.source).length < 3 := by
    simpa [encRole] using length_encFinite_lt τ.frame.source
  have hr : (encRole 3 τ.frame.terminal).length < 3 := by
    simpa [encRole] using length_encFinite_lt τ.frame.terminal
  have hb : (encBool τ.prep).length = 1 := by cases τ.prep <;> rfl
  simp only [encRowTaskData_apply, encRowTaskDataFields, encRowFrameData_apply,
    encRowFrameDataFields, length_encPair, frameCost, suffixWidth, hb]
  omega

/-- The initial frame allowance can use the actual stored task length. -/
theorem RowTaskData.frameCost_le_length (τ : RowTaskData m) :
    τ.frameCost ≤ (encRowTaskData τ).length := by
  simp only [encRowTaskData_apply, encRowTaskDataFields, encRowFrameData_apply,
    encRowFrameDataFields, length_encPair, frameCost, suffixWidth, maxExponent, Nat.max_def]
  split <;> split <;> split <;> omega

private theorem frameGrowth_le {τ child : RowTaskData m} {d : ℕ} (hd : 0 < d)
    (h : child.maxExponent ≤ τ.maxExponent + d ∧
      child.suffixWidth ≤ τ.suffixWidth + (4 * (encNat m).length + 2)) :
    child.maxExponent ≤ τ.maxExponent + d ∧
      child.frameCost ≤ τ.frameCost + RowTaskData.frameRate m * d := by
  obtain ⟨he, hs⟩ := h
  refine ⟨he, ?_⟩
  have hw := (length_encNat_mono he).trans (length_encNat_add_le_add τ.maxExponent d)
  have hl := length_encNat_le_self d
  have hpay := Nat.mul_le_mul_left (4 * (encNat m).length + 2) (show 1 ≤ d by omega)
  rw [Nat.mul_one] at hpay
  unfold RowTaskData.frameCost RowTaskData.frameRate
  rw [show 4 * (encNat m).length + 4 = (4 * (encNat m).length + 2) + 2 by omega,
    Nat.add_mul]
  omega

private theorem copy_suffixWidth_le (τ : RowTaskData m) (P k : ℕ) (i j : Fin (m + 1)) :
    (τ.copy P k i j).suffixWidth ≤ τ.suffixWidth + (4 * (encNat m).length + 2) := by
  have hi := length_encNat_mono ((Nat.mod_le i.val P).trans (Nat.le_of_lt_succ i.isLt))
  have hj := length_encNat_mono ((Nat.mod_le j.val P).trans (Nat.le_of_lt_succ j.isLt))
  simp only [RowTaskData.suffixWidth, RowTaskData.copy, RowFrameData.childFrame, encList_cons,
    List.length_append, length_frame]
  omega

private theorem firstRowTask_growth_le (κ : DescKind (Fin (m + 1))) (τ : RowTaskData m)
    {rounds P k d : ℕ} (hk : k ≤ τ.frame.a + d) {child : RowTaskData m}
    (h : κ.firstRowTask τ rounds P k = some child) :
    child.maxExponent ≤ τ.maxExponent + d ∧
      child.suffixWidth ≤ τ.suffixWidth + (4 * (encNat m).length + 2) := by
  constructor
  all_goals
    cases κ with
    | prep =>
      simp only [DescKind.firstRowTask] at h
      split at h
      · cases h
        simp [RowTaskData.preparation, RowTaskData.maxExponent, RowTaskData.suffixWidth]
      · cases h
    | product =>
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [RowTaskData.left, RowTaskData.maxExponent, RowTaskData.suffixWidth, encList_nil,
        List.length_nil]
      omega
    | exact => cases h
    | neg =>
      cases h
      simp only [RowTaskData.negative, RowTaskData.maxExponent, RowTaskData.suffixWidth,
        RowFrameData.childFrame]
      omega
    | direct =>
      cases h
      simp only [RowTaskData.direct, RowTaskData.maxExponent, RowTaskData.suffixWidth,
        RowFrameData.childFrame]
      omega
    | copy i j =>
      cases h
      first
      | exact copy_suffixWidth_le τ P k i j
      | simp only [RowTaskData.copy, RowTaskData.maxExponent, RowFrameData.childFrame]
        omega

private theorem right_growth_le (τ : RowTaskData m) {k d : ℕ} (hk : k ≤ τ.frame.a + d) :
    (τ.right k).maxExponent ≤ τ.maxExponent + d ∧
      (τ.right k).suffixWidth ≤ τ.suffixWidth + (4 * (encNat m).length + 2) := by
  constructor <;>
    simp only [RowTaskData.right, RowTaskData.maxExponent, RowTaskData.suffixWidth,
      RowFrameData.childFrame, encList_nil, List.length_nil] <;> omega

/-- The first call selects the task used by the mathematical preparation or line. -/
theorem DescKind.firstRowTask_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (κ : DescKind (Fin (HP.m + 1))) (τ : RowTask P HP) (k : ℕ) :
    κ.firstRowTask (.ofTask τ) HP.k P k =
      (match κ with
      | .prep => if τ.hasPrep then some τ.preparation else none
      | .direct => some (τ.direct k)
      | .product => τ.leftKind.map τ.left
      | .neg => some τ.negative
      | .exact => none
      | .copy i j => some (τ.copy k i j)).map RowTaskData.ofTask := by
  cases κ with
  | prep =>
    have h : (RowTaskData.ofTask τ).hasPrep = τ.hasPrep := by
      rcases τ with ⟨_, _, kind, _⟩
      cases kind <;> rfl
    simp only [firstRowTask, h]
    split_ifs <;> rfl
  | direct => rfl
  | product => exact (RowTaskData.ofTask_resolveLeft τ).symm
  | neg => rfl
  | exact => rfl
  | copy i j => exact congrArg some (RowTaskData.ofTask_copy τ k i j).symm

/-- Select the first recursive row task within the budget for the stored task and line data. -/
theorem budget_firstRowTask (rounds : ℕ) {τ : α → RowTaskData m}
    {P k : α → ℕ} {κ : α → DescKind (Fin (m + 1))}
    (hτ : ComputableInSpace τ encIn encRowTaskData Bs)
    (hP : ComputableInSpace P encIn encNat Bs) (hk : ComputableInSpace k encIn encNat Bs)
    (hκ : ComputableInSpace κ encIn (encDescKind m) Bs) :
    ComputableInSpace (fun x => (κ x).firstRowTask (τ x) rounds (P x) (k x))
      encIn (encOption encRowTaskData) Bs := by
  have hnotScore := budget_comp_linear (RowKind.cases_inSpace m true
    (budget_const (encB := encBool) true)
    (budget_finite (fun t : Fin 3 => decide (t ≠ 2)) (fst (encFinite (Fin 3)) encNat)))
    (encRowTaskData_kind_budget hτ)
  have hprep := budget_boolAnd hnotScore (budget_boolNot (encRowTaskData_prep_budget hτ))
  let isKind (e : DescKind (Fin (m + 1))) :=
    budget_finite (encC := encBool) (fun c => decide (c = e)) hκ
  have hi := budget_finite (encC := encFinite (Fin (m + 1))) (fun
    | .copy i _ => i
    | _ => 0) hκ
  have hj := budget_finite (encC := encFinite (Fin (m + 1))) (fun
    | .copy _ j => j
    | _ => 0) hκ
  refine (budget_ite (isKind .prep)
    (budget_ite hprep (budget_optionSome (RowTaskData.budget_preparation hτ)) (budget_const none))
    (budget_ite (isKind .direct) (budget_optionSome (RowTaskData.budget_direct hτ hk))
      (budget_ite (isKind .product) (RowTaskData.budget_resolveLeft rounds hτ)
        (budget_ite (isKind .neg) (budget_optionSome (RowTaskData.budget_negative rounds hτ))
          (budget_ite (isKind .exact) (budget_const none)
            (budget_optionSome (RowTaskData.budget_copy hτ hP hk hi hj))))))).of_enc_eq fun x => ?_
  generalize κ x = kind
  cases kind
  case prep =>
    cases hrow : (τ x).kind <;> simp [DescKind.firstRowTask, RowTaskData.hasPrep, hrow]
  all_goals simp [DescKind.firstRowTask]

/-- The runtime arguments of a recursive row lookup, reconstructed from its caller. -/
structure RowCallData (m : ℕ) where
  /-- The child task. -/
  task : RowTaskData m
  /-- The child's table budget. -/
  clock : ℕ
  /-- The environment for the lookup. -/
  environment : EnvData 3
  /-- The requested outgoing port. -/
  port : ℕ

noncomputable section

/-- Frame the stored task, binary clock and moved environment before the binary port. -/
enc_structure encRowCallData : RowCallData m where
  task : (encRowTaskData (m := m)), clock : encNat, environment : (encEnvData 3), port : encNat

end

/-- Reconstruct the first recursive lookup of a descriptor from its caller, without a cursor.
The cursor operation performs the source and terminal checks separately. -/
noncomputable def Desc.firstRowCall (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) : Option (RowCallData m) := do
  let visit ← D.visitContext p τ M d P σ
  (D.kind.firstRowTask τ rounds P (D.exponent τ.frame.a d)).map fun child =>
    ⟨child, visit.tableBudget, visit.environment, D.left % N⟩

/-- On an admissible descriptor the first lookup uses the selected child task, the moved
environment and the descriptor's reduced budget. -/
theorem Desc.firstRowCall_of_admissible {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N M d : ℕ} [Fact P.Prime] (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (σ : Environment P 3) (h : D.Admissible p τ M d) :
    D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
      (D.kind.firstRowTask (.ofTask τ) HP.k P (D.exponent τ.frame.a d)).map fun child =>
        ⟨child, D.budget τ.frame.a M d, ofEnv (D.move τ p.walk M d σ), D.left % N⟩ := by
  rw [firstRowCall, visitContext_ofTask, ite_eq_left h]
  rfl

/-- A successful first lookup comes from a successfully prepared descriptor visit. -/
theorem Desc.visitContext_isSome_of_firstRowCall (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.firstRowCall p τ rounds N M d P σ = some r) :
    (D.visitContext p τ M d P σ).isSome := by
  obtain ⟨visit, hv, _⟩ := Option.bind_eq_some_iff.mp h
  exact Option.isSome_iff_exists.mpr ⟨visit, hv⟩

/-- The selected lookup uses the smaller table budget from the admissible descriptor. -/
theorem Desc.firstRowCall_budget_add_slack_le (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.firstRowCall p τ rounds N M d P σ = some r) :
    r.clock + d ≤ M := by
  simp only [firstRowCall, visitContext] at h
  split at h
  · rename_i hvalid
    simp only [bind, Option.bind_some] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [admissibleData, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    exact D.budget_add_slack_le hvalid.2.1
  · simp at h

/-- Reconstruct a call's arguments within the common register budget covering the slack. -/
theorem budget_firstRowCall (p : EstimatorParams) (rounds N : ℕ) {τ : α → RowTaskData m}
    {π : α → ℕ} {σ : α → EnvData 3} (hD : ComputableInSpace D encIn encDesc Bs)
    (hτ : ComputableInSpace τ encIn encRowTaskData Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) (hslack : d ≼ Bs)
    (hP : ComputableInSpace π encIn encNat Bs)
    (hσ : ComputableInSpace σ encIn (encEnvData 3) Bs)
    {roof : α → ℕ} (hroof : ComputableInSpace roof encIn encNat Bs) :
    ComputableInSpace (fun x => (D x).firstRowCall { p with roof := roof x } (τ x)
      rounds N (M x) (d x) (π x) (σ x))
      encIn (encOption encRowCallData) Bs := by
  have hv := budget_descVisitContext p hD hτ hM hd hslack hP hσ hroof
  have ha := encRowFrameData_a_budget (encRowTaskData_frame_budget hτ)
  have hc := budget_firstRowTask rounds hτ hP (budget_descExponent hD ha hd)
    (encDesc_kind_budget hD)
  have hvisit := budget_optionGetD ⟨0, 0, [], default⟩ hv
  have hchild := budget_optionGetD ⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩ hc
  have hport := budget_natMod (encDesc_left_budget hD) (budget_const N)
  have hs := encRowCallData_mk_budget hchild (encDescVisitData_tableBudget_budget hvisit)
    (encDescVisitData_environment_budget hvisit) hport
  refine (budget_ite (budget_boolAnd (budget_optionIsSome hv) (budget_optionIsSome hc))
    (budget_optionSome hs) (budget_const none)).of_enc_eq fun x => ?_
  cases hv' : (D x).visitContext { p with roof := roof x } (τ x) (M x) (d x) (π x) (σ x) <;>
    cases hc' : (D x).kind.firstRowTask (τ x) rounds (π x)
      ((D x).exponent (τ x).frame.a (d x)) <;>
    simp [Desc.firstRowCall, hv', hc']

/-- The kinds that read a single previous-table port at the current cursor. -/
def DescKind.readsSinglePort {S : Type} : DescKind S → Bool
  | .prep | .direct | .neg => true
  | _ => false

@[simp] theorem DescKind.readsSinglePort_iff {S : Type} (kind : DescKind S) :
    kind.readsSinglePort ↔ kind = .prep ∨ kind = .direct ∨ kind = .neg := by
  cases kind <;> simp [DescKind.readsSinglePort]

/-- Reconstruct a single-port value request at the same cursor. The actual endpoint check
is performed by the calling descriptor procedure. -/
noncomputable def Desc.singlePortCall {m : ℕ} (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) : Option (RowCallData m) :=
  if D.kind.readsSinglePort && D.right % N == 0 then D.firstRowCall p τ rounds N M d P σ else none

/-- The single-port lookup selects the first child when the kind and unused port agree. -/
theorem Desc.singlePortCall_eq {m : ℕ} (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) :
    D.singlePortCall p τ rounds N M d P σ =
      if D.kind.readsSinglePort && D.right % N == 0 then D.firstRowCall p τ rounds N M d P σ
      else none := by
  unfold singlePortCall
  rfl

/-- The reconstruction runs within the same register budget as the first descriptor call. -/
theorem budget_singlePortCall {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (p : EstimatorParams) (rounds N : ℕ) {D : α → Desc m} {τ : α → RowTaskData m}
    {M d P : α → ℕ} {σ : α → EnvData 3} (hD : ComputableInSpace D enc encDesc S)
    (hτ : ComputableInSpace τ enc encRowTaskData S) (hM : ComputableInSpace M enc encNat S)
    (hd : ComputableInSpace d enc encNat S) (hs : d ≼ S) (hP : ComputableInSpace P enc encNat S)
    (hσ : ComputableInSpace σ enc (encEnvData 3) S)
    {roof : α → ℕ} (hroof : ComputableInSpace roof enc encNat S) :
    ComputableInSpace (fun x =>
      (D x).singlePortCall { p with roof := roof x } (τ x) rounds N (M x) (d x) (P x) (σ x))
      enc (encOption encRowCallData) S := by
  have hk := budget_finite (encC := encBool) DescKind.readsSinglePort (encDesc_kind_budget hD)
  have hright := budget_natMod (encDesc_right_budget hD) (budget_const N)
  have hz := budget_natEq hright (budget_const 0)
  refine (budget_ite (budget_boolAnd hk hz)
    (budget_firstRowCall p rounds N hD hτ hM hd hs hP hσ hroof)
    (budget_const none)).of_enc_eq fun x => ?_
  simp [Desc.singlePortCall]

/-- Reconstruct the right lookup of a product. The caller must first reach an accepted midpoint.
Both children use the same moved environment and table budget. -/
noncomputable def Desc.secondRowCall (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) : Option (RowCallData m) :=
  if D.kind = .product then
    (D.firstRowCall p τ rounds N M d P σ).map fun first =>
      ⟨τ.right (D.exponent τ.frame.a d), first.clock, first.environment, D.right % N⟩
  else none

/-- In a product the second lookup uses the right task and port at the first lookup's reduced
budget and moved environment. -/
theorem Desc.secondRowCall_of_product (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (h : D.kind = .product) :
    D.secondRowCall p τ rounds N M d P σ =
      (D.firstRowCall p τ rounds N M d P σ).map fun first =>
        ⟨τ.right (D.exponent τ.frame.a d), first.clock, first.environment, D.right % N⟩ :=
  ite_eq_left h

/-- The right lookup shares the reduced clock of the left lookup. -/
theorem Desc.secondRowCall_budget_add_slack_le (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.secondRowCall p τ rounds N M d P σ = some r) :
    r.clock + d ≤ M := by
  by_cases hk : D.kind = .product
  · rw [D.secondRowCall_of_product p τ rounds N M d P σ hk] at h
    obtain ⟨first, hfirst, rfl⟩ := Option.map_eq_some_iff.mp h
    exact D.firstRowCall_budget_add_slack_le p τ rounds N M d P σ (r := first) hfirst
  · simp [secondRowCall, hk] at h

private theorem exponent_le_add_slack (D : Desc m) {d : ℕ} (a : ℕ) (h : D.offset < 2 * d) :
    D.exponent a d ≤ a + d := by
  unfold Desc.exponent
  omega

/-- The first lookup increases the largest exponent by at most the slack and the frame cost
by at most the frame rate times the slack. -/
theorem Desc.firstRowCall_growth_le (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (hoff : D.offset < 2 * d) (h : D.firstRowCall p τ rounds N M d P σ = some r) :
    r.task.maxExponent ≤ τ.maxExponent + d ∧
      r.task.frameCost ≤ τ.frameCost + RowTaskData.frameRate m * d := by
  obtain ⟨visit, _, hrow⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨child, hchild, rfl⟩ := Option.map_eq_some_iff.mp hrow
  exact frameGrowth_le (by omega)
    (firstRowTask_growth_le D.kind τ (exponent_le_add_slack D _ hoff) hchild)

/-- The product's right lookup obeys the same exponent and frame-cost bounds as the first lookup. -/
theorem Desc.secondRowCall_growth_le (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (hoff : D.offset < 2 * d) (h : D.secondRowCall p τ rounds N M d P σ = some r) :
    r.task.maxExponent ≤ τ.maxExponent + d ∧
      r.task.frameCost ≤ τ.frameCost + RowTaskData.frameRate m * d := by
  unfold secondRowCall at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact frameGrowth_le (by omega) (right_growth_le τ (exponent_le_add_slack D _ hoff))
  · cases h

/-- The first lookup's moved environment is stored using canonical field representatives. -/
theorem Desc.firstRowCall_environment (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d : ℕ) {P : ℕ} [Fact P.Prime] (σ : Environment P 3)
    {r : RowCallData m} (h : D.firstRowCall p τ rounds N M d P (ofEnv σ) = some r) :
    ∃ σ' : Environment P 3, r.environment = ofEnv σ' := by
  obtain ⟨visit, hv, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
  unfold visitContext at hv
  split at hv
  · cases hv
    rw [RowFrameData.move_ofEnv]
    exact ⟨_, rfl⟩
  · cases hv

/-- The product's right lookup has the same canonical field environment as its first lookup. -/
theorem Desc.secondRowCall_environment (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d : ℕ) {P : ℕ} [Fact P.Prime] (σ : Environment P 3)
    {r : RowCallData m} (h : D.secondRowCall p τ rounds N M d P (ofEnv σ) = some r) :
    ∃ σ' : Environment P 3, r.environment = ofEnv σ' := by
  unfold secondRowCall at h
  split at h
  · obtain ⟨first, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact D.firstRowCall_environment p τ rounds N M d σ (r := first) hr
  · cases h

/-- A first lookup uses the descriptor's left port reduced modulo the port cap. -/
theorem Desc.firstRowCall_port (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.firstRowCall p τ rounds N M d P σ = some r) : r.port = D.left % N := by
  obtain ⟨_, _, hrow⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hrow
  rfl

/-- A right lookup uses the descriptor's right port reduced modulo the port cap. -/
theorem Desc.secondRowCall_port (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.secondRowCall p τ rounds N M d P σ = some r) : r.port = D.right % N := by
  unfold secondRowCall at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · cases h

private theorem firstRowTask_depth_le (kind : DescKind (Fin (m + 1))) (τ : RowTaskData m)
    (rounds P k bound : ℕ) {child : RowTaskData m}
    (hbase : 20 + 8 * rounds ≤ bound) (hkind : τ.kind.depth rounds ≤ bound)
    (h : kind.firstRowTask τ rounds P k = some child) : child.kind.depth rounds ≤ bound := by
  cases kind with
  | prep =>
    simp only [DescKind.firstRowTask] at h
    split at h
    · cases h
      exact hkind
    · cases h
  | product =>
    obtain ⟨_, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd := RowKind.depth_leftFactor_add_two_le hk
    exact (Nat.le_of_add_right_le hd).trans hkind
  | exact => cases h
  | neg | direct | copy =>
    cases h
    simp only [RowTaskData.negative, RowTaskData.direct, RowTaskData.copy, RowKind.depth]
    omega

/-- First row lookups preserve a common upper bound on kind depth. -/
theorem Desc.firstRowCall_depth_le (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P bound : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (hbase : 20 + 8 * rounds ≤ bound) (hkind : τ.kind.depth rounds ≤ bound)
    (h : D.firstRowCall p τ rounds N M d P σ = some r) : r.task.kind.depth rounds ≤ bound := by
  obtain ⟨_, _, hrow⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hchild, rfl⟩ := Option.map_eq_some_iff.mp hrow
  exact firstRowTask_depth_le D.kind τ rounds P _ bound hbase hkind hchild

/-- The product's right lookup uses the fixed bin kind. -/
theorem Desc.secondRowCall_kind (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.secondRowCall p τ rounds N M d P σ = some r) : r.task.kind = .bin := by
  unfold secondRowCall at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · cases h

/-- Reconstruct the right lookup within the common register budget covering the slack. -/
theorem budget_secondRowCall (p : EstimatorParams) (rounds N : ℕ) {τ : α → RowTaskData m}
    {π : α → ℕ} {σ : α → EnvData 3} (hD : ComputableInSpace D encIn encDesc Bs)
    (hτ : ComputableInSpace τ encIn encRowTaskData Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) (hslack : d ≼ Bs)
    (hP : ComputableInSpace π encIn encNat Bs)
    (hσ : ComputableInSpace σ encIn (encEnvData 3) Bs)
    {roof : α → ℕ} (hroof : ComputableInSpace roof encIn encNat Bs) :
    ComputableInSpace (fun x => (D x).secondRowCall { p with roof := roof x } (τ x)
      rounds N (M x) (d x) (π x) (σ x))
      encIn (encOption encRowCallData) Bs := by
  have hf := budget_firstRowCall p rounds N hD hτ hM hd hslack hP hσ hroof
  have hfirst := budget_optionGetD ⟨⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩, 0, default, 0⟩ hf
  have hk := budget_descExponent hD (encRowFrameData_a_budget (encRowTaskData_frame_budget hτ)) hd
  have hr := encRowCallData_mk_budget (RowTaskData.budget_right hτ hk)
    (encRowCallData_clock_budget hfirst) (encRowCallData_environment_budget hfirst)
    (budget_natMod (encDesc_right_budget hD) (budget_const N))
  have hprod := budget_finite (encC := encBool)
    (fun c : DescKind (Fin (m + 1)) => decide (c = .product)) (encDesc_kind_budget hD)
  refine (budget_ite (budget_boolAnd hprod (budget_optionIsSome hf))
    (budget_optionSome hr) (budget_const none)).of_enc_eq fun x => ?_
  cases he : (D x).firstRowCall { p with roof := roof x } (τ x) rounds N
      (M x) (d x) (π x) (σ x) <;>
    simp [Desc.secondRowCall, he]

/-- Test the midpoint using the left lookup's frame and moved environment, before invoking the
right lookup. No descriptor word is applied at this intermediate vertex. -/
def RowCallData.acceptsMidpoint (r : RowCallData m) (P z : ℕ) : Bool :=
  r.task.frame.terminalFits P m r.task.stage [] r.environment z

/-- The runtime midpoint test uses the stored task's terminal mask at its stage. -/
theorem RowCallData.acceptsMidpoint_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (τ : RowTask P HP) (σ : Environment P 3) (z : ZMod P) (clock port : ℕ) :
    (⟨.ofTask τ, clock, ofEnv σ, port⟩ : RowCallData HP.m).acceptsMidpoint P z.val = true ↔
      τ.frame.Y (copyBase P HP) τ.stage σ z := by
  change (RowFrameData.ofFrame τ.frame).terminalFits P HP.m τ.stage [] (ofEnv σ) z.val = true ↔ _
  rw [RowFrameData.terminalFits_ofFrame (HP := HP)]
  simp [RowFrame.TerminalFits, ChannelFits]

/-- The left lookup tests the filter in the mathematical product line. -/
theorem RowCallData.acceptsMidpoint_of_left {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (τ : RowTask P HP) (κ : RowKind (Fin (HP.m + 1)))
    (σ : Environment P 3) (z : ZMod P) (clock port : ℕ) :
    (⟨.ofTask (τ.left κ), clock, ofEnv σ, port⟩ : RowCallData HP.m).acceptsMidpoint P z.val =
        true ↔ τ.leftFrame.Y (copyBase P HP) τ.stage σ z :=
  RowCallData.acceptsMidpoint_ofTask _ σ z clock port

/-- Test the midpoint within the common register budget. -/
theorem budget_acceptsMidpoint {r : α → RowCallData m} {P z : α → ℕ}
    (hr : ComputableInSpace r encIn encRowCallData Bs)
    (hP : ComputableInSpace P encIn encNat Bs) (hz : ComputableInSpace z encIn encNat Bs) :
    ComputableInSpace (fun x => (r x).acceptsMidpoint (P x) (z x)) encIn encBool Bs :=
  let ht := encRowCallData_task_budget hr
  RowFrameData.budget_terminalFits m (encRowTaskData_frame_budget ht) hP
    (encRowTaskData_stage_budget ht) (budget_const []) (encRowCallData_environment_budget hr) hz

end Matrix.HierarchyParams.H4RankEnvironment
