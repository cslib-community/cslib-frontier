/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Tasks
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentNumbers
import Mathlib.Tactic.Ring

/-!
# Environments as natural numbers

A channel of the rank environment is stored as the representatives of its offset and of its frame
vector. The moves of channels by words with wraps, the tests of words, the masks, the sides, the
padded identifiers and the symbols of vertices are functions on these numbers, with arithmetic
modulo `P`. Here are these functions with their correctness. They are the data on which the
calls of the estimator's digit specifications operate.

`Estimator/EnvironmentCode` stores an environment as one flat list of 24 coordinates, to enumerate
environments; the data here keep the channel structure, so that a word moves and tests each channel
on its own.

## Main definitions

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.ChannelData`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.EnvData`: channels and
  environments as numbers.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.toChannel`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.ofChannel`: the channel of data
  and the data of a channel.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.IsChannelData`: the data of
  channels.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.wordData`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.fitsData`: the move by a word and
  the test of a word.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.retainsData`: the test of an
  identifier.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.sideData`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.identifierData`: sides and padded
  identifiers.

## Main results

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.toChannel_ofChannel`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.ofChannel_toChannel`: channels
  are their data.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.wordData_ofChannel`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.fitsData_ofChannel`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.retainsData_ofChannel`: the
  operations on the data of a channel.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.pairMoveData_ofEnv`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.pairFitsData_ofEnv`: the
  operations on the data of an environment.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.sideData_eq_side`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.identifierData_val`: sides and
  identifiers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability RotationMap Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams NormalizedMoments
open scoped BigOperators

variable {P J : ℕ}

/-! ### Data -/

/-- A vector of four naturals. -/
abbrev VecData : Type := Fin 4 → ℕ

/-- A channel as numbers: the offset and the frame vector. -/
abbrev ChannelData : Type := VecData × VecData

/-- An environment as numbers. -/
abbrev EnvData (J : ℕ) : Type := Fin J → ChannelData

/-- The vector modulo `P` of numbers. -/
@[expose] def VecData.toVec (P : ℕ) (v : VecData) : Fin 4 → ZMod P := fun i ↦ (v i : ZMod P)

/-- The representatives of a vector modulo `P`. -/
@[expose] def vecData (v : Fin 4 → ZMod P) : VecData := fun i ↦ (v i).val

theorem toVec_vecData [NeZero P] (v : Fin 4 → ZMod P) : (vecData v).toVec P = v :=
  funext fun i ↦ ZMod.natCast_zmod_val (v i)

theorem vecData_toVec {v : VecData} (h : ∀ i, v i < P) : vecData (v.toVec P) = v :=
  funext fun i ↦ ZMod.val_cast_of_lt (h i)

open Classical in
/-- The channel of data. If the frame vector is zero, it is replaced by some frame. -/
@[expose] noncomputable def toChannel (P : ℕ) [Fact P.Prime] : ChannelData → FrameChannel P 4 1
  | (a, f) => (a.toVec P, if h : f.toVec P ≠ 0 then Frame.equivNeZero.symm ⟨f.toVec P, h⟩
    else Classical.arbitrary _)

/-- The data of a channel. -/
@[expose] def ofChannel : FrameChannel P 4 1 → ChannelData
  | (a, F) => (vecData a, vecData (F.val 0))

/-- The data of a channel: numbers below `P`, with a frame vector that is not zero. -/
@[expose] def IsChannelData (P : ℕ) : ChannelData → Prop
  | (a, f) => (∀ i, a i < P) ∧ (∀ i, f i < P) ∧ ∃ i, f i ≠ 0

instance (P : ℕ) (d : ChannelData) : Decidable (IsChannelData P d) := by
  unfold IsChannelData
  infer_instance

section Conversion

variable [Fact P.Prime]

/-- A channel is the channel of its data. -/
theorem toChannel_ofChannel (A : FrameChannel P 4 1) : toChannel P (ofChannel A) = A := by
  obtain ⟨a, F⟩ := A
  have h : F.val 0 ≠ 0 := (Frame.equivNeZero F).property
  have h' : (vecData (F.val 0)).toVec P ≠ 0 := by rwa [toVec_vecData]
  refine Prod.ext (toVec_vecData a) ?_
  change (if h : (vecData (F.val 0)).toVec P ≠ 0 then _ else _) = F
  rw [dite_eq_left h', Equiv.symm_apply_eq]
  exact Subtype.ext (toVec_vecData (F.val 0))

theorem isChannelData_ofChannel (A : FrameChannel P 4 1) : IsChannelData P (ofChannel A) := by
  obtain ⟨a, F⟩ := A
  have h : F.val 0 ≠ 0 := (Frame.equivNeZero F).property
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨fun i ↦ ZMod.val_lt _, fun i ↦ ZMod.val_lt _, i, fun h0 ↦ hi ((ZMod.val_eq_zero _).1 h0)⟩

/-- The data of the channel of data. -/
theorem ofChannel_toChannel {d : ChannelData} (h : IsChannelData P d) :
    ofChannel (toChannel P d) = d := by
  obtain ⟨a, f⟩ := d
  obtain ⟨ha, hf, i, hi⟩ := h
  have h' : f.toVec P ≠ 0 := fun h0 ↦ hi <| by
    have := congrFun h0 i
    rwa [VecData.toVec, Pi.zero_apply, ZMod.natCast_eq_zero_iff, ← Nat.modEq_zero_iff_dvd,
      Nat.ModEq, Nat.mod_eq_of_lt (hf i), Nat.zero_mod] at this
  rw [toChannel, dite_eq_left h', ofChannel, vecData_toVec ha]
  exact congrArg (Prod.mk a) (vecData_toVec hf)

/-- The channels are the data of channels. -/
@[expose] noncomputable def channelDataEquiv :
    FrameChannel P 4 1 ≃ {d : ChannelData // IsChannelData P d} where
  toFun A := ⟨ofChannel A, isChannelData_ofChannel A⟩
  invFun d := toChannel P d.val
  left_inv := toChannel_ofChannel
  right_inv d := Subtype.ext (ofChannel_toChannel d.property)

end Conversion

/-- The environment of data. -/
@[expose] noncomputable def toEnv (P : ℕ) [Fact P.Prime] (d : EnvData J) : Environment P J :=
  fun j ↦ toChannel P (d j)

/-- The data of an environment. -/
@[expose] def ofEnv (σ : Environment P J) : EnvData J := fun j ↦ ofChannel (σ j)

theorem toEnv_ofEnv [Fact P.Prime] (σ : Environment P J) : toEnv P (ofEnv σ) = σ :=
  funext fun j ↦ toChannel_ofChannel (σ j)

theorem ofEnv_toEnv [Fact P.Prime] {d : EnvData J} (h : ∀ j, IsChannelData P (d j)) :
    ofEnv (toEnv P d) = d :=
  funext fun j ↦ ofChannel_toChannel (h j)

/-! ### Arithmetic modulo `P` -/

/-- The remainder modulo `P`, which is zero for `P = 0`. -/
@[expose] def modData (P x : ℕ) : ℕ := if P = 0 then 0 else x % P

theorem modData_le (P x : ℕ) : modData P x ≤ P := by
  unfold modData
  split_ifs with h
  · exact Nat.zero_le _
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

theorem modData_eq [NeZero P] (x : ℕ) : modData P x = ((x : ZMod P)).val := by
  rw [modData, ite_eq_right (NeZero.ne P), ZMod.val_natCast]

/-- The positive part of `g · v + c + L z`. -/
@[expose] def posPart (L : ℕ) (g : Fin 4 → ℤ) (c z : ℤ) (v : VecData) : ℕ :=
  ∑ i, (g i).toNat * v i + c.toNat + z.toNat * L

/-- The negative part of `g · v + c + L z`. -/
@[expose] def negPart (L : ℕ) (g : Fin 4 → ℤ) (c z : ℤ) (v : VecData) : ℕ :=
  posPart L (fun i ↦ -g i) (-c) (-z) v

theorem posPart_sub_negPart (L : ℕ) (g : Fin 4 → ℤ) (c z : ℤ) (v : VecData) :
    (posPart L g c z v : ℤ) - negPart L g c z v = ∑ i, g i * (v i : ℤ) + c + L * z := by
  have h (x : ℤ) : x = (x.toNat : ℤ) - ((-x).toNat : ℤ) := (Int.toNat_sub_toNat_neg x).symm
  have hs : ∑ i, g i * (v i : ℤ) =
      ∑ i, ((g i).toNat : ℤ) * (v i : ℤ) - ∑ i, ((-g i).toNat : ℤ) * (v i : ℤ) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [← sub_mul, ← h]
  rw [hs, negPart, posPart, posPart]
  conv_rhs => rw [h c, h z]
  push_cast
  ring

/-- The number `g · v + c + L z` modulo `P`. -/
@[expose] def combData (P L : ℕ) (g : Fin 4 → ℤ) (c z : ℤ) (v : VecData) : ℕ :=
  modData P (posPart L g c z v + (P - modData P (negPart L g c z v)))

theorem combData_eq [NeZero P] (L : ℕ) (g : Fin 4 → ℤ) (c z : ℤ) (v : VecData) :
    combData P L g c z v = ((∑ i, g i * (v i : ℤ) + c + L * z : ℤ) : ZMod P).val := by
  rw [combData, modData_eq, ← posPart_sub_negPart]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub (modData_le _ _), modData_eq, ZMod.natCast_zmod_val]
  simp [sub_eq_add_neg]

/-- The test that `g · v + c + L z` lies in `{0, …, L - 1}`. -/
@[expose] def inBoxData (L : ℕ) (g : Fin 4 → ℤ) (c z : ℤ) (v : VecData) : Bool :=
  decide (negPart L g c z v ≤ posPart L g c z v) &&
    decide (posPart L g c z v < negPart L g c z v + L)

theorem inBoxData_iff (L : ℕ) (g : Fin 4 → ℤ) (c z : ℤ) (v : VecData) :
    inBoxData L g c z v = true ↔ 0 ≤ ∑ i, g i * (v i : ℤ) + c + L * z ∧
      ∑ i, g i * (v i : ℤ) + c + L * z < L := by
  rw [inBoxData, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, ← posPart_sub_negPart]
  omega

/-! ### Moves -/

/-- The matrix and the translation of a step that moves channel `j`. -/
@[expose] def stepMove (j : Fin J) :
    Step J → Option ((Fin 4 → Fin 4 → ℤ) × (Fin 4 → ℤ))
  | .inl (.inl ⟨i, k⟩, b) =>
    if i = j then
      some ((signedMove (affineGenerator 4 k) b).1.val, (signedMove (affineGenerator 4 k) b).2)
    else none
  | _ => none

/-- Data of a channel of side `L`, moved by the matrix `g`, the translation `c` and the wrap `z`. -/
@[expose] def affineData (P L : ℕ) (g : Fin 4 → Fin 4 → ℤ) (c z : Fin 4 → ℤ) :
    ChannelData → ChannelData
  | (a, f) => (fun i ↦ combData P L (g i) (c i) (z i) a, fun i ↦ combData P L (g i) 0 0 f)

/-- Data of channel `j` of side `L` after a step with a wrap. -/
@[expose] def stepData (P L : ℕ) (j : Fin J) (d : ChannelData) : WrappedStep J → ChannelData
  | (e, z) =>
    match stepMove j e with
    | some (g, c) => affineData P L g c z d
    | none => d

/-- Data of channel `j` of side `L` after a word of steps with wraps. -/
@[expose] def wordData (P L : ℕ) (j : Fin J) (l : List (WrappedStep J)) (d : ChannelData) :
    ChannelData :=
  l.foldl (stepData P L j) d

/-- The value of data of a channel at the identifier `y`. -/
@[expose] def evalData (P y : ℕ) : ChannelData → VecData
  | (a, f) => fun i ↦ modData P (a i + y * f i)

/-- The test of channel `j` for a step with a wrap, on data. -/
@[expose] def stepFitsData (P L : ℕ) (j : Fin J) (y : ℕ) (d : ChannelData) :
    WrappedStep J → Bool
  | (.inl (.inl ⟨i, k⟩, b), z) =>
    decide (i ≠ j) || decide (∀ r, inBoxData L ((signedMove (affineGenerator 4 k) b).1.val r)
      ((signedMove (affineGenerator 4 k) b).2 r) (z r) (evalData P y d) = true)
  | (_, z) => decide (z = 0)

/-- A step of the test of a word, with the channel moved so far and the test so far. -/
@[expose] def fitsStepData (P L : ℕ) (j : Fin J) (y : ℕ) :
    Bool × ChannelData → WrappedStep J → Bool × ChannelData
  | (b, d), e => (b && stepFitsData P L j y d e, stepData P L j d e)

/-- The test of channel `j` for a word of steps with wraps, on data. -/
@[expose] def fitsData (P L : ℕ) (j : Fin J) (y : ℕ) (l : List (WrappedStep J))
    (d : ChannelData) : Bool :=
  (l.foldl (fitsStepData P L j y) (true, d)).1

/-- The test of an identifier with the box of side `L`, on data. -/
@[expose] def retainsData (P L y : ℕ) (d : ChannelData) : Bool :=
  decide (∀ i, evalData P y d i < L)

private theorem intCast_mulVec_apply (g : SpecialLinearGroup (Fin 4) ℤ) (v : Fin 4 → ZMod P)
    (i : Fin 4) :
    ((SpecialLinearGroup.map (Int.castRingHom (ZMod P)) g : Matrix _ _ (ZMod P)) *ᵥ v) i =
      ∑ k, ((g.val i k : ℤ) : ZMod P) * v k :=
  rfl

section Correct

variable [Fact P.Prime]

private theorem affineData_ofChannel (L : ℕ) (g : SpecialLinearGroup (Fin 4) ℤ) (c z : Fin 4 → ℤ)
    (A : FrameChannel P 4 1) :
    affineData P L g.val c z (ofChannel A) = ofChannel (variantMove L g c z A) := by
  obtain ⟨a, F⟩ := A
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change combData P L (g.val i) (c i) (z i) (vecData a) = ((variantMove L g c z (a, F)).1 i).val
    rw [combData_eq]
    simp only [variantMove, Equiv.prodCongr_apply, Prod.map_fst, affineSL_apply, Pi.add_apply,
      intCast_mulVec_apply]
    congr 1
    push_cast
    simp [vecData, add_assoc]
  · change combData P L (g.val i) 0 0 (vecData (F.val 0)) =
      ((variantMove L g c z (a, F)).2.val 0 i).val
    rw [combData_eq]
    simp only [variantMove, Equiv.prodCongr_apply, Prod.map_snd, Frame.mapSL_apply,
      intCast_mulVec_apply]
    congr 1
    push_cast
    simp [vecData]

/-- The data of a channel after a step. -/
theorem stepData_ofChannel (L : ℕ) (j : Fin J) (e : WrappedStep J) (A : FrameChannel P 4 1) :
    stepData P L j (ofChannel A) e = ofChannel (channelStep L j A e) := by
  obtain ⟨⟨⟨i, k⟩ | k, b⟩ | e, z⟩ := e
  · by_cases h : i = j
    · simpa [stepData, stepMove, channelStep, h] using
        affineData_ofChannel L (signedMove (affineGenerator 4 k) b).1
          (signedMove (affineGenerator 4 k) b).2 z A
    · simp [stepData, stepMove, channelStep, h]
  · rfl
  · rfl

/-- **The data of a channel after a word.** -/
theorem wordData_ofChannel (L : ℕ) (j : Fin J) (l : List (WrappedStep J))
    (A : FrameChannel P 4 1) :
    wordData P L j l (ofChannel A) = ofChannel (channelWord L j l A) := by
  induction l generalizing A with
  | nil => rfl
  | cons e l ih =>
    rw [wordData, List.foldl_cons, stepData_ofChannel]
    exact ih _

/-- The value of the data of a channel. -/
theorem evalData_ofChannel (y : ZMod P) (A : FrameChannel P 4 1) :
    evalData P y.val (ofChannel A) = vecData (A.eval y) := by
  obtain ⟨a, F⟩ := A
  funext i
  change modData P ((a i).val + y.val * (F.val 0 i).val) = _
  rw [modData_eq]
  simp [vecData, FrameChannel.eval]

/-- **The test of an identifier** on the data of a channel. -/
theorem retainsData_ofChannel (L : ℕ) (y : ZMod P) (A : FrameChannel P 4 1) :
    retainsData P L y.val (ofChannel A) = true ↔ frameRetains P 4 L A y := by
  rw [retainsData, decide_eq_true_iff, evalData_ofChannel, frameRetains, mem_retentionBox]
  rfl

/-- The test of a step on the data of a channel. -/
theorem stepFitsData_ofChannel (L : ℕ) (j : Fin J) (y : ZMod P) (e : WrappedStep J)
    (A : FrameChannel P 4 1) :
    stepFitsData P L j y.val (ofChannel A) e = true ↔ StepFits L j y A e := by
  obtain ⟨⟨⟨i, k⟩ | k, b⟩ | e, z⟩ := e
  · rw [stepFitsData, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, StepFits,
      evalData_ofChannel, ← imp_iff_not_or]
    refine imp_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
    rw [inBoxData_iff]
    rfl
  · simp [stepFitsData, StepFits]
  · simp [stepFitsData, StepFits]

private theorem foldl_fitsStepData (L : ℕ) (j : Fin J) (y : ZMod P) (l : List (WrappedStep J))
    (b : Bool) (A : FrameChannel P 4 1) :
    (l.foldl (fitsStepData P L j y.val) (b, ofChannel A)).1 = true ↔
      b = true ∧ ChannelFits L j y l A := by
  induction l generalizing b A with
  | nil => simp [ChannelFits]
  | cons e l ih =>
    rw [List.foldl_cons, fitsStepData, stepData_ofChannel, ih, Bool.and_eq_true,
      stepFitsData_ofChannel, ChannelFits, and_assoc]

/-- **The test of a word** on the data of a channel. -/
theorem fitsData_ofChannel (L : ℕ) (j : Fin J) (y : ZMod P) (l : List (WrappedStep J))
    (A : FrameChannel P 4 1) :
    fitsData P L j y.val l (ofChannel A) = true ↔ ChannelFits L j y l A := by
  rw [fitsData, foldl_fitsStepData]
  simp

end Correct

/-! ### Pairs -/

/-- Data of an environment moved by a word, for a pair. -/
@[expose] def pairMoveData (P : ℕ) (s t : Fin J) (Ls Lt : ℕ) (l : List (WrappedStep J))
    (d : EnvData J) : EnvData J :=
  fun j ↦ wordData P (pairSide (P := P) s t Ls Lt j) j l (d j)

/-- The test of a word for the channels that are neither `s` nor `t`, on data. -/
@[expose] def restFitsData (P : ℕ) (s t : Fin J) (l : List (WrappedStep J)) (d : EnvData J) :
    Bool :=
  decide (∀ j, j ≠ s → j ≠ t → fitsData P P j 0 l (d j) = true)

section Pairs

variable [Fact P.Prime]

/-- **The data of an environment moved by a word.** -/
theorem pairMoveData_ofEnv (s t : Fin J) (Ls Lt : ℕ) (l : List (WrappedStep J))
    (σ : Environment P J) :
    pairMoveData P s t Ls Lt l (ofEnv σ) = ofEnv (pairMove s t Ls Lt l σ) :=
  funext fun j ↦ wordData_ofChannel _ j l (σ j)

/-- **The test of a word for a pair** on the data of an environment: the three parts read the
source, the terminal and no identifier. -/
theorem pairFitsData_ofEnv (s t : Fin J) (Ls Lt : ℕ) (a b : ZMod P) (l : List (WrappedStep J))
    (σ : Environment P J) :
    (fitsData P Ls s a.val l (ofEnv σ s) = true ∧ fitsData P Lt t b.val l (ofEnv σ t) = true ∧
      restFitsData P s t l (ofEnv σ) = true) ↔ PairFits s t Ls Lt a b l σ := by
  refine and_congr (fitsData_ofChannel ..) (and_congr (fitsData_ofChannel ..) ?_)
  rw [restFitsData, decide_eq_true_iff]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← fitsData_ofChannel, ZMod.val_zero]
  rfl

/-- The environment of moved data. -/
theorem toEnv_pairMoveData {d : EnvData J} (h : ∀ j, IsChannelData P (d j)) (s t : Fin J)
    (Ls Lt : ℕ) (l : List (WrappedStep J)) :
    toEnv P (pairMoveData P s t Ls Lt l d) = pairMove s t Ls Lt l (toEnv P d) := by
  conv_lhs => rw [← ofEnv_toEnv h, pairMoveData_ofEnv, toEnv_ofEnv]

/-- Moved data of an environment are data of an environment. -/
theorem isChannelData_pairMoveData {d : EnvData J} (h : ∀ j, IsChannelData P (d j)) (s t : Fin J)
    (Ls Lt : ℕ) (l : List (WrappedStep J)) (j : Fin J) :
    IsChannelData P (pairMoveData P s t Ls Lt l d j) := by
  rw [← ofEnv_toEnv h, pairMoveData_ofEnv]
  exact isChannelData_ofChannel _

end Pairs

/-! ### Sides, identifiers and symbols -/

/-- The side of an exponent, by repeated halving. -/
@[expose] def sideData (P k : ℕ) : ℕ := (fun x ↦ (x + 1) / 2)^[k] P

/-- Repeated halving is the division by a power of two. -/
theorem sideData_eq_side (P k : ℕ) : sideData P k = side P k := by
  induction k with
  | zero => simp [sideData, side]
  | succ k ih =>
    rw [sideData, Function.iterate_succ_apply']
    change (sideData P k + 1) / 2 = _
    rw [ih]
    refine eq_of_forall_ge_iff fun c ↦ ?_
    rw [show (side P k + 1) / 2 ≤ c ↔ side P k ≤ 2 * c by omega, side, side,
      ceilDiv_le_iff_le_mul (by positivity), ceilDiv_le_iff_le_mul (by positivity), pow_succ,
      mul_assoc]

/-- The padded identifier of a vertex. -/
@[expose] def identifierData (P D : ℕ) (suffix : List ℕ) (x : ℕ) : ℕ :=
  suffix.foldl (fun x j ↦ modData P (D * x + j)) x

/-- **The representative of a padded identifier.** -/
theorem identifierData_val [NeZero P] (D : ZMod P) (suffix : List (ZMod P)) (x : ZMod P) :
    identifierData P D.val (suffix.map ZMod.val) x.val =
      (CopyPadding.identifier D suffix x).val := by
  induction suffix generalizing x with
  | nil => rfl
  | cons j suffix ih =>
    rw [CopyPadding.identifier_cons, ← ih, identifierData, List.map_cons, List.foldl_cons,
      modData_eq]
    simp [identifierData]

section Vertices

variable [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-- **The mask of a vertex** on the data of an environment. -/
theorem retainsData_identifierData (t : Fin J) (k : ℕ) (D : ZMod P) (suffix : List (ZMod P))
    (σ : Environment P J) (x : ZMod P) :
    retainsData P (sideData P k) (identifierData P D.val (suffix.map ZMod.val) x.val)
      (ofEnv σ t) = true ↔ retainedMask t (side P k) D suffix σ x := by
  rw [identifierData_val, sideData_eq_side]
  exact retainsData_ofChannel ..

/-- The representative of the base of the copies. -/
theorem val_copyBase : (copyBase P HP).val = modData P (HP.m + 1) := by
  rw [modData_eq, copyBase]

end Vertices

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
